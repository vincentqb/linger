module

public import Terminal.CoreCode.Vt
-- `Vt`'s fields are `private` (the seal). Render is
-- inside the toolkit boundary and reads the state it emits, so it is a friend by
-- construction: this is not an escape hatch, it is the library's own second module.
import all Terminal.CoreCode.Vt

public section

/-! # Terminal.Render — Vt state → ANSI bytes

Pure functions from a `Vt` snapshot to the byte stream that reproduces
it on a real terminal: `restore` (what a re-attaching client is sent)
and `history` (scrollback dump for `linger capture --history`).

**Bytes, not Strings.** Output assembled from `String`s and UTF-8 encoded at
the end would be unprovable: a `String` literal does not reduce in the kernel,
so no theorem could see that `"\x1b["` is `[0x1B, 0x5B]` (`decide` gets stuck
on `"\x1b[".toUTF8`). Everything here builds `List UInt8` through
named stages — `digits`, `utf8`, `csiNum`, `penSgr`, `rowAnsi` — each of
which the replay ladder in `packages/terminal/Terminal/Proofs/Render.lean` can state a lemma
about. `rowText` (plain text for `history`) is bytes too, which is what lets
`history_framing`/`history_lines` be stated at all.

Emitted characters pass `safeChar`: a C0 or C1 control or DEL is replaced by
U+FFFD. That makes the emitter's output provably free of control bytes
for ANY `Vt` — no invariant hypothesis needed — and it is genuinely
defensive, since a control byte written into a repaint (or into an OSC
title payload) would be re-parsed as a command and desync the replay.
-/

namespace Terminal.Render

open Terminal.Vt

/-! ## Byte primitives -/

/-- `ESC`, which opens every escape sequence. -/
def escB : Bytes := [0x1B]

/-- `ESC [`, the control sequence introducer. -/
def csiB : Bytes := [0x1B, 0x5B]

/-- Decimal, most significant digit first (`0` → `"0"`). Our own, so
the ladder can prove every emitted digit is in `0x30…0x39`. -/
def digits (n : Nat) : Bytes :=
  if n < 10 then [UInt8.ofNat (0x30 + n)] else digits (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
termination_by n
decreasing_by omega

/-- A codepoint safe to emit inside a repaint or an OSC payload: never a C0 or C1 control or DEL
(which a terminal may execute rather than print). No cell of a session's terminal, or of one a
checkpoint loads as, holds one, though its title can, and the repaint is stated of every `Vt`, so
the guard is on the emit side, where it needs no hypothesis about the state. -/
private def safeChar (c : Char) : Char :=
  if c.toNat < 0x20 || c.toNat == 0x7F || (0x80 ≤ c.toNat && c.toNat < 0xA0) then '\uFFFD' else c

/-- A codepoint safe to print as text: `safeChar`, with the C1 controls U+0080–U+009F
replaced too, since a terminal may execute them. Titles, listings, `info` records and
capture text pass through it. -/
def textChar (c : Char) : Char := if 0x80 ≤ c.toNat && c.toNat < 0xA0 then '\uFFFD' else safeChar c

/-- UTF-8 encode one codepoint. It equals core's `String.utf8EncodeChar`
(`utf8_eq_utf8EncodeChar`) and is kept because the clamp and mask-free lead
bytes keep each byte's range plain arithmetic: the `min` is the identity on
every `Char` — scalar values are ≤ 0x10FFFF — and makes each emitted byte's
range an arithmetic fact rather than a `Char.valid` derivation. -/
private def utf8 (c : Char) : Bytes :=
  let n := min c.toNat 0x10FFFF
  if n < 0x80 then [UInt8.ofNat n]
  else
    if n < 0x800 then [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
    else
      if n < 0x10000 then
        [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64),
          UInt8.ofNat (0x80 + n % 64)]
      else
        [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
          UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]

/-- Encode a char list as UTF-8, each C0 control and DEL replaced with U+FFFD (`safeChar`). -/
def utf8s (cs : List Char) : Bytes := cs.flatMap (fun c => utf8 (safeChar c))

/-- `CSI <n> <final>`. -/
def csiNum (n : Nat) (final : UInt8) : Bytes := csiB ++ digits n ++ [final]

/-- `CSI <a> ; <b> <final>`. -/
def csiNum2 (a b : Nat) (final : UInt8) : Bytes := csiB ++ digits a ++ [0x3B] ++ digits b ++ [final]

/-- `CSI ? <n> <final>` (private mode set/reset). -/
def csiPriv (n : Nat) (final : UInt8) : Bytes := csiB ++ [0x3F] ++ digits n ++ [final]

/-- `CSI <final>` with no parameters, so the receiver applies its own
defaults. Used for `DECSTBM` (`CSI r`), whose defaults are exactly "the
whole screen" — which is the one scroll region we can name without
knowing the receiver's height. -/
def csiPlain (final : UInt8) : Bytes := csiB ++ [final]

/-- A two-byte `ESC <final>` sequence (DECSC, HTS, app-keypad…). Named so
its bytes stay one syntactic unit: `a ++ escB ++ [b]` would associate as
`(a ++ escB) ++ [b]` and split the sequence in two. -/
def escSeq (final : UInt8) : Bytes := escB ++ [final]

/-- A charset designation, `ESC ( x` / `ESC ) x`. -/
def escCharset (i x : UInt8) : Bytes := escB ++ [i, x]

/-- DECSCUSR, `CSI <n> SP q`: set the cursor's shape, the receiver's own default for 0. -/
def shapeAnsi (n : Nat) : Bytes := csiB ++ digits n ++ [0x20, 0x71]

/-! ## Pen -/

/-- One colour as SGR parameter *numbers* (16-colour, 256-colour and
truecolour forms). Numbers rather than bytes, so the same list can be
emitted either as its own sequence or joined into a longer one. -/
private def colorCodes (c : Color) (isFg : Bool) : List Nat :=
  match c with
  | .default => []
  | .idx i =>
    let n := i.toNat
    if n < 8 then [(if isFg then 30 else 40) + n]
    else if n < 16 then [(if isFg then 90 else 100) + n - 8] else [if isFg then 38 else 48, 5, n]
  | .rgb r g b => [if isFg then 38 else 48, 2, r.toNat, g.toNat, b.toNat]

/-- The attribute half of a pen, as parameter numbers. Leads with `0`, so
the sequence starts from a clean slate: we diff by "pen changed at all",
not per attribute. -/
private def penAttrCodes (p : Pen) : List Nat :=
  0 ::
    ((if p.bold then [1] else []) ++ (if p.dim then [2] else []) ++
      (if p.italic then [3] else []) ++
      (if p.underline then [4] else []) ++
      (if p.blink then [5] else []) ++
      (if p.reverse then [7] else []) ++
      (if p.strike then [9] else []) ++
      (if p.conceal then [8] else []) ++
      (if p.doubleUnderline then [21] else []))

/-- `<n1>;<n2>;…` — parameters joined by `;`, with no leading separator (a
leading `;` would mean an empty first parameter, which SGR reads as a
*reset*). -/
private def joinSemi : List Nat → Bytes
  | [] => []
  | [n] => digits n
  | n :: ns => digits n ++ [0x3B] ++ joinSemi ns

/-- `CSI <codes> m`. -/
private def sgrOf (codes : List Nat) : Bytes := csiB ++ joinSemi codes ++ [0x6D]

/-- A colour as its own SGR, or nothing when the colour is the default —
`CSI m` with no parameters is a *reset*, which would wipe the attributes
the previous sequence just set. -/
private def sgrColorSeq (c : Color) (isFg : Bool) : Bytes :=
  match colorCodes c isFg with
  | [] => []
  | codes => sgrOf codes

/-- SGR for a pen, as up to three sequences: attributes, then foreground,
then background.

**Why three and not one.** A single combined SGR for a pen with all nine
attributes and truecolour foreground *and* background carries 20 (`0` + 9 +
5 + 5), and a terminal that keeps fewer parameters drops the whole sequence,
so that such a pen replayed as one comes back **entirely default** — every
attribute and both colours lost. That pen is reachable: an application sets
attributes and colours in separate SGRs, and nothing merges them.

Split this way each sequence carries at most 10, and no colour triplet can
straddle a boundary. Found by proving the replay, when linger's parser kept
16 parameters, not by testing (the 18-parameter roundtrip example in
`packages/terminal/Terminal/Tests/Render.lean` pins it). -/
def penSgr (p : Pen) : Bytes :=
  sgrOf (penAttrCodes p) ++ sgrColorSeq p.fg true ++ sgrColorSeq p.bg false

/-! ## Grid -/

/-- A cell's base glyph as a repaint writes it: itself when it takes a column, else U+FFFD, the
replacement character, which does. A terminal joins a base of no width to the glyph before it, as
it joins a mark. The screens of linger's terminals hold none (`Vt.CellOk`), and their scrollback's
rows are fitted before they are painted (`cellFit`), but `rowAnsi` paints any row. -/
private def baseGlyph (c : Char) : Char := if charWidth c == 0 then '\uFFFD' else c

/-- One cell's text: its scrubbed base glyph (`baseGlyph`), then its scrubbed combining marks. -/
private def cellText (c : Cell) : Bytes := utf8 (safeChar (baseGlyph c.base)) ++ utf8s c.marks

/-- One cell's slot in the row painter's fold, over `(bytes so far, the pen already in effect)`.

A width-0 cell is the shadow of the wide char to its left and paints nothing: the base's advance
covers it, and a repaint of the base re-creates it (`Vt.Cell.shadow`). In the rows linger paints it
holds no marks either: `Vt.printMark` keeps marks off shadows, `Row.mend` and `Row.mendNear`
canonicalize them, the scrollback's fit among them, and the checkpoint door admits only the shadow
a repaint re-creates. Marks on the shadow of any other row are dropped: nothing written in the
shadow's place would join them.

Any other cell writes its pen's SGR when the pen changes, then its text: the base glyph and its
marks, nothing between them, so that a terminal joins each mark to the glyph it follows
(`Render.MarksJoined`). The glyph's advance leaves the cursor past the cell, a wide glyph's past
its shadow, or held on the cell at the right margin. A mark aims at the cell before the cursor, or
at the cursor's own while it holds there, and `Vt.printMark` follows a shadow back to
its glyph, so every mark lands on the glyph it follows. tmux 3.8 joins them so, and joins none
written after a CHA between glyph and marks: か and U+3099 so written show as か, not が.

Named rather than left as a lambda inside `rowAnsi`, for the reason in `modeSet`'s
docstring: the row-replay theorem has to *mention* the fold body in its own
statement, which is impossible for a lambda, and each branch is then reached by
`rw` on a named equation instead of by reducing a beta-redex per cell. -/
private def rowSlot (acc : Bytes × Pen) (c : Cell) : Bytes × Pen :=
  let (s, pen) := acc
  if c.width == 0 then (s, pen)
  else ((if c.pen == pen then s else s ++ penSgr c.pen) ++ cellText c, c.pen)

/-- One row as SGR-colored bytes: `rowSlot` folded over the cells, keeping the
bytes and the pen the row leaves in effect. -/
def rowAnsi (row : Row) (startPen : Pen) : Bytes × Pen := row.foldl rowSlot ([], startPen)

/-- Accumulate each `rowSlot` emission in reverse, avoiding a copy of the growing
row prefix per cell. The compiler substitution below preserves bytes and pen. Public, with
that theorem, because a global `@[csimp]` theorem must be public and `Replay.next` needs the
replacement. -/
def rowAnsiLinear (row : Row) (startPen : Pen) : Bytes × Pen :=
  let (bs, pen) :=
    row.foldl
      (fun (acc : Bytes × Pen) c =>
        let (chunk, pen) := rowSlot ([], acc.2) c
        (chunk.reverseAux acc.1, pen))
      ([], startPen)
  (bs.reverse, pen)

@[csimp]
theorem rowAnsi_eq_rowAnsiLinear : rowAnsi = rowAnsiLinear := by
  funext row startPen
  let rev := fun (acc : Bytes × Pen) => (acc.1.reverse, acc.2)
  let step := fun (acc : Bytes × Pen) c =>
    let (chunk, pen) := rowSlot ([], acc.2) c
    (chunk.reverseAux acc.1, pen)
  have h :=
    Array.foldl_hom rev (g₁ := rowSlot) (g₂ := step) (xs := row) (init := ([], startPen))
      (by
        rintro ⟨bs, pen⟩ c
        by_cases hw : c.width = 0 <;> by_cases hp : c.pen = pen <;>
          simp [rev, step, rowSlot, hw, hp, List.reverse_append, List.append_assoc])
  simp only [rev, List.reverse_nil] at h
  change
    ((row.foldl rowSlot ([], startPen)).1, (row.foldl rowSlot ([], startPen)).2) =
      ((row.foldl step ([], startPen)).1.reverse, (row.foldl step ([], startPen)).2)
  rw [h]
  simp

/-- Whether the cell at column `x` of `row` is a regional indicator of two columns with no marks
before a glyph whose base is a regional indicator, which a terminal joins to it as a flag when
the two are written in turn (`Vt.joinsFlag`). -/
def heldBack (row : Row) (x : Nat) : Bool :=
  let c := row.at x
  c.width == 2 && Vt.Ref.regional c.base && c.marks.isEmpty && (row.at (x + 2)).width != 0 &&
    Vt.Ref.regional (row.at (x + 2)).base

/-- `row` with each cell it holds back (`heldBack`) and that cell's shadow a blank of one column in
the cell's pen. -/
def withHeld (row : Row) : Row :=
  Array.ofFn (n := row.size) fun x =>
    let c := row.at x.val
    if heldBack row x.val || x.val != 0 && heldBack row (x.val - 1) then
      { base := ' ', marks := [], width := 1, pen := c.pen }
    else c

/-- The cells `row` holds back (`heldBack`), from the right, each written at its column (CHA) in its
pen, from the pen `pen` in effect, with the pen they leave in effect. -/
def heldAnsi (row : Row) (pen : Pen) : Bytes × Pen :=
  ((List.range row.size).reverse.filter (heldBack row)).foldl
    (fun (acc : Bytes × Pen) x =>
      let c := row.at x
      (acc.1 ++ csiNum (x + 1) 0x47 ++ (if c.pen == acc.2 then [] else penSgr c.pen) ++ cellText c,
        c.pen))
    ([], pen)

/-- One row as SGR-colored bytes a terminal shows as the row: the row with the cells it holds back
blank (`withHeld`, `rowAnsi`), then those cells from the right (`heldAnsi`), so that no regional
indicator joins one it does not hold, with the pen the row leaves in effect. -/
def rowPaint (row : Row) (startPen : Pen) : Bytes × Pen :=
  let (s, pen) := rowAnsi (withHeld row) startPen
  let (t, pen') := heldAnsi row pen
  (s ++ t, pen')

/-- Whether `row`, on a screen `cols` columns wide, ends in a glyph whose base is a regional
indicator after a regional indicator of two columns with no marks, which a repaint of the last
glyph joins to it as a flag (`Vt.EndsJoining`). -/
def endsJoining (row : Row) (cols : Nat) : Bool :=
  4 ≤ cols && Vt.Ref.regional (row.at (cols - 2)).base && (row.at (cols - 3)).width == 0 &&
    Vt.Ref.regional (row.at (cols - 4)).base &&
    (row.at (cols - 4)).marks.isEmpty

/-- Join painted rows with CR+LF, no trailing separator (a trailing
CRLF on the last row would scroll the screen). -/
private def joinCRLF : List Bytes → Bytes
  | [] => []
  | [b] => b
  | b :: bs => b ++ [0x0D, 0x0A] ++ joinCRLF bs

/-- Paint a full grid: reset the pen, home, then each row.

The leading `CSI 0 m` is load-bearing, not decoration. The fold below seeds
its "pen already in effect" accumulator with the *default* pen, and
`rowAnsi` emits an `SGR` only when a cell's pen differs from that — so a
leading run of default-pen cells emits no `SGR` at all and inherits whatever
pen the terminal happened to be carrying. `screensAnsi` is exactly such a
caller: it sets the stashed main pen immediately before painting the alt
grid, and without this reset the whole leading run of the alt screen comes
back in that pen. Establishing the assumption here rather
than trusting each call site is what makes `gridAnsi` self-contained. -/
private def gridAnsi (grid : Array Row) : Bytes :=
  let (rows, _) :=
    grid.foldl
      (fun (acc : List Bytes × Pen) row =>
        let (line, pen') := rowPaint row acc.2
        (line :: acc.1, pen'))
      (([], ({} : Pen)))
  csiNum 0 0x6D ++ (csiB ++ [0x48] ++ joinCRLF rows.reverse)

/-! ## Modes -/

/-- One DEC private mode, set **or** reset. Named rather than a local lambda so
that a mode-replay proof matches it structurally instead of reducing a beta-redex
per mode — with a dozen modes the difference is a heartbeat timeout. -/
def modeSet (n : Nat) (on : Bool) : Bytes := csiPriv n (if on then 0x68 else 0x6C)

/-! ## Scrollback

The session's ring, painted into the **receiver's own** scrollback buffer, so
wheel-scroll, search and selection find the history above the screen.

There is exactly one way to put a line into a terminal's native scrollback:
print it inside a whole-screen scroll region and let it scroll off. So the ring
is painted and then pushed — and that push is its own stage, emitted *before*
the screen paint, never fused with it. Painting `sbRows v ++ v.grid` as one tall
array makes the painted-row count exceed the screen height, which deletes
`paint_rows`' no-scroll argument and with it the whole screen-fidelity ladder
(`restore_grid_any`, `Resume.resume_grid`). Staged, the screen paint is
byte-for-byte what it was.

**Text rows only**, named so it is a decision and not a side effect: a sixel or
kitty placement that was in the ring stays gone, consistent with the settled
non-goal on images (AGENTS.md). -/

/-- One CR+LF, as one syntactic unit: the flush is `List.replicate v.rows crlfB`
flattened, and a proof has to name the pushing pair rather than rediscover it
inside a literal. CR **then** LF, which is also why a full-width row does not
push twice — `carriageReturn` drops the hold and the wrap the last glyph set. -/
def crlfB : Bytes := [0x0D, 0x0A]

/-- The replay's budget: the most that the history rows a replay paints may cost, summed by
`sbRowCost`. -/
def sbReplayBytes : Nat := 262144

/-- What one replayed history row that ends `e` costs the budget: the paint of the cells a replay
writes of it (`written`) from the default pen, its held cells included (`rowPaint`), 2 for the CR
LF that ends its line, 4 for the SGR a paint from another pen can add, and 4 for the SGR 0 when the
paint leaves a background other than the default. -/
private def sbRowCost (row : Row) (e : End) : Nat :=
  (rowPaint (written row e) {}).1.length + 6 +
    (if (rowPaint (written row e) {}).2.bg = .default then 0 else 4)

/-- The history rows a budget admits, newest first, each fitted to `cols` with how it ends, up to
the first that does not fit. -/
private def sbTake (cols budget : Nat) : List (Row × End) → List (Row × End)
  | [] => []
  | (r, e) :: rs =>
    let f := fitRow r cols
    let c := sbRowCost f e
    if c ≤ budget then (f, e) :: sbTake cols (budget - c) rs else []

/-- The session's history as the receiver is given it, each row with how it ends: oldest first, at
the session's width, the newest rows `sbReplayBytes` admits. -/
def sbLines (v : Vt) : List (Row × End) :=
  (sbTake v.cols sbReplayBytes (v.scrollback.reverse.zip v.historyEnds.reverse)).reverse

/-- The rows of the session's history as the receiver is given it (`sbLines`). -/
def sbRows (v : Vt) : Array Row := ((sbLines v).map Prod.fst).toArray

/-- **The history push.** Paint the fitted ring's lines, then scroll them off the top with
`v.rows - 1` more CRLFs.

`historyLines rowPaint (sbLines v) {}` homes and writes `m` lines, each ending in CR LF;
`v.rows - 1` further CRLFs push exactly `m` of them into the receiver's ring. For `m < rows` the
surplus CRLFs are absorbed by the non-pushing descent (`cursor.y < bot`), so zero blank rows are
pushed, and for `m > rows` the paint itself pushes and the total is still `m`.

Afterwards the receiver's screen is **fully blank** and the cursor is at `(0,0)`
— `?6l` (DECOM reset) homes it — and every one of those blank cells is erased in the default
background: a line that leaves another background ends in SGR 0 before its CR LF.

`ED 3` (erase-saved-lines) is what stops a second attach stacking a second copy
of the ring. It is **guarded by the same emptiness test as the paint**, and that
guard is a user-facing decision, not an optimization: session attachment uses
the main screen, so the session shares the user's own terminal scrollback — an
unconditional `ED 3` would discard the history of any window a session is
attached in, including the common case of a session with no history to put there.
Guarded, the anti-stacking property is untouched (nothing is pushed when the ring
is empty, so nothing can stack) and the price is stated where it belongs: what
`restore` promises about a receiver's ring is two branches, not one. Nothing is pushed
before it either: the clean slate is not ED 2, which VTE and tmux read as a push of the
screen into the history (`cleanAnsi`).

The trailing `4l ?6l ?7h` re-establish what `paint_entry` needs — `insert`,
`wrap`, `origin` — and are **proof-load-bearing ordering**, not cosmetics: an
`MMap` cannot be pushed across the ring's glyph bytes (there is no
`mmap_id_gridAnsi`; `Modes.lean` explains the asymmetry), so the obligation has
to be moved to a chunk where `mmap_irm`/`mmap_modeSet` close it. They must stay
ESC-leading and contiguous at the end, and they buy `u8need = 0` for free through
`abortUtf8`. Behaviourally they are inert in every fixture — which is why their
break-verification is a proof break, never a test. -/
def scrollbackAnsi (v : Vt) : Bytes :=
  (if (sbRows v).isEmpty then []
    else
      csiNum 3 0x4A ++
        (csiNum 0 0x6D ++ (csiB ++ [0x48] ++ historyLines rowPaint (sbLines v) {})) ++
        (List.replicate (v.rows - 1) crlfB).flatten) ++
    csiNum 4 0x6C ++
    modeSet 6 false ++
    modeSet 7 true

/-- **Put the receiver in a known state before painting.**

`restore` is fed to a client terminal in whatever state its previous occupant
left it — `Session.onMsg` sends it on attach with nothing before it — so every
mode the repaint depends on has to be established rather than assumed. Each line
below removes one hazard:

* `?69l` (DECLRMM) — left and right margins that the client's program set, or a
  previous occupant left, would confine every row the paint writes, as a leftover
  scroll region would confine its line feeds;
* `?1049l` — if the client sits on the alt screen, the main-grid repaint would
  land there and `screensAnsi`'s own `?1049h` would then be a no-op, so the main
  screen would never be painted;
* `OSC 8 ; ; ST` — a hyperlink a previous occupant left open would link every cell
  painted after it. After `?1049l`, since tmux 3.8 gives back there the pen it saved
  at `?1049h`, a hyperlink with it;
* `4l` (IRM) — insert mode shifts the row right at every glyph, so the paint
  would smear;
* `?6l` (DECOM) — under origin mode `CSI H` homes to the region top, not row 0,
  and every absolute address in the stream is reinterpreted;
* `?7h` (DECAWM) — wrap must be **on**: `Vt.printMark` reads the hold to
  attach a combining mark to the margin cell it just wrote (see the note on
  `restoreBody`);
* `1;rows r` — a leftover scroll region turns the repaint's line feeds into
  scrolls. Degenerate for one row, where `DECSTBM` is a no-op and the region is
  already whole;
* `(B`, `)B`, `SI` — a leftover DEC line-drawing charset would translate the
  ASCII the painter emits into box glyphs.

The first four are `Render.lead`, which the repaint writes first. It **leads** with
`ESC \\` (ST), because a receiver's parser state is part of the state being assumed. A
client caught mid-OSC or mid-DCS may take what follows into the string: tmux 3.8 ends a
DCS only at ST, taking every other byte into it. `ST` closes both, and from any other state
(`ground`, `esc`, `escInter`, `csi`) it lands in `ground` with nothing written that the
clean slate after the prologue (`cleanAnsi`) does not erase.

It resets no colour: the palette departs from the model, a client draws in its own colours,
and a repaint, which a resize brings too, cannot restore a palette the model does not keep,
so a reset would take a live program's colours, or a client's own palette, away.

`charsetAnsi` re-emits the charset state afterwards, since the session's own
value may differ from the ASCII default this establishes. -/
def prologueAnsi (v : Vt) : Bytes :=
  lead.flatMap Write.bytes ++ csiNum 4 0x6C ++ modeSet 6 false ++ modeSet 7 true ++
    csiNum2 1 v.rows 0x72 ++
    escCharset 0x28 0x42 ++
    escCharset 0x29 0x42 ++
    [0x0F]

/-- The resets of every mouse protocol, X10's (9), 1000, highlight tracking's (1001), 1002 and
1003, then the protocol `p` set when it is one a program sets: what leaves a receiver tracking `p`,
whichever it tracked (`Vt.Ref.mouseTo`). -/
def mouseAnsi (p : Nat) : Bytes :=
  modeSet 9 false ++ modeSet 1000 false ++ modeSet 1001 false ++ modeSet 1002 false ++
    modeSet 1003 false ++
    (if p == 9 || p == 1000 || p == 1002 || p == 1003 then modeSet p true else [])

/-- The resets of every mouse encoding, 1005, 1006, 1015 and 1016, then the encoding `e` set when
it is one: what leaves a receiver with `e`, whichever it had (`Vt.Ref.encodingTo`). -/
def encodingAnsi (e : Encoding) : Bytes :=
  modeSet 1005 false ++ modeSet 1006 false ++ modeSet 1015 false ++ modeSet 1016 false ++
    (if e = .none then [] else modeSet e.mode true)

/-- Mode replay: what a fresh terminal must be told so the application
keeps working after reattach. DECOM and IRM are included: origin mode
changes how the final cursor address must be
computed, and insert mode would corrupt the *next* app output if lost.
Emitted after the repaint (insert mode during the repaint would shift
cells, and reverse video would flash it) and before the final cursor (setting DECOM homes the
cursor).

Every mode is emitted **both ways**. A mode that is only ever *set* leaks the
client's previous state: attaching a session with the mouse off to a terminal that
a crashed program left reporting leaves the mouse on, and the same held for IRM,
DECOM, bracketed paste, focus events, the mouse's encoding, application cursor and keypad,
reverse video and the cursor's blinking.
The cursor's shape is emitted always, the default included, for the same reason: an
editor's bar left on a client by another session would otherwise stay. It comes before the
cursor's blinking (`?12`), since DECSCUSR sets that too.
The mouse protocols are mutually exclusive, so all five are cleared before the
live one is set (`mouseAnsi`), and so are the four encodings (`encodingAnsi`).
A synchronized update (`?2026`) is not replayed: the repaint is one, which ends with it. A client
that attaches while the program holds an update open is not in that update, as a terminal that
never saw its `?2026h` is not: the repaint ends only linger's own, and the copy keeps the
program's, so DECRQM still says it is set and the program's `?2026l` ends it for the clients
attached before.
`prologueAnsi` already neutralizes the subset that would corrupt the *paint*; this
is the same discipline for the ones that only affect what happens afterwards.

The mouse guard is an **allowlist**: it sets only 9, 1000, 1002 or 1003. Every state a session
reaches tracks one of them or none (`Good.mouseOk`), and the door refuses a record that tracks
another (`Vt.decodedOk`), but the repaint is stated of every `Vt`, and replaying a `mouse` of 6
would turn origin mode on (`quiet_modesAnsi`) and one of 47, 1047 or 1049 would switch screens. -/
def modesAnsi (v : Vt) : Bytes :=
  modeSet 7 v.modes.wrap ++ modeSet 1 v.modes.appCursor ++
    (if v.modes.appKeypad then escSeq 0x3D else escSeq 0x3E) ++
    modeSet 5 v.modes.reverseVideo ++
    modeSet 25 v.modes.cursorVisible ++
    shapeAnsi v.modes.cursorShape.val ++
    modeSet 12 v.modes.cursorBlink ++
    modeSet 2004 v.modes.bracketedPaste ++
    mouseAnsi v.modes.mouse ++
    encodingAnsi v.modes.mouseEncoding ++
    modeSet 1004 v.modes.focusEvents ++
    modeSet 6 v.modes.origin ++
    csiNum 4 (if v.modes.insert then 0x68 else 0x6C)

/-! ## Restore

Named stages throughout, so the replay proof can discharge one at a time and each
whole-stream claim is their composition (`packages/terminal/Terminal/Proofs/Render.lean`).
-/

/-- The text of `cell` printed in the last column so that the cursor holds on it as `cur` does:
under autowrap where `cur` waits to wrap, and else between a reset and a set of autowrap. -/
def heldText (cur : Cursor) (cell : Cell) : Bytes :=
  if cur.armed then cellText cell else modeSet 7 false ++ cellText cell ++ modeSet 7 true

/-- Hold the cursor again, waiting to wrap where it waited, by repainting the glyph already at the
margin (`heldText`). Start at the base of a wide pair and emit its marks without a cursor move:
at the margin `printMark` follows the shadow back to that base.

The caller supplies an absolute or region-relative row and establishes ASCII,
autowrap and replacement mode. The pen is restored after the repaint. Cell
fitting bounds and sanitizes any cell's marks; it is the identity on a live cell, as on a
loaded one.
An armed cursor away from the margin is not representable by these bytes. -/
def pendingAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (row : Nat) (pen : Pen) : Bytes :=
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  if
      cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
        cell.width != 0 &&
        x + cell.width == cols then
    csiNum2 row (x + 1) 0x48 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
  else []

/-- Hold the cursor again as `pendingAnsi` does, on the row the receiver's cursor stands on: CHA to
the margin glyph's base column in place of CUP, for a cursor no address reaches (`outsideAnsi`). -/
def pendingColAnsi (cols : Nat) (grid : Array Row) (cur : Cursor) (pen : Pen) : Bytes :=
  let cells := grid.getD cur.y #[]
  let x := if (cells.at cur.x).width == 0 then cur.x - 1 else cur.x
  let cell := cellFit (cells.at x)
  if
      cur.pending && cur.y < grid.size && cur.x < cells.size && cur.x + 1 == cols &&
        cell.width != 0 &&
        x + cell.width == cols then
    csiNum (x + 1) 0x47 ++ penSgr cell.pen ++ heldText cur cell ++ penSgr pen
  else []

/-- **Establish a saved cursor**: origin mode as saved, the pen, the position, and the hold and the
deferred wrap by repainting the margin cell (`pendingAnsi`). The receiver's scroll region must be
the whole screen, which makes the address absolute under either origin mode, and its autowrap on,
as `pendingAnsi` requires. What follows saves the result: `ESC 7` for the DECSC slot, `?1049h` for
the stash, each then turning origin mode back off. -/
def parkAnsi (cols : Nat) (grid : Array Row) (s : Saved) : Bytes :=
  (if s.origin then modeSet 6 true else []) ++ penSgr s.pen ++
    csiNum2 (s.cur.y + 1) (s.cur.x + 1) 0x48 ++
    pendingAnsi cols grid s.cur (s.cur.y + 1) s.pen

/-- Origin mode off again, after a park that set it. -/
def originOffAnsi (s : Saved) : Bytes := if s.origin then modeSet 6 false else []

/-- **Save the character sets with a parked cursor**: `save`, `ESC 7` or `?1049h`, saves the
character sets in use with the cursor, so a saved cursor whose sets are not ASCII, G0 shifted in,
as the prologue left them, has its sets designated and shifted before `save` and ASCII, G0
shifted in, again after it, for the rows painted next. After the park, whose margin cell is
painted in ASCII. -/
def charsetsAround (s : Saved) (save : Bytes) : Bytes :=
  if s.g0Line || s.g1Line || s.shiftOut then
    (if s.g0Line then escCharset 0x28 0x30 else []) ++
      (if s.g1Line then escCharset 0x29 0x30 else []) ++
      (if s.shiftOut then [0x0E] else []) ++
      save ++
      escCharset 0x28 0x42 ++
      escCharset 0x29 0x42 ++
      [0x0F]
  else save

/-- The cells `row`, row `y` from 0, holds back (`heldBack`), each erased where it stands (CUP,
then ECH 2). -/
def heldEraseAnsi (row : Row) (y : Nat) : Bytes :=
  ((List.range row.size).filter (heldBack row)).flatMap fun x =>
    csiNum2 (y + 1) (x + 1) 0x48 ++ csiNum 2 0x58

/-- **Park and save a cursor DECSC saved**: park `s` on `grid` (`parkAnsi`), save it with `save` and
the character sets (`charsetsAround`), then turn origin mode back off (`originOffAnsi`). When the
row of a cursor that waits ends joining (`endsJoining`), the cells it holds back are erased first
(`heldEraseAnsi`) and written again after the save (`heldAnsi`). -/
def slotAnsi (cols : Nat) (grid : Array Row) (s : Saved) (save : Bytes) : Bytes :=
  let row := grid.getD s.cur.y #[]
  if s.cur.pending && endsJoining row cols then
    heldEraseAnsi row s.cur.y ++ parkAnsi cols grid s ++ charsetsAround s save ++ originOffAnsi s ++
      csiNum2 (s.cur.y + 1) 1 0x48 ++
      (heldAnsi row s.pen).1
  else parkAnsi cols grid s ++ charsetsAround s save ++ originOffAnsi s

/-- **The clean slate**: CUP to the last row and column, ED 1, then CUP home. ED 1 from the last
cell erases every cell of the screen, its own too, and the second CUP puts the cursor where
`screensAnsi` starts.

Not ED 2, which some terminals read as more than an erase. VTE's ED 2 (`clear_screen`,
vteseq.cc) first scrolls every row of the screen into the history, tmux 3.8's, with
`scroll-on-clear` on as it is by default, the lines in use, as does its ED 0 from the top left
(`screen_write_clearscreen`, `screen_write_clearendofscreen`, screen-write.c), and Ghostty 1.4's
the screen when its last row in use holds a prompt (`eraseDisplay`, src/terminal/Terminal.zig):
every attach there would add a screen to the client's own history, which a session with no
history must leave as it was (`scrollbackAnsi`). ED 1 moves nothing into the history in any of
them (`Vt.keeping`).

Every line goes back to single width too: xterm reads ED 1 from the last cell as ED 2
(`do_erase_display`, util.c), whose erase resets each line's width, Konsole resets each line ED 1
erases whole, and VTE, tmux and kitty keep no line width. The first CUP clamps to the last cell,
origin mode being off after the prologue. -/
def cleanAnsi : Bytes := csiNum2 9999 9999 0x48 ++ csiNum 1 0x4A ++ csiPlain 0x48

/-- **The kept alternate screen, while the main one is shown**: `?47h` shows the alternate screen
as the receiver keeps it, the clean slate (`cleanAnsi`) erases it in the default pen, the paint
writes the session's kept grid over it, the slot DECSC saved for it is parked and saved
(`slotAnsi`) as `savedAnsi` replays the main screen's, and `?47l` shows the main screen again,
keeping both, so a later `?47h` or `?1047h` shows what the session keeps. It pushes no row into
the history, which takes rows only from the main screen. -/
def keptAnsi (v : Vt) : Bytes :=
  csiPriv 47 0x68 ++ csiNum 0 0x6D ++ cleanAnsi ++ gridAnsi v.altKept ++
    slotAnsi v.cols v.altKept v.altSaved (escSeq 0x37) ++
    modeSet 47 false

/-- The cursor `s`, without its hold and its wait when its row of `grid` ends joining
(`endsJoining`), where a repaint of its glyph would join the row's last glyph to the one before it.
-/
def unjoined (cols : Nat) (grid : Array Row) (s : Saved) : Saved :=
  if s.cur.pending && endsJoining (grid.getD s.cur.y #[]) cols then
    { s with
      cur :=
        { s.cur with
          pending := false, armed := false } }
  else s

/-- The history, then the two screens: in main, the kept alternate screen (`keptAnsi`), then
main; in alt, paint main, park the stashed cursor/pen, switch, pop the alternate screen's keyboard
flags, then paint alt.

The pop, `Keys.pop` (`CSI < 99 u`), follows the switch at once: kitty keeps keyboard flags for
each screen, so a program that left the terminal on its alternate screen may have pushed flags
there that the prologue's pop, on the main screen, does not reach.

`scrollbackAnsi` goes here rather than being a new top-level stage in
`restoreBody` because `screensAnsi v` is what the ladder names *opaquely*:
`restore_split`, `restore_grid_of_paint` and `restore_tabs_split` all quote it as
an atom, so this placement costs five `unfold screensAnsi` repairs instead of
fifty-five rewrites of the `prologueAnsi v ++ csiNum 0 0x6D` prefix. It also
means the flush's evicted rows are the blanks the preceding clean slate (`cleanAnsi`)
left rather than the receiver's junk.

Emitted **identically on both screens**, and before the discarded main paint:
`Vt.sb` is main-screen-only (`scrollUpIn` pushes only when `altGrid.isNone`), the
alt grid is a fresh blank with no history of its own, and a branch-dependent
stage here would make `screens_paint_main` and `screens_paint_alt` diverge. -/
private def screensAnsi (v : Vt) : Bytes :=
  scrollbackAnsi v ++
    match v.altGrid with
    | none => keptAnsi v ++ gridAnsi v.grid
    | some (mainGrid, ms) =>
      gridAnsi mainGrid ++ parkAnsi v.cols mainGrid (unjoined v.cols mainGrid ms) ++
        charsetsAround ms (csiPriv 1049 0x68 ++ Keys.pop.bytes) ++
        originOffAnsi ms ++
        gridAnsi v.grid

/-- Scroll region, when it is not the whole screen. -/
def regionAnsi (v : Vt) : Bytes :=
  if v.top == 0 && v.bot == v.rows - 1 then [] else csiNum2 (v.top + 1) (v.bot + 1) 0x72

/-- **The tab ruler, emitted unconditionally**: `CSI 3 g` clears every stop, then
one `HTS` per stop the session holds.

It is emitted even when the session's ruler is the default, because a client is **not** a
reset terminal. Its previous occupant may have run `CSI 3 g` and set its own stops,
and nothing else in a restore stream clears a tab stop: the prologue has no `TBC`,
the clean slate does not touch the ruler, and linger emits no `RIS` anywhere. Skipping a default
ruler would leave the previous occupant's in place, and a `\t` from the session would land
on the wrong column. The `dirtyTabs` fixture of `packages/terminal/Terminal/Tests/Render.lean`
moves the *receiver's* ruler, setting stops every four columns, and `roundtripsFrom` on it
compares `.tabs`.

Being unconditional costs one `CSI 3 g` plus a `CHA`+`HTS` pair per stop on every
attach — nine stops and ~70 bytes for an 80-column default ruler. The alternative
is a field that is only right when the client happens to be pristine, which a restore
never assumes a client is. The `CHA`s move the cursor, which is safe here because
`cursorAnsi` addresses it absolutely afterwards. -/
def tabsAnsi (v : Vt) : Bytes :=
  csiNum 3 0x67 ++
    (((List.range v.cols).filter (fun i => v.tabs.getD i false)).flatMap
      (fun i => csiNum (i + 1) 0x47 ++ escSeq 0x48))

/-- Replay the DECSC slot: park it and save it, cursor, its hold and its deferred wrap, pen, origin
mode and character sets, then leave origin mode off (`slotAnsi`). -/
def savedAnsi (v : Vt) : Bytes := slotAnsi v.cols v.grid v.saved (escSeq 0x37)

/-- Charset designations and the shift state. -/
def charsetAnsi (v : Vt) : Bytes :=
  (if v.g0Line then escCharset 0x28 0x30 else escCharset 0x28 0x42) ++
    (if v.g1Line then escCharset 0x29 0x30 else escCharset 0x29 0x42) ++
    (if v.shiftOut then [0x0E] else [])

/-- Window title as an OSC 2, BEL-terminated. The payload goes through `utf8s`, which replaces
each C0 control, DEL and C1 control with U+FFFD, so it holds neither ESC nor BEL, nor CSI
(U+009B), and cannot terminate or extend its own sequence or begin another.

Emitted **unconditionally**, including with an empty payload: skipping it for an empty
title was the same set-only bug as the modes had, leaving the client showing whatever
its previous occupant set. An empty OSC 2 clears it. -/
def titleAnsi (v : Vt) : Bytes := escB ++ [0x5D, 0x32, 0x3B] ++ utf8s v.title.toList ++ [0x07]

/-- Final cursor placement — region-relative under DECOM.
It precedes deferred-wrap preparation and clears any partial UTF-8. -/
def cursorAnsi (v : Vt) : Bytes :=
  if v.modes.origin then csiNum2 (v.cursor.y - v.top + 1) (v.cursor.x + 1) 0x48
  else csiNum2 (v.cursor.y + 1) (v.cursor.x + 1) 0x48

/-- Whether `v`'s cursor stands outside its scroll region under origin mode (DECOM) on a row a
slot keeps (`Vt.anchors`), where only DECRC puts it (`Ref.Screen.restore`). -/
def outsideRegion (v : Vt) : Bool :=
  v.modes.origin &&
    (Vt.anchors v.top v.bot v.cursor.y v.saved ||
      Vt.anchors v.top v.bot v.cursor.y (Vt.otherOf v.altGrid v.altSaved))

/-- The slot that keeps `v`'s cursor outside its scroll region: the one DECSC saved for the screen
shown when it keeps the cursor's row (`Vt.anchors`), and else the other screen's (`Vt.otherOf`). -/
def anchorSlot (v : Vt) : Saved :=
  if Vt.anchors v.top v.bot v.cursor.y v.saved then v.saved else Vt.otherOf v.altGrid v.altSaved

/-- DECRC of the slot `anchorSlot` names: `ESC 8` of the screen shown's, and else of the other
screen's, shown for it alone, between `?47h` and `?47l` on the main screen and between `?47l` and
`?47h` on the alternate one. kitty homes the cursor as mode 47 shows the alternate screen
(`screen_toggle_screen_buffer`, screen.c), after the main screen's slot brought it back, so there
such a cursor comes back inside the region instead: a variation point. -/
def anchorAnsi (v : Vt) : Bytes :=
  if Vt.anchors v.top v.bot v.cursor.y v.saved then escSeq 0x38
  else
    match v.altGrid with
    | none => modeSet 47 true ++ escSeq 0x38 ++ modeSet 47 false
    | some _ => modeSet 47 false ++ escSeq 0x38 ++ modeSet 47 true

/-- CUU or CUD from row `a` to row `b`, and nothing when they are one row. -/
def rowMoveAnsi (a b : Nat) : Bytes :=
  if b < a then csiNum (a - b) 0x41 else if a < b then csiNum (b - a) 0x42 else []

/-- **A cursor outside the scroll region under origin mode** (`outsideRegion`), where no address
reaches: DECRC of the slot that keeps it there (`anchorAnsi`), CUU or CUD to its row
(`rowMoveAnsi`), which stop at a margin only on the region's side, CHA to its column, the glyph at
the margin painted again when the cursor holds there (`pendingColAnsi`) and its row does not end
joining (`endsJoining`), and else SI, then the character sets and the pen the DECRC
replaced. -/
def outsideAnsi (v : Vt) : Bytes :=
  if outsideRegion v then
    anchorAnsi v ++ rowMoveAnsi (anchorSlot v).cur.y v.cursor.y ++ csiNum (v.cursor.x + 1) 0x47 ++
      (if v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols then
        modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F] ++
          pendingColAnsi v.cols v.grid v.cursor v.pen ++
          modeSet 7 v.modes.wrap ++
          csiNum 4 (if v.modes.insert then 0x68 else 0x6C)
      else [0x0F]) ++
      charsetAnsi v ++
      penSgr v.pen
  else []

/-- The final repaint runs after all cursor-moving modes and rulers. Only
non-positioning state is changed afterwards, so the deferred wrap survives.
Under origin mode the source region must be installable, or the same address
could repaint a different receiver row. A row that ends joining (`endsJoining`) is not
repainted, since the repaint would join its last glyph to the one before it. A cursor outside the
region under origin mode, which no address reaches, comes back from a slot (`outsideAnsi`). -/
def cursorPendingAnsi (v : Vt) : Bytes :=
  if
      v.cursor.pending && !endsJoining (v.grid.getD v.cursor.y #[]) v.cols &&
        (!v.modes.origin ||
          (((v.top == 0 && v.bot == v.rows - 1) || (v.top < v.bot && v.bot < v.rows)) &&
            v.top ≤ v.cursor.y &&
            v.cursor.y ≤ v.bot)) then
    modeSet 7 true ++ csiNum 4 0x6C ++ escCharset 0x28 0x42 ++ escCharset 0x29 0x42 ++ [0x0F] ++
      pendingAnsi v.cols v.grid v.cursor
        (if v.modes.origin then v.cursor.y - v.top + 1 else v.cursor.y + 1) v.pen ++
      modeSet 7 v.modes.wrap ++
      csiNum 4 (if v.modes.insert then 0x68 else 0x6C) ++
      charsetAnsi v ++
      penSgr v.pen
  else outsideAnsi v

/-- Everything a re-attaching client's terminal needs except the final
cursor placement. Emission order is load-bearing:

1. repaint before modes (IRM would shift cells; charset would
   re-translate ASCII glyphs);
2. in alt, park the stash cursor/pen *before* `?1049h` — the switch is
   what stashes them, so painting first and switching after would stash
   wherever the main repaint happened to end;
3. the saved-cursor replay comes *after* the alt switch (which
   clobbers `saved`) and *before* the scroll region (under the saved
   origin mode its address is relative to the region, still the whole
   screen there);
4. the final cursor address is region-relative iff DECOM is on
   (`cursorAnsi`).

Autowrap is deliberately **left on** across the repaint. Turning it off looks
attractive — it would delete the wrap-pending branches from the row-replay
induction — but it is wrong: `Vt.printMark` uses `cursor.pending` to tell
"parked on the margin cell just written" from "positioned before writing it",
and with wrap off both look identical, so a combining mark in the final column
attaches one cell to the left. Two fuzz seeds catch it. The pending flag is
load-bearing, and the replay proof has to
model it rather than legislate it away. -/
private def restoreBody (v : Vt) : Bytes :=
  prologueAnsi v -- establish the receiver's state
    ++ csiNum 0 0x6D ++
    cleanAnsi -- clean slate
    ++ screensAnsi v ++
    savedAnsi v ++
    regionAnsi v ++
    tabsAnsi v ++
    titleAnsi v ++
    modesAnsi v ++
    charsetAnsi v ++
    penSgr v.pen

/-- The reattach byte stream. -/
def restore (v : Vt) : Bytes := restoreBody v ++ cursorAnsi v ++ cursorPendingAnsi v

/-- The reattach byte stream as one synchronized update: `restore` between `syncBegin` and
`syncEnd`, which is what `Replay.start` streams. -/
def synced (v : Vt) : Bytes := syncBegin ++ restore v ++ syncEnd

/-! ## Leave -/

/-- Establish the default window title with an empty, BEL-terminated OSC 2.
The caller must first neutralize any pending control sequence. -/
def defaultTitleAnsi : Bytes := escB ++ [0x5D, 0x32, 0x3B, 0x07]

/-- **Hand the terminal back.** The bytes a detaching client writes to the
user's terminal before it goes, for a terminal `width` columns wide, the width the
client last read: `Render.handback`, which lists them.

`prologueAnsi` exists because a *client* is whatever its previous occupant left
behind. The mirror image: the user's **shell** is whatever the
*session* left behind. A client that only restores termios (which is the kernel's
line discipline, not the terminal's state) hands back a terminal still holding
whatever the session's last program set — and detaching out of a full-screen
application is the ordinary way to leave, not an edge case. Without this, after
`printf` of a full-screen app's opening sequences and `ctrl-\`, the shell is left
on the alt screen, with mouse reporting on, the cursor hidden, bracketed paste on,
autowrap off, a six-line scroll region, DEC line drawing selected (every ASCII
character rendered as a box glyph) and a bold red pen.

So this is the same discipline as the prologue, pointed the other way, and it
depends on nothing but the width: what linger hands back does not depend on what the
session was doing. Each reset is a hazard for the next program to use the terminal:

* `ESC \` (ST) — a program that died mid-OSC/DCS (a crashed sixel writer, a
  clipboard's set cut short) leaves the parser in a string state that would swallow this
  entire stream, exactly as it would swallow a `restore` with no lead-in;
* `?69l` (DECLRMM) — left and right margins, inside which the shell would print and
  wrap, and under which xterm reads `CSI s` as DECSLRM, not as a save of the cursor;
* `?1049h`, `CSI ? 5 W` (DECST8C), `?1049l` — a visit to the alt screen, to reset its tab
  stops, then the main screen, which also hands back the screen the terminal itself saved
  when the application switched;
* `OSC 8 ; ; ST`, `OSC 104`, `OSC 110`, `OSC 111`, `OSC 112` — an open hyperlink
  linking the shell's every line, and the program's palette, foreground, background and
  cursor colours on the shell's;
* `CSI 3 g`, `CHA` and `HTS` every eight columns and `CSI ? 5 W` again (`tabStops`) — the
  program's tab stops, where the shell's tabs, and a later full-screen program's, would
  land;
* `4l` (IRM), `?6l` (DECOM), `?7h` (DECAWM), `CSI r` (DECSTBM) — a shell that
  inserts instead of overwriting, addresses relative to a stale region, does not
  wrap, or scrolls inside six lines;
* `?25h`, `?2004l`, the five mouse protocols, the four encodings, `?1004l` — a cursor you
  cannot see, pastes arriving wrapped in `ESC [ 200 ~`, and clicks or window
  focus changes arriving as garbage on the shell's command line;
* `?12l`, `CSI 0 SP q`, `CSI 7 SP q` — the program's cursor shape, such as an editor's
  insert-mode bar, or its blinking, left on the shell's prompt instead of the terminal's own;
* `?1l` (DECCKM), `ESC >` (DECKPNM) — arrow and keypad keys sending application forms the
  shell's line editor does not bind;
* `?5l` — the whole screen in reverse video;
* `?2026l` — an open synchronized update, which would freeze the terminal's display;
* `( B`, `) B`, `SI` — line-drawing ASCII;
* `SGR 0` — a coloured prompt;
* empty `OSC 2 BEL` — the session's title still labelling the detached terminal.

Some positions are deliberate: `?69l` and the visit to the alt screen before the main
screen, the end of a hyperlink and the full tab stops after it, and the cursor's shape after
`?12l`, for the reasons `Render.handback` gives. `DECOM` reset and `DECSTBM` both home the cursor
(here and on real terminals), so the cursor **must** be placed afterwards rather
than preserved: `CSI 999 ; 1 H` parks it at the bottom-left — clamped by the
receiver, so it needs no size — which is where a program that painted the screen
and exited leaves the next prompt. And `SGR 0` follows the screen, cursor and
mode resets, since a receiver's `DECRC`-like bundling might restore a saved pen.
The final empty title establishes an explicit default after parser
neutralization and the other resets. It preserves those terminal-state
guarantees, and the next shell prompt can supply its usual title.

Not `DECSTR` (`CSI ! p`): its reset list varies by terminal, and we would be
trusting bytes we do not parse. A client writes it through `leaveFrom`. -/
def leaveAnsi (width : Nat) : Bytes := (handback width).flatMap Write.bytes

/-- **Hand the terminal back from where the client's output left it** (`Render.leaveWrites`):
`leaveAnsi width` when that output left the terminal between sequences and characters
(`atBoundary`), and else CAN, then `leaveAnsi width`. CAN cancels the sequence or string the
terminal is inside, so that the handback's ST does not end it and apply what the session's program
had begun, such as an image cut short; the handback then changes the title only with its last byte
(`leave_titles_last`). -/
def leaveFrom (atBoundary : Bool) (width : Nat) : Bytes :=
  (if atBoundary then [] else [0x18]) ++ leaveAnsi width

/-! ## History (text) -/

/-- One row's characters, width-0 shadows skipped, every codepoint scrubbed as text
(`textChar`), C1 controls included. A named stage so the trim and the encoding are separate
steps a lemma can talk about. -/
private def rowChars (row : Row) : List Char :=
  row.toList.flatMap fun c => if c.width == 0 then [] else textChar c.base :: c.marks.map textChar

/-- Drop trailing blanks. On the character list rather than on the bytes, though the
two agree: no byte of a multi-byte UTF-8 sequence is `0x20`. -/
def dropTrailingBlanks (cs : List Char) : List Char := (cs.reverse.dropWhile (· == ' ')).reverse

/-- Row as plain text bytes (no SGR), trailing blanks trimmed. Bytes rather than a
`String`, which does not reduce in the kernel, so `history_framing` and
`history_lines` can say that a cell cannot inject a line break. -/
def rowText (row : Row) : Bytes := utf8s (dropTrailingBlanks (rowChars row))

/-- Scrollback + screen, oldest first; for `linger capture --history`.

One `LF`-terminated line per row, so a terminal with no rows at all, which no live session
has (`clampDim`), gives no bytes.

**Plain text only, and there is deliberately no colour variant**: a colour transcript is not
a stated requirement, and reaching it costs a wire tag: `Msg.history` carries no payload and
the tag assignment is frozen, so adding colour means a new tag plus a case in each of
`Wire`'s exhaustive tag case-bashes. It would also need a *weaker* framing
claim of its own rather than a reuse of `history_framing` — `rowAnsi` emits `ESC`, so
"every byte is `LF` or printable" is false of a coloured stream. -/
def history (v : Vt) : Bytes :=
  (v.sb.toList ++ v.grid.toList).flatMap (fun row => rowText row ++ [0x0A])

/-- The current screen only — the grid, one LF-terminated plain-text line per
row; for `linger capture`. The shape of `history`
minus the ring, so `screenText_framing`/`screenText_lines` carry the
same anti-forgery claim: a cell cannot inject a line break, and the line count
is exactly the row count — which is what lets an agent that knows `rows` (from
`info`) parse the screen positionally. Plain text on purpose: the receiver is
a parser, not a terminal, and colored capture is a non-goal there. -/
def screenText (v : Vt) : Bytes := v.grid.toList.flatMap (fun row => rowText row ++ [0x0A])

/-- LF-terminated records, as a consumer's parser reads them — the
specification of "split the capture on newlines". One record per `0x0A`; an
unterminated trailing run still counts as a record (a parser does not discard
bytes because the terminator is missing). This is the decode side of
`screenText`/`history`/`infoText`'s shared framing discipline, named so the
positional-parse contract can be a THEOREM rather than prose:
`screenText_records` says `linesLF (screenText v)` IS `v.grid` row for row —
line k of a capture is row k of the screen, not merely the right line count
(`screenText_lines`) with no stray terminator (`screenText_framing`). -/
private def linesLF : Bytes → List Bytes
  | [] => []
  | b :: rest =>
    if b == 0x0A then [] :: linesLF rest
    else
      match linesLF rest with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls

end Terminal.Render
