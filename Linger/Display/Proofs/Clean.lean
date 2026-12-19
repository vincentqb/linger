module

public import Linger.Display.CoreSpec
public import Linger.Display.CoreCode.Listing
public import Linger.Display.CoreCode.Status
public import Terminal.CoreCode.Render
public import Terminal.CoreCode.Title
import all Linger.Display.CoreCode.Listing
import all Terminal.CoreCode.Title
-- The proof layer is module-private, so `utf8_eq_utf8EncodeChar` arrives through `import all`.
import all Terminal.Proofs.Render
import Terminal.Proofs.Title
import all Linger.Display.Proofs.Listing
import Terminal.Theorems.Output
-- `dec_eq_digits`, which `params_digits` reads, is module-private.
import all Terminal.Proofs.Conform.Parse

public section

/-! # Clean terminal: what linger writes on its own account

`Clean` bytes are pieces linger may write (`Linger.Display.CoreSpec`): printable text, line breaks,
tabs, and a short list of control sequences. Clean bytes join into clean bytes; the renderer's
sequences are pieces; the listing, the window titles, the capture text and the handback are
clean. -/

namespace Linger.Display

theorem clean_nil : Clean [] := ⟨[], by simp, rfl⟩

theorem clean_append {a b : List UInt8} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) := by
  obtain ⟨ps, hps, rfl⟩ := ha
  obtain ⟨qs, hqs, rfl⟩ := hb
  refine ⟨ps ++ qs, fun p hp => ?_, by simp⟩
  rcases List.mem_append.mp hp with h | h
  · exact hps p h
  · exact hqs p h

theorem clean_flatten {xs : List (List UInt8)} (h : ∀ x ∈ xs, Clean x) : Clean xs.flatten := by
  induction xs with
  | nil => exact clean_nil
  | cons x xs ih =>
    rw [List.flatten_cons]
    exact clean_append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem clean_flatMap {α : Type} {xs : List α} {f : α → List UInt8} (h : ∀ x ∈ xs, Clean (f x)) :
    Clean (xs.flatMap f) := by
  induction xs with
  | nil => exact clean_nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact clean_append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Lines joined by a clean separator are clean. -/
theorem clean_intersperse {sep : List UInt8} {xs : List (List UInt8)} (hs : Clean sep)
    (h : ∀ x ∈ xs, Clean x) : Clean (xs.intersperse sep).flatten := by
  induction xs with
  | nil => exact clean_nil
  | cons x xs ih =>
    cases xs with
    | nil => simpa using h x (by simp)
    | cons y ys =>
      rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons]
      refine clean_append (h x (by simp)) (clean_append hs ?_)
      exact ih fun z hz => h z (by simp_all)

theorem clean_piece {p : Piece} (h : p.Ok) : Clean p.bytes := ⟨[p], by simpa using h, by simp⟩

/-- The renderer's decimal digits are the spec's. -/
theorem render_digits (n : Nat) : Terminal.Render.digits n = digits n := by
  suffices ∀ k, ∀ n < k, Terminal.Render.digits n = digits n from this (n + 1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro n h
    omega
  | succ k ih =>
    intro n hn
    rw [Terminal.Render.digits, digits]
    split
    · rfl
    · rw [ih (n / 10) (by omega)]

/-- A style's sequence is the spec's SGR piece. -/
theorem sgr_bytes (params : List Nat) :
    Listing.sgr params = (Piece.csi false params 0x6D).bytes := by
  simp [Listing.sgr, Piece.bytes, Terminal.Render.csiB, funext render_digits]

/-- `CSI n final`, as the renderer writes it, is the spec's piece. -/
theorem csiNum_bytes (n : Nat) (final : UInt8) :
    Terminal.Render.csiNum n final = (Piece.csi false [n] final).bytes := by
  simp [Terminal.Render.csiNum, Terminal.Render.csiB, Piece.bytes, render_digits]

/-- `CSI final`, as the renderer writes it, is the spec's piece. -/
theorem csiPlain_bytes (final : UInt8) :
    Terminal.Render.csiPlain final = (Piece.csi false [] final).bytes := by
  simp [Terminal.Render.csiPlain, Terminal.Render.csiB, Piece.bytes]

/-- A DEC private mode set or reset, as the renderer writes it, is the spec's piece. -/
theorem modeSet_bytes (n : Nat) (on : Bool) :
    Terminal.Render.modeSet n on = (Piece.csi true [n] (if on then 0x68 else 0x6C)).bytes := by
  simp [Terminal.Render.modeSet, Terminal.Render.csiPriv, Terminal.Render.csiB, Piece.bytes,
    render_digits]

theorem clean_sgr (params : List Nat) : Clean (Listing.sgr params) := by
  rw [sgr_bytes]
  exact clean_piece (by simp [Piece.Ok])

/-- Resetting any DEC private mode is clean, and so is setting mode 7, 25, 1049, 2004 or 2026. -/
theorem clean_modeSet (n : Nat) (on : Bool) (h : on = true → n ∈ [7, 25, 1049, 2004, 2026]) :
    Clean (Terminal.Render.modeSet n on) := by
  rw [modeSet_bytes]
  refine clean_piece ?_
  cases on
  · simp [Piece.Ok]
  · simpa [Piece.Ok] using h rfl

theorem clean_crlf : Clean Terminal.Render.crlfB := ⟨[.cr, .lf], by simp [Piece.Ok], rfl⟩

/-- Text of printable characters, line feeds and tabs is clean. -/
theorem clean_text {cs : List Char} (h : ∀ c ∈ cs, Printable c ∨ c = '\n' ∨ c = '\t') :
    Clean (cs.flatMap String.utf8EncodeChar) := by
  refine clean_flatMap fun c hc => ?_
  rcases h c hc with printable | rfl | rfl
  · exact clean_piece (p := .text c) printable
  · exact ⟨[.lf], by simp [Piece.Ok], by decide⟩
  · exact ⟨[.tab], by simp [Piece.Ok], by decide⟩

theorem printable_of_bounds {c : Char} (h : 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat)) :
    Printable c := by
  simp only [Printable]
  omega

/-- The renderer's text encoding of printable characters is their UTF-8. -/
theorem utf8s_printable {cs : List Char} (h : ∀ c ∈ cs, Printable c) :
    Terminal.Render.utf8s cs = cs.flatMap String.utf8EncodeChar := by
  rw [Terminal.Render.utf8s_eq_flatMap]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have p := h c (by simp)
    simp only [Printable] at p
    simp only [List.map_cons, List.flatMap_cons]
    rw [Terminal.Render.safeChar_eq_self ⟨by omega, by omega, by omega⟩,
      Terminal.Render.utf8_eq_utf8EncodeChar, ih fun d hd => h d (by simp [hd])]

theorem clean_utf8s {cs : List Char} (h : ∀ c ∈ cs, Printable c) :
    Clean (Terminal.Render.utf8s cs) := by
  rw [utf8s_printable h]
  exact clean_text fun c hc => .inl (h c hc)

/-- `ls` prints clean bytes, whatever its paint: each row's pieces are printable text, its badge
in a status style followed by an SGR reset, and each row ends with a line feed. -/
theorem terminalListing_clean (p : Listing.Paint) (width : Option Nat)
    (rows : List (List (String × String))) : Clean (Listing.terminalListing p width rows) := by
  unfold Listing.terminalListing
  split
  · have empty : ∀ c ∈ "no sessions".toList, Printable c := by
      simp only [Printable]
      decide
    exact clean_append (clean_utf8s empty) (clean_piece (p := .lf) trivial)
  · refine clean_flatMap fun row _ => clean_append ?_ (clean_piece (p := .lf) trivial)
    split
    · exact clean_utf8s fun c hc => Listing.rowText_printable _ _ row c hc
    · unfold Listing.renderPieces
      refine clean_flatMap fun piece hpiece => ?_
      have text : Clean (Terminal.Render.utf8s piece.text) :=
        clean_utf8s fun c hc =>
          printable_of_bounds (Listing.rowPiecesIn_printable _ _ row piece hpiece c hc)
      split
      · exact clean_append (clean_append (clean_sgr _) text) (clean_sgr _)
      · exact text

/-! ## What linger draws is drawn as written

`Drawn` bytes are clean bytes whose text holds no bidirectional control, so that a terminal shows
them in the order they were written. Drawn bytes join into drawn bytes, and are clean. -/

/-- Drawn bytes are clean. -/
theorem Drawn.clean {bytes : List UInt8} (h : Drawn bytes) : Clean bytes := by
  obtain ⟨ps, hps, rfl⟩ := h
  exact ⟨ps, fun p hp => (hps p hp).1, rfl⟩

theorem drawn_nil : Drawn [] := ⟨[], by simp, rfl⟩

theorem drawn_append {a b : List UInt8} (ha : Drawn a) (hb : Drawn b) : Drawn (a ++ b) := by
  obtain ⟨ps, hps, rfl⟩ := ha
  obtain ⟨qs, hqs, rfl⟩ := hb
  refine ⟨ps ++ qs, fun p hp => ?_, by simp⟩
  rcases List.mem_append.mp hp with h | h
  · exact hps p h
  · exact hqs p h

theorem drawn_flatten {xs : List (List UInt8)} (h : ∀ x ∈ xs, Drawn x) : Drawn xs.flatten := by
  induction xs with
  | nil => exact drawn_nil
  | cons x xs ih =>
    rw [List.flatten_cons]
    exact drawn_append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem drawn_flatMap {α : Type} {xs : List α} {f : α → List UInt8} (h : ∀ x ∈ xs, Drawn (f x)) :
    Drawn (xs.flatMap f) := by
  induction xs with
  | nil => exact drawn_nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact drawn_append (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Lines joined by a separator drawn as written are drawn as written. -/
theorem drawn_intersperse {sep : List UInt8} {xs : List (List UInt8)} (hs : Drawn sep)
    (h : ∀ x ∈ xs, Drawn x) : Drawn (xs.intersperse sep).flatten := by
  induction xs with
  | nil => exact drawn_nil
  | cons x xs ih =>
    cases xs with
    | nil => simpa using h x (by simp)
    | cons y ys =>
      rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons]
      refine drawn_append (h x (by simp)) (drawn_append hs ?_)
      exact ih fun z hz => h z (by simp_all)

theorem drawn_piece {p : Piece} (h : p.Drawn) : Drawn p.bytes := ⟨[p], by simpa using h, by simp⟩

theorem drawn_crlf : Drawn Terminal.Render.crlfB :=
  ⟨[.cr, .lf], by simp [Piece.Drawn, Piece.Ok, Piece.chars], rfl⟩

/-- A piece that writes no text is drawn as written when linger may write it. -/
theorem drawn_piece_ok {p : Piece} (h : p.Ok) (none : p.chars = []) : Drawn p.bytes :=
  drawn_piece ⟨h, by simp [none]⟩

theorem drawn_sgr (params : List Nat) : Drawn (Listing.sgr params) := by
  rw [sgr_bytes]
  exact drawn_piece_ok (by simp [Piece.Ok]) rfl

/-- Text of drawable characters is drawn as written. -/
theorem drawn_text {cs : List Char} (h : ∀ c ∈ cs, Drawable c) :
    Drawn (cs.flatMap String.utf8EncodeChar) :=
  drawn_flatMap fun c hc =>
    drawn_piece (p := .text c)
      ⟨(h c hc).1, fun d hd => by
        simp only [Piece.chars, List.mem_singleton] at hd
        exact hd ▸ (h c hc).2⟩

theorem drawn_utf8s {cs : List Char} (h : ∀ c ∈ cs, Drawable c) :
    Drawn (Terminal.Render.utf8s cs) := by
  rw [utf8s_printable fun c hc => (h c hc).1]
  exact drawn_text h

/-- A character as linger draws it is printable when the character is. -/
theorem drawnChar_printable {c : Char} (h : Printable c) : Printable (drawnChar c) := by
  unfold drawnChar
  split
  · simp only [Printable]
    decide
  · exact h

/-- A character as linger draws it is no bidirectional control. -/
theorem drawnChar_bidi (c : Char) : Target.Name.bidiControl (drawnChar c) = false := by
  unfold drawnChar
  split
  · decide
  · rename_i h
    simpa using h

/-- **`ls` draws what it prints as written**, whatever its paint: each row's pieces are drawable
text, its badge in a status style followed by an SGR reset, and each row ends with a line feed. -/
theorem terminalListing_drawn (p : Listing.Paint) (width : Option Nat)
    (rows : List (List (String × String))) : Drawn (Listing.terminalListing p width rows) := by
  unfold Listing.terminalListing
  split
  · have empty : ∀ c ∈ "no sessions".toList, Drawable c := by
      simp only [Drawable, Printable]
      decide
    exact drawn_append (drawn_utf8s empty) (drawn_piece_ok (p := .lf) trivial rfl)
  · refine drawn_flatMap fun row _ => drawn_append ?_ (drawn_piece_ok (p := .lf) trivial rfl)
    split
    · exact drawn_utf8s fun c hc => Listing.rowText_drawable _ _ row c hc
    · unfold Listing.renderPieces
      refine drawn_flatMap fun piece hpiece => ?_
      have text : Drawn (Terminal.Render.utf8s piece.text) :=
        drawn_utf8s fun c hc =>
          ⟨printable_of_bounds (Listing.rowPiecesIn_printable _ _ row piece hpiece c hc),
            Listing.rowPiecesIn_bidi _ _ row piece hpiece c hc⟩
      split
      · exact drawn_append (drawn_append (drawn_sgr _) text) (drawn_sgr _)
      · exact text

/-! ## What `ls` prints, in styles and without

Plain, `ls` prints each row's text on a line of its own, or `no sessions`; in any paint it prints
those bytes with styles among them, so leaving out the styles (`unstyled`) gives back the plain
listing. -/

/-- No bytes have no styles. -/
theorem unstyled_nil : unstyled [] = [] := by rw [unstyled.eq_def]

/-- A byte other than `ESC` begins no style, so it stays. -/
theorem unstyled_cons {b : UInt8} (h : b ≠ 0x1B) (rest : List UInt8) :
    unstyled (b :: rest) = b :: unstyled rest := by
  cases rest with
  | nil => rw [unstyled.eq_def, unstyled_nil]
  | cons c rest =>
    rw [unstyled.eq_def]
    simp [h]

/-- Bytes without `ESC` stay. -/
theorem unstyled_prefix {bs : List UInt8} (h : ∀ b ∈ bs, b ≠ 0x1B) (rest : List UInt8) :
    unstyled (bs ++ rest) = bs ++ unstyled rest := by
  induction bs with
  | nil => rfl
  | cons b bs
    ih =>
    rw [List.cons_append, unstyled_cons (h b (by simp)), ih fun x hx => h x (by simp [hx])]
    rfl

/-- A style's parameters end at its final byte. -/
theorem dropWhile_parameters {ps : List UInt8} (h : ∀ b ∈ ps, sgrParameter b = true)
    (rest : List UInt8) : (ps ++ 0x6D :: rest).dropWhile sgrParameter = 0x6D :: rest := by
  induction ps with
  | nil => simp [sgrParameter]
  | cons p ps ih =>
    rw [List.cons_append, List.dropWhile_cons_of_pos (h p (by simp))]
    exact ih fun x hx => h x (by simp [hx])

/-- A style, `ESC [`, parameters and `m`, goes. -/
theorem unstyled_sgr_cons {ps : List UInt8} (h : ∀ b ∈ ps, sgrParameter b = true)
    (rest : List UInt8) : unstyled (0x1B :: 0x5B :: (ps ++ 0x6D :: rest)) = unstyled rest := by
  rw [unstyled.eq_def]
  dsimp only
  rw [dropWhile_parameters h]
  simp

/-- A number's decimal digits are a style's parameters. -/
theorem digits_parameters (n : Nat) : ∀ b ∈ Terminal.Render.digits n, sgrParameter b = true := by
  intro b hb
  have := Terminal.Render.digits_range n b hb
  simp only [sgrParameter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inl this

/-- Numbers' digits, `;` between them, are a style's parameters. -/
theorem intersperse_parameters (params : List Nat) :
    ∀ b ∈ ((params.map Terminal.Render.digits).intersperse [0x3B]).flatten,
      sgrParameter b = true := by
  induction params with
  | nil => simp
  | cons p ps ih =>
    cases ps with
    | nil => simpa using digits_parameters p
    | cons q qs =>
      intro b hb
      simp only [List.map_cons, List.intersperse_cons_cons, List.flatten_cons,
        List.mem_append] at hb
      rcases hb with hb | hb | hb
      · exact digits_parameters p b hb
      · simp only [List.mem_singleton] at hb
        subst hb
        decide
      · exact ih b (by simpa using hb)

/-- A style linger writes goes. -/
theorem unstyled_sgr (params : List Nat) (rest : List UInt8) :
    unstyled (Listing.sgr params ++ rest) = unstyled rest := by
  simp only [Listing.sgr, Terminal.Render.csiB, List.append_assoc, List.cons_append,
    List.nil_append]
  exact unstyled_sgr_cons (intersperse_parameters params) rest

/-- Text stays. -/
theorem unstyled_utf8s (cs : List Char) (rest : List UInt8) :
    unstyled (Terminal.Render.utf8s cs ++ rest) = Terminal.Render.utf8s cs ++ unstyled rest :=
  unstyled_prefix
    (fun b hb e => by
      have := (Terminal.Render.utf8s_no_ctl cs b hb).1
      rw [e] at this
      exact absurd this (by decide))
    rest

/-- A row's pieces in a paint, without their styles, are its plain pieces. -/
private theorem unstyled_renderPieces (p : Listing.Paint) (pieces : List Listing.RowPiece)
    (rest : List UInt8) :
    unstyled (Listing.renderPieces p pieces ++ rest) =
      Listing.renderPieces .plain pieces ++ unstyled rest := by
  induction pieces with
  | nil => rfl
  | cons piece pieces
    ih =>
    have plain : Listing.Paint.keep .plain piece.style = none := rfl
    cases hs : p.keep piece.style with
    | none =>
      simp only [Listing.renderPieces, List.flatMap_cons, hs, plain, List.append_assoc] at ih ⊢
      rw [unstyled_utf8s, ih]
    | some
      style =>
      simp only [Listing.renderPieces, List.flatMap_cons, hs, plain, List.append_assoc] at ih ⊢
      rw [unstyled_sgr, unstyled_utf8s, unstyled_sgr, ih]

/-- Rows in a paint, each on a line of its own, without their styles, are the plain rows. -/
private theorem unstyled_rows (p : Listing.Paint)
    (pieces : List (String × String) → List Listing.RowPiece) (rows : List (List (String × String)))
    (rest : List UInt8) :
    unstyled ((rows.flatMap fun r => Listing.renderPieces p (pieces r) ++ [0x0A]) ++ rest) =
      (rows.flatMap fun r => Listing.renderPieces .plain (pieces r) ++ [0x0A]) ++
        unstyled rest := by
  induction rows with
  | nil => rfl
  | cons r rs
    ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [unstyled_renderPieces, unstyled_cons (b := 0x0A) (by decide), ih]

/-- Whatever its paint, a listing renders each row's pieces, the plain listing their text. -/
private theorem terminalListing_pieces (p : Listing.Paint) (width : Option Nat)
    (rows : List (List (String × String))) :
    Listing.terminalListing p width rows =
      if rows.isEmpty then Terminal.Render.utf8s "no sessions".toList ++ [0x0A]
      else
        rows.flatMap fun r =>
          Listing.renderPieces p
              (Listing.rowPiecesIn width (Listing.layoutOf rows width.isSome) r) ++
            [0x0A] := by
  unfold Listing.terminalListing
  split
  · rfl
  · congr 1
    funext r
    split
    · next plain =>
        subst plain
        rw [Listing.renderPieces_plain]
        rfl
    · rfl

/-- **A listing in any paint is the plain listing with styles among it**: leaving out its styles
gives the plain listing. -/
theorem terminalListing_unstyled (p : Listing.Paint) (width : Option Nat)
    (rows : List (List (String × String))) :
    unstyled (Listing.terminalListing p width rows) =
      Listing.terminalListing .plain width rows := by
  rw [terminalListing_pieces p, terminalListing_pieces .plain]
  split
  · rw [← List.append_nil (Terminal.Render.utf8s _ ++ [0x0A]), List.append_assoc, unstyled_utf8s,
      List.singleton_append, unstyled_cons (b := 0x0A) (by decide), unstyled_nil]
  · have := unstyled_rows p (Listing.rowPiecesIn width (Listing.layoutOf rows width.isSome)) rows []
    simpa only [List.append_nil, unstyled_nil] using this

/-- **`ls` prints its rows**: a plain listing prints each row's text in the view's layout, within
the terminal's width when it is known, on a line of its own, or `no sessions` when there is no
row. -/
theorem terminalListing_printed (width : Option Nat) (rows : List (List (String × String))) :
    Listing.terminalListing .plain width rows =
      Listing.printed
        (Listing.rowText width
          (Listing.Layout.of (drawnWidth Terminal.Vt.charWidth) Listing.cells rows width.isSome))
        rows := by
  rw [Listing.terminalListing_plain, ← Listing.layoutOf_eq]
  unfold Listing.printed
  split
  · rw [utf8s_printable
        (by
          simp only [Printable]; decide)]
    decide
  · congr 1
    funext r
    rw [List.flatMap_append, utf8s_printable (Listing.rowText_printable _ _ r)]
    rfl

/-! ## What `ls` prints in styles

In a paint `ls` prints what `Listing.styled` prints of the rows' texts: each row's attention mark
and state icon between the sequence that selects its style as the paint keeps it and the one that
resets every attribute, as the terminal's specification writes a control sequence, and every other
character as itself. -/

/-- Characters with no style are their UTF-8. -/
theorem paint_nil (cs : List Char) : Listing.paint [] cs = cs.flatMap String.utf8EncodeChar := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [Listing.paint, ih, List.flatMap_cons]

/-- With no style, a listing in color is the plain one: `Listing.styled` of no style prints what
`Listing.printed` prints. -/
theorem styled_none (rowText : List (String × String) → List Char)
    (rows : List (List (String × String))) :
    Listing.styled (fun _ => []) rowText rows = Listing.printed rowText rows := by
  unfold Listing.styled Listing.printed
  split <;> simp [paint_nil]

/-- Parameters with `;` between them, as linger writes them, are the terminal specification's. -/
theorem params_digits :
    ∀ ps : List Nat,
      Terminal.Vt.Ref.params ps = ((ps.map Terminal.Render.digits).intersperse [0x3B]).flatten
  | [] => rfl
  | [n] => by simp [Terminal.Vt.Ref.params, Terminal.Vt.Conform.dec_eq_digits]
  | n :: m :: ns => by
    simp only [Terminal.Vt.Ref.params, params_digits (m :: ns), Terminal.Vt.Conform.dec_eq_digits,
      List.map_cons, List.intersperse_cons_cons, List.flatten_cons, List.append_assoc]

/-- **A style linger writes is the terminal's select graphic rendition**: `CSI`, the style's
parameters and `m`, as the terminal's specification writes it. -/
theorem sgr_csi (params : List Nat) : Listing.sgr params = Terminal.Vt.Ref.csi params 0x6D := by
  simp only [Listing.sgr, Terminal.Vt.Ref.csi, Terminal.Render.csiB, params_digits]

/-- A row in a paint, on its line, is its text, with its line feed, in its badges' styles as the
paint keeps them. -/
private theorem renderPieces_badges (p : Listing.Paint) (width : Option Nat)
    (layout : Listing.Layout) (info : List (String × String)) :
    Listing.renderPieces p (Listing.rowPiecesIn width layout info) ++ [0x0A] =
      Listing.paint ((Listing.badges Status.ofAttentionName Status.ofName info).map p.keep)
        (Listing.rowText width layout info ++ ['\n']) := by
  obtain ⟨text, h⟩ := Listing.rowPiecesIn_eq width layout info
  have pt : ∀ c ∈ text, Printable c := by
    intro c hc
    apply Listing.rowText_printable width layout info c
    unfold Listing.rowText
    rw [h]
    simp [hc]
  have pm :
    ∀ c ∈ [Status.mark (Status.ofAttentionName ((info.lookup "attention").getD ""))],
      Printable c := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    cases Status.ofAttentionName ((info.lookup "attention").getD "") <;> decide
  have pi : ∀ c ∈ [Status.icon (Status.ofName ((info.lookup "status").getD ""))], Printable c := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    cases Status.ofName ((info.lookup "status").getD "") <;> decide
  have pb : ∀ c ∈ [' '], Printable c := by decide
  have nl : String.utf8EncodeChar '\n' = [0x0A] := by decide
  unfold Listing.rowText
  rw [h]
  cases hm :
      p.keep (Status.markStyle (Status.ofAttentionName ((info.lookup "attention").getD ""))) <;>
    cases hi : p.keep (some (Status.style (Status.ofName ((info.lookup "status").getD "")))) <;>
    simp [Listing.renderPieces, Listing.badges, Listing.paint, hm, hi, Listing.Paint.keep_none,
      sgr_csi, utf8s_printable pm, utf8s_printable pi, utf8s_printable pb, utf8s_printable pt,
      paint_nil, nl]

/-- **`ls` prints its rows in styles**: a listing in a paint is what `Listing.styled` prints of
each row's text in the view's layout, within the terminal's width when it is known, each row's
attention mark and state icon in their styles as the paint keeps them. -/
theorem terminalListing_styled (p : Listing.Paint) (width : Option Nat)
    (rows : List (List (String × String))) :
    Listing.terminalListing p width rows =
      Listing.styled
        (fun row => (Listing.badges Status.ofAttentionName Status.ofName row).map p.keep)
        (Listing.rowText width
          (Listing.Layout.of (drawnWidth Terminal.Vt.charWidth) Listing.cells rows width.isSome))
        rows := by
  rw [terminalListing_pieces, ← Listing.layoutOf_eq]
  unfold Listing.styled
  split
  · rw [utf8s_printable
        (by
          simp only [Printable]; decide)]
    decide
  · congr 1
    funext r
    exact renderPieces_badges p width _ r

/-- A window title linger sets is clean: one OSC 2 whose payload is printable. -/
theorem title_ansi_clean (title : String) : Clean (Terminal.Title.ansi title) := by
  have printable : ∀ c ∈ Terminal.Title.payload title, Printable c := fun c hc =>
    Terminal.Title.payload_safe title c hc
  refine ⟨[.title (Terminal.Title.payload title)], by simpa [Piece.Ok] using printable, ?_⟩
  simp [Terminal.Title.ansi, Piece.bytes, (utf8s_printable printable).symm]

theorem title_update_clean (v : Terminal.Vt.Parser) (title : String) :
    Clean (Terminal.Title.update v title) := by
  unfold Terminal.Title.update
  split
  · exact title_ansi_clean title
  · exact clean_nil

/-- A window title linger sets is drawn as written when its title holds no bidirectional control:
making its payload printable puts none in. -/
theorem title_ansi_drawn (title : String)
    (free : ∀ c ∈ title.toList, Target.Name.bidiControl c = false) :
    Drawn (Terminal.Title.ansi title) := by
  have printable : ∀ c ∈ Terminal.Title.payload title, Printable c := fun c hc =>
    Terminal.Title.payload_safe title c hc
  have bidi : ∀ c ∈ Terminal.Title.payload title, Target.Name.bidiControl c = false := by
    intro c hc
    simp only [Terminal.Title.payload, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    rw [Listing.bidiControl_textChar]
    exact free d (List.mem_of_mem_take hd)
  refine ⟨[.title (Terminal.Title.payload title)], ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨printable, bidi⟩
  · simp [Terminal.Title.ansi, Piece.bytes, (utf8s_printable printable).symm]

/-- A title's update is drawn as written when its title holds no bidirectional control. -/
theorem title_update_drawn (v : Terminal.Vt.Parser) (title : String)
    (free : ∀ c ∈ title.toList, Target.Name.bidiControl c = false) :
    Drawn (Terminal.Title.update v title) := by
  unfold Terminal.Title.update
  split
  · exact title_ansi_drawn title free
  · exact drawn_nil

/-- A control sequence with no intermediate byte, as the terminal package writes it, is the spec's
piece. -/
theorem csi_write_bytes (priv : Bool) (params : List Nat) (final : UInt8) :
    (Terminal.Render.Write.csi priv params [] final).bytes =
      (Piece.csi priv params final).bytes := by
  simp [Terminal.Render.Write.bytes, Piece.bytes, params_digits, funext render_digits]

/-- A control sequence with no intermediate byte that linger may write is clean. -/
theorem clean_csi_write {priv : Bool} {params : List Nat} {final : UInt8}
    (ok : (Piece.csi priv params final).Ok) :
    Clean (Terminal.Render.Write.csi priv params [] final).bytes := by
  rw [csi_write_bytes]
  exact clean_piece ok

/-- The tab stops the handback writes are clean, at every width: every stop cleared, the cursor
moved to a column and a stop set there, and a stop every eight columns. -/
theorem tabStops_clean (width : Nat) :
    Clean ((Terminal.Render.tabStops width).flatMap Terminal.Render.Write.bytes) := by
  refine clean_flatMap fun w hw => ?_
  simp only [Terminal.Render.tabStops, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl
  · split at hw
    · simp at hw
    · simp only [List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_range, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | ⟨i, -, rfl | rfl⟩
      · exact clean_csi_write (by simp [Piece.Ok])
      · exact clean_csi_write (by simp [Piece.Ok])
      · exact clean_piece (p := .esc 0x48) (by simp [Piece.Ok])
  · exact clean_csi_write (by simp [Piece.Ok])

/-- The handback is clean, at every width: the end of a string, the margins off, the visit to the
alternate screen with its stop every eight columns and kitty's keyboard flags popped there, the
main screen, the end of a hyperlink and the colours back to the terminal's own; the tab stops; then
the pieces that reset what an application may have left on, the terminal's own cursor shape and
the keyboard quiet among them, and an empty title. -/
theorem leaveAnsi_clean (width : Nat) : Clean (Terminal.Render.leaveAnsi width) := by
  unfold Terminal.Render.leaveAnsi Terminal.Render.handback
  rw [List.flatMap_append, List.flatMap_append]
  refine clean_append (clean_append ?_ (tabStops_clean width)) ?_
  · refine
      ⟨[.esc 0x5C, .csi true [69] 0x6C, .csi true [1049] 0x68, .csi true [5] 0x57,
          .marked 0x3C [99] 0x75, .csi true [1049] 0x6C, .unlink, .colourReset 104,
          .colourReset 110, .colourReset 111, .colourReset 112],
        by simp [Piece.Ok], ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, Terminal.Render.Write.bytes, Terminal.Keys.pop,
      params_digits]
    simp [Piece.bytes, digits, render_digits, Terminal.Vt.Conform.dec_eq_digits]
  · refine
      ⟨[.csi false [4] 0x6C, .csi true [12] 0x6C, .shapeDefault, .shapeOwn, .csi true [25] 0x68,
          .csi true [2004] 0x6C, .csi true [9] 0x6C, .csi true [1000] 0x6C, .csi true [1001] 0x6C,
          .csi true [1002] 0x6C, .csi true [1003] 0x6C, .csi true [1005] 0x6C,
          .csi true [1006] 0x6C, .csi true [1015] 0x6C, .csi true [1016] 0x6C,
          .csi true [1004] 0x6C, .csi true [1034] 0x6C, .csi true [1] 0x6C, .esc 0x3E,
          .marked 0x3E [4] 0x6D, .marked 0x3C [99] 0x75, .csi true [5] 0x6C, .csi true [6] 0x6C,
          .csi true [7] 0x68, .csi true [2026] 0x6C, .csi false [] 0x72, .ascii false, .ascii true,
          .shiftIn, .csi false [999, 1] 0x48, .csi false [0] 0x6D, .title []],
        by simp [Piece.Ok], ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, Terminal.Render.Write.bytes,
      Terminal.Keys.reset, Terminal.Keys.pop, params_digits]
    simp [Piece.bytes, digits, render_digits]

/-- What a client writes to hand a terminal of any width back from between sequences and characters
is clean, the handback alone, and from inside a sequence, a string or a character it is CAN, which
cancels it, then that. -/
theorem leaveFrom_clean (width : Nat) :
    Clean (Terminal.Render.leaveFrom true width) ∧
      Terminal.Render.leaveFrom false width = 0x18 :: Terminal.Render.leaveFrom true width := by
  have e (b : Bool) :
    Terminal.Render.leaveFrom b width =
      (if b then [] else [0x18]) ++ Terminal.Render.leaveAnsi width := by
    simp only [Terminal.Render.leaveFrom]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact leaveAnsi_clean width
  · rw [e, e]
    rfl

/-- The screen `capture` prints is clean: printable characters and line feeds. -/
theorem screenText_clean (v : Terminal.Vt.Vt) : Clean (Terminal.Render.screenText v) := by
  obtain ⟨cs, text, safe⟩ := Terminal.screenText_text v
  rw [text]
  exact clean_text fun c hc => (safe c hc).elim (fun h => .inr (.inl h)) .inl

/-- The history `capture --history` prints is clean: printable characters and line feeds. -/
theorem history_clean (v : Terminal.Vt.Vt) : Clean (Terminal.Render.history v) := by
  obtain ⟨cs, text, safe⟩ := Terminal.history_text v
  rw [text]
  exact clean_text fun c hc => (safe c hc).elim (fun h => .inr (.inl h)) .inl

/-- `ESC c`, which resets a terminal, begins no clean bytes: no piece starts with it. -/
theorem not_clean_reset_prefix (rest : List UInt8) : ¬Clean (0x1B :: 0x63 :: rest) := by
  rintro ⟨pieces, ok, eq⟩
  cases pieces with
  | nil => cases eq
  | cons p more =>
    have first := ok p (by simp)
    cases p with
    | text c =>
      have printable : ∀ c' ∈ [c], Printable c' := by simpa [Piece.Ok] using first
      have noEsc := Terminal.Render.utf8s_no_esc [c]
      rw [utf8s_printable printable] at noEsc
      simp only [List.flatMap_cons, Piece.bytes, List.flatMap_nil, List.append_nil] at eq noEsc
      cases h : String.utf8EncodeChar c with
      | nil => exact absurd h (by simp)
      | cons b bs =>
        rw [h] at eq noEsc
        have : b = 0x1B := by simpa using congrArg List.head? eq
        exact noEsc b (by simp) this
    | lf => simp [Piece.bytes] at eq
    | cr => simp [Piece.bytes] at eq
    | tab => simp [Piece.bytes] at eq
    | csi priv params final => simp [Piece.bytes] at eq
    | title cs => simp [Piece.bytes] at eq
    | esc final =>
      simp only [Piece.Ok] at first
      simp only [List.flatMap_cons, Piece.bytes, List.cons_append, List.nil_append,
        List.cons.injEq] at eq
      rcases first with rfl | rfl | rfl <;> simp at eq
    | ascii g1 => cases g1 <;> simp [Piece.bytes] at eq
    | shiftIn => simp [Piece.bytes] at eq
    | shapeDefault => simp [Piece.bytes] at eq
    | shapeOwn => simp [Piece.bytes] at eq
    | notify cs => simp [Piece.bytes] at eq
    | unlink => simp [Piece.bytes] at eq
    | colourReset code => simp [Piece.bytes] at eq
    | marked marker params final => simp [Piece.bytes] at eq

/-- `ESC c`, which resets a terminal, is not clean. -/
theorem not_clean_reset : ¬Clean [0x1B, 0x63] := not_clean_reset_prefix []

/-- A number's decimal digits are some bytes. -/
theorem digits_ne_nil (n : Nat) : digits n ≠ [] := by
  rw [digits]
  split <;> simp

/-- A number's decimal digits are digits: `0` to `9`. -/
theorem digits_range (n : Nat) : ∀ b ∈ digits n, 0x30 ≤ b ∧ b ≤ 0x39 := by
  intro b hb
  rw [← render_digits] at hb
  exact Terminal.Render.digits_range n b hb

/-- `ESC [ 2 K`, which erases a line, begins no clean bytes: a control sequence linger writes that
starts with `ESC [ 2` goes on with a digit, a separator or a final byte other than `K`. -/
theorem not_clean_erase_line_prefix (rest : List UInt8) :
    ¬Clean (0x1B :: 0x5B :: 0x32 :: 0x4B :: rest) := by
  rintro ⟨pieces, ok, eq⟩
  cases pieces with
  | nil => cases eq
  | cons p more =>
    have first := ok p (by simp)
    cases p with
    | text c =>
      have printable : ∀ c' ∈ [c], Printable c' := by simpa [Piece.Ok] using first
      have noEsc := Terminal.Render.utf8s_no_esc [c]
      rw [utf8s_printable printable] at noEsc
      simp only [List.flatMap_cons, Piece.bytes, List.flatMap_nil, List.append_nil] at eq noEsc
      cases h : String.utf8EncodeChar c with
      | nil => exact absurd h (by simp)
      | cons b bs =>
        rw [h] at eq noEsc
        have : b = 0x1B := by simpa using congrArg List.head? eq
        exact noEsc b (by simp) this
    | lf => simp [Piece.bytes] at eq
    | cr => simp [Piece.bytes] at eq
    | tab => simp [Piece.bytes] at eq
    | csi priv params final =>
      cases priv with
      | true => simp [Piece.bytes] at eq
      | false =>
        cases params with
        | nil =>
          -- with no parameter, `2` is the final byte
          simp only [List.flatMap_cons, Piece.bytes, Bool.false_eq_true, ↓reduceIte, List.map_nil,
            List.intersperse_nil, List.flatten_nil, List.nil_append, List.cons_append,
            List.cons.injEq, true_and] at eq
          obtain ⟨rfl, -⟩ := eq
          simp [Piece.Ok] at first
        | cons n
          ns =>
          obtain ⟨d, ds, hd⟩ : ∃ d ds, digits n = d :: ds :=
            match h : digits n with
            | [] => absurd h (digits_ne_nil n)
            | d :: ds => ⟨d, ds, rfl⟩
          have range := digits_range n
          rw [hd] at range
          cases ds with
          | cons d' ds' =>
            -- the first parameter goes on with a digit
            have digit := (range d' (by simp)).2
            simp only [List.flatMap_cons, Piece.bytes, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, hd, List.nil_append, List.cons_append] at eq
            cases ns with
            | nil =>
              simp only [List.map_nil, List.intersperse_singleton, List.flatten_cons,
                List.flatten_nil, List.append_nil, List.cons_append, List.cons.injEq,
                true_and] at eq
              rw [eq.2.1] at digit
              exact absurd digit (by decide)
            | cons m
              ms =>
              simp only [List.map_cons, List.intersperse_cons_cons, List.flatten_cons,
                List.cons_append, List.cons.injEq, true_and] at eq
              rw [eq.2.1] at digit
              exact absurd digit (by decide)
          | nil =>
            cases ns with
            | nil =>
              -- the parameter `2` alone, then the final byte `K`
              simp only [List.flatMap_cons, Piece.bytes, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.map_nil, List.intersperse_singleton, List.flatten_cons,
                List.flatten_nil, List.append_nil, hd, List.nil_append, List.cons_append,
                List.cons.injEq, true_and] at eq
              obtain ⟨-, rfl, -⟩ := eq
              simp [Piece.Ok] at first
            | cons m ms =>
              -- the parameter `2`, then a separator
              simp only [List.flatMap_cons, Piece.bytes, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.intersperse_cons_cons, List.flatten_cons, hd, List.nil_append,
                List.cons_append, List.cons.injEq, true_and] at eq
              exact absurd eq.2.1 (by decide)
    | title cs => simp [Piece.bytes] at eq
    | esc final =>
      simp only [Piece.Ok] at first
      simp only [List.flatMap_cons, Piece.bytes, List.cons_append, List.nil_append,
        List.cons.injEq] at eq
      rcases first with rfl | rfl | rfl <;> simp at eq
    | ascii g1 => cases g1 <;> simp [Piece.bytes] at eq
    | shiftIn => simp [Piece.bytes] at eq
    | shapeDefault => simp [Piece.bytes] at eq
    | shapeOwn => simp [Piece.bytes] at eq
    | notify cs => simp [Piece.bytes] at eq
    | unlink => simp [Piece.bytes] at eq
    | colourReset code => simp [Piece.bytes] at eq
    | marked marker params final =>
      -- the third byte is the marker, `>` or `<`, not `2`
      simp only [List.flatMap_cons, Piece.bytes, List.cons_append, List.cons.injEq, true_and] at eq
      simp only [Piece.Ok] at first
      rcases first with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at eq

end Linger.Display
