module

public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.Status
import Linger.Display.CoreCode.View
import Linger.Display.CoreCode.Title
import Linger.Display.CoreCode.Alert
import ExactJSON.Codec
import ExactJSON.Solution.Render
import Terminal.CoreCode.Render

public section

/-! # Linger.Display.Listing — a `list` row's identity

The headline `listing_exact` (`Challenge.lean`, part 12): a listed session's *identity* is a
function of its socket filename alone, never of the `info` reply the daemon returns. A daemon too
busy to answer within the poll window still lists under its real name; and — because that same row
set is the porcelain a remote `-r` parses — a peer cannot rename or blank another session's row by
crafting a reply. `Inventory.localRows` builds every local row through `rowFields`, so the property
is *proved* (Linger/Display/Proofs/Listing.lean) rather than asserted at the call site. -/

namespace Linger.Display.Listing

/-- A session's listing fields, from its socket filename and the
key/values it reported. The leading `name` is always the socket filename,
which the caller has already validated; any `name` the reply tried to set
is dropped, so the row's identity is independent of the reply. -/
def rowFields (socketName : String) (info : List (String × String)) : List (String × String) :=
  ("name", socketName) :: info.filter (·.1 != "name")

/-! ## The row's status

`Status.classify` needs observations from two sources: the daemon reports
`progress`/`running`/`unseen`/`asks`/`exit` in its `info` reply, and the caller supplies what only
it can know, as the `Row` it passes — whether a socket accepted the connection and, for a
session without one, what its name's end record says. Splitting it this way is what makes
row identity extend to the status column: an absent or partial reply cannot make a
row look healthier than it is, because `daemonUp` comes from the caller and
`known` requires the `pid` or `cmd` field every real reply carries.
-/

open Linger.Display.Status (Status classify ofName ofAttentionName)

/-- One boolean from the reply, defaulting to `false` when absent or
malformed — a reply cannot make a row *more* alive by omission. -/
private def flag (info : List (String × String)) (key : String) : Bool :=
  info.lookup key == some "true"

/-- Did the daemon actually answer? A connection can succeed while the daemon
is too busy to fill in the reply within the window, and the row must not then
be reported as a healthy idle session. `pid`/`cmd` are the fields a real reply
always carries, so their absence is the signal. -/
private def answered (info : List (String × String)) : Bool :=
  info.any (fun kv => (kv.1 == "pid" || kv.1 == "cmd") && kv.2 != "")

/-- The status a row displays. Only a live row consults the daemon's reply; a row whose program
exited by itself with nobody attached, the only exit a checkpoint is kept for, has news nobody saw;
one with no checkpoint either has none, as no session is left to look at; and a remote row shows
its peer's attention, and its peer's state while the peer reports it live, or once the peer says
its program ended. -/
def rowStatus : Row → Status
  | .live info =>
    classify
      { known := answered info,
        -- a daemon that a signal stopped, which saved the session, holds the name only for its
        -- last writes, and an attach then resumes the session
        daemonUp := (info.lookup "saved").isNone,
        -- a reply's exit status is read only here, for a live row: a socket-less row's
        -- comes from its end record (`ended`), so a reply can never make one look like a
        -- completed run
        exit := (info.lookup "exit").bind String.toNat?,
        progress := Status.progressOfName ((info.lookup "progress").getD ""),
        running := flag info "running",
        -- a daemon older than the field `running` meant by `unseen` any output since the look,
        -- which is not what unread lines mean, so its `unseen` is read as no news
        unseen := (info.lookup "running").isSome && flag info "unseen", asks := flag info "asks" }
  | .stale => ⟨.none, .resumable⟩
  | .ended status => classify { daemonUp := false, exit := some status, unseen := true }
  | .recorded status => classify { daemonUp := false, exit := some status }
  | .broken => ⟨.none, .unknown⟩
  | .remote live peerAttention peerStatus =>
    -- a session the peer lists as saved shows how its program ended, and never what only a
    -- running session can show
    let state := ofName peerStatus
    ⟨ofAttentionName peerAttention,
      if live || state == .exitedOk || state == .exitedBad then state else .resumable⟩
  | .published progress running unseen asks => classify { progress, running, unseen, asks }

/-- A status's porcelain fields: its state's name as `status` and its attention's as
`attention`, each one machine-readable word. -/
def statusFields (st : Status) : List (String × String) :=
  [("status", Status.name st.state), ("attention", Status.attentionName st.attention)]

/-- A record's status, read back from the fields `statusFields` writes: a missing state is
unknown and a missing attention none. -/
def statusOf (info : List (String × String)) : Status :=
  ⟨ofAttentionName ((info.lookup "attention").getD ""), ofName ((info.lookup "status").getD "")⟩

/-! ## Rendering the human-readable listing

The daemon's info reply is framed by `infoText` (`infoText_records`); the CLI prints porcelain
from those parsed records. The *human* listing is different: it is printed straight to a
terminal, so a control byte in a `cmd`, a description, a checkpoint filename or a `-r` host
would execute as an escape sequence. Rather than scrub at the call site — an audit that has to
be redone whenever a new field is displayed — the row is rendered here, in the core, through
`Render.utf8s` (which maps every C0/DEL codepoint to U+FFFD), and `Linger/Display/Proofs/Listing.lean` proves
the result carries no control byte for *any* `info`. That is the same move `infoText` makes for
the daemon's reply, one layer out.

Rendering here also lets the column alignment be a property of the whole row *set* (the name
column is as wide as the widest name), which a per-`IO.println` call site cannot express. -/

open Terminal.Render (utf8s dropTrailingBlanks textChar)

/-- Text and optional badge style stay separate until a terminal renderer has
clipped the text, and the name span lets a selector emphasize the name without
parsing rendered text. -/
structure RowPiece where
  /-- The characters to display, already printable. -/
  text : List Char
  /-- The SGR parameters of the badge style the piece takes; names and detail text never carry
  one. -/
  style : Option (List Nat) := none
  /-- The session name's offset and length within `text`, in Unicode scalars. -/
  nameSpan : Option (Nat × Nat) := none
  deriving BEq, Repr

/-! ## What a row shows

A row shows the session's present after its status and name, each field from its one source
(`sources`): the user's description, else the program's own title (`caption`); while the session
asks (`⚑`), the text of its program's last notification since the session was last looked at
(`notice`); how the last command that finished since then ended, as its shell's marks reported it
(`lastText`); the program in the terminal's foreground, unless it is the session's login shell at
its prompt (`program`); that program's directory; how long ago the session last printed; and its
watchers. A field appears only when it adds something: the program when the caption does not
already name it, the directory when the caption does not already hold it, and no text twice. The
user's words outrank the program's, which outrank the operating system's. -/

/-- The cells after the name, in order, each from its own fields (`cellSources`): the caption,
the program, its directory, the age and the watchers. -/
def cells (info : List (String × String)) : List String :=
  [captionCell Status.ofName Status.ofAttentionName (caption (only (cellSources.getD 0 []) info))
      (only (cellSources.getD 0 []) info),
    program (only (cellSources.getD 1 []) info),
    dirCell (caption (only (cellSources.getD 2 []) info)) (only (cellSources.getD 2 []) info),
    ageCell Status.ofName (only (cellSources.getD 3 []) info),
    watchCell (only (cellSources.getD 4 []) info)]

/-- The record a row reads: the `sources` fields of `info`, in their order. A row built from it
cannot show any other field. -/
def project (info : List (String × String)) : List (String × String) := only sources info

/-- The columns `cs` takes on a terminal as linger draws it (`drawnColumns`): a wide character
two, a mark none, a VS16 that widens a glyph of one column one more, a flag two, and a
bidirectional control, drawn as U+FFFD, one. -/
def cols (cs : List Char) : Nat := drawnColumns cs

/-- How many characters of `cs` the longest start that fits `room` columns as linger draws it
takes, each glyph whole (`fit`): after `i` characters, with the terminal's reference at `t` as it
types them, and `last` the most characters before a glyph that fit. -/
def fitCount (room : Nat) (t : Terminal.Vt.Ref.Typing) (i last : Nat) : List Char → Nat
  | [] => i
  | c :: cs =>
    if (t.type (drawnChar c)).columns ≤ room then
      fitCount room (t.type (drawnChar c)) (i + 1) (if t.joins (drawnChar c) then last else i) cs
    else if t.joins (drawnChar c) then last else i

/-- The longest start of `cs` that fits `room` columns as linger draws it, each glyph whole. -/
def takeCols (room : Nat) (cs : List Char) : List Char :=
  cs.take (fitCount room Terminal.Vt.Ref.Typing.start 0 0 cs)

/-- Cut `cs` to `room` columns from the right: whole when it fits, else what fits before an
ellipsis, each glyph whole, its trailing blanks dropped. -/
def cut (room : Nat) (cs : List Char) : List Char :=
  if cols cs ≤ room then cs
  else if room = 0 then [] else dropTrailingBlanks (takeCols (room - 1) cs) ++ ['…']

/-- `cs` padded with blanks to `width` display columns. -/
def pad (width : Nat) (cs : List Char) : List Char := cs ++ List.replicate (width - cols cs) ' '

/-- The parts of a row after its name, from the fields `rest`: each cell, cut to its column's
width and padded to it, between two spaces, so cells stand two spaces apart and the first one
space after the name, and nothing for a column of width zero. -/
def segments (layout : Layout) (rest : List (String × String)) : List (List Char) :=
  layout.widths.zipIdx.map fun (w, i) =>
    if w = 0 then [] else ' ' :: pad w (cut w ((cells rest).getD i "").toList) ++ [' ']

/-- A row's parts, one to a column, as a terminal shows them: the attention's mark and a space,
the state's glyph and a space (`row_pair`), the name padded to the name column, then the cells
(`segments`), each character printable and drawn (`drawnText`), a bidirectional control as U+FFFD.
Each part takes the display columns `Layout.spans` gives it while the name fits its column
(`columns_aligned`). -/
def columns (layout : Layout) (info : List (String × String)) : List (List Char) :=
  [[Status.mark (ofAttentionName (look info "attention")), ' '],
      [Status.icon (Status.ofName (look info "status")), ' '],
      (pad layout.nameCol (look info "name").toList).map (drawnText textChar)] ++
    (segments layout (project info)).map (·.map (drawnText textChar))

/-- A row's pieces within `width` display columns, if any: the attention's mark, a space and the
state's glyph, the two badges, then the name and what `after` shows after it, already printable.
The badges and the name are never cut; what follows shrinks from the right to fit. Every untrusted
value is made printable before a renderer sees it, including C1 controls that can otherwise be
interpreted as terminal commands. -/
def piecesOf (width : Option Nat) (name attention status : String) (after : List Char) :
    List RowPiece :=
  let a := ofAttentionName attention
  let st := Status.ofName status
  let name := name.toList
  let tail := dropTrailingBlanks after
  let tail :=
    match width with
    | some w => cut (w - 4 - cols name) tail
    | none => tail
  [{ text := [Status.mark a], style := Status.markStyle a }, { text := [' '] },
    { text := [Status.icon st], style := some (Status.style st) },
    { text := (' ' :: name).map (drawnText textChar) ++ tail, nameSpan := some (1, name.length) }]

/-- A row's pieces within `width` display columns, if any, from the fields `sources` names: the
badge, then its parts one to a column (`columns`), the name's padding and each cell in its column,
from the fields `sources` names. -/
def rowPiecesIn (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    List RowPiece :=
  piecesOf width (look info "name") (look info "attention") (look info "status")
    (((columns layout info).drop 2).flatten.drop (look info "name").length)

/-- One shared row of any width: the two badges, aligned name and the session's present. -/
def rowPieces (layout : Layout) (info : List (String × String)) : List RowPiece :=
  rowPiecesIn none layout info

/-- A row's characters within `width`, if any: what a terminal shows of it. -/
def rowText (width : Option Nat) (layout : Layout) (info : List (String × String)) : List Char :=
  (rowPiecesIn width layout info).flatMap (·.text)

/-- The layout of a view of `rows`: the name column as wide as the widest name, and each later
column as wide as its widest cell, up to its cap (`caps`) when `capped`, a longer value cut with
`…`. -/
def layoutOf (rows : List (List (String × String))) (capped : Bool := true) : Layout where
  nameCol := rows.foldl (fun m r => max m (cols (look r "name").toList)) 0
  widths :=
    caps.zipIdx.map fun (cap, i) =>
      let widest := rows.foldl (fun m r => max m (cols ((cells (project r)).getD i "").toList)) 0
      if capped then min cap widest else widest

/-- A home directory's place in a directory: `~` for the home itself and `~/…` below it. -/
def tilde (home dir : String) : String :=
  if home.isEmpty || home == "/" then dir
  else
    if dir == home then "~"
    else if dir.startsWith (home ++ "/") then "~" ++ (dir.drop home.length).toString else dir

/-- A row with its foreground directory shortened with `~` under `home`, for a human reader. -/
def atHome (home : String) (info : List (String × String)) : List (String × String) :=
  info.map fun (k, v) => if k == "fgdir" then (k, tilde home v) else (k, v)

/-- Plain bytes, including when redirected: styles are deliberately absent. -/
def humanRow (layout : Layout) (info : List (String × String)) : List UInt8 :=
  utf8s ((rowPieces layout info).flatMap (·.text))

/-- `CSI <params> m`, select graphic rendition: the sequence that sets a style, its parameters
in decimal separated by `;`. -/
def sgr (params : List Nat) : List UInt8 :=
  Terminal.Render.csiB ++ ((params.map Terminal.Render.digits).intersperse [0x3B]).flatten ++ [0x6D]

/-- Render already-separated row pieces, each piece's style as `paint` keeps it
(`Paint.keep`). Styling surrounds only the badge and resets immediately, so names and details
retain the default foreground. -/
private def renderPieces (paint : Paint) (pieces : List RowPiece) : List UInt8 :=
  pieces.flatMap fun piece =>
    let text := utf8s piece.text
    match paint.keep piece.style with
    | some style => sgr style ++ text ++ sgr [0]
    | none => text

/-- The whole human-readable listing, one LF-terminated row per session (or the
empty-state line), with the same row pieces as the picker, each within `width` display columns
when it is given, its badges' styles as `paint` keeps them. The columns are the set's
(`layoutOf`), so each field starts at one column in every row; the columns' caps apply only within
a width, so a listing written elsewhere than a terminal, or a saved catalog's, which `tmux ls`
writes, cuts no value. Callers choose the paint with `Paint.of`, of `Linger.Os.Env.escapes` and
`Linger.Os.Env.withColor`. -/
def terminalListing (paint : Paint) (width : Option Nat) (rows : List (List (String × String))) :
    List UInt8 :=
  if rows.isEmpty then utf8s "no sessions".toList ++ [0x0A]
  else
    rows.flatMap fun r =>
      (if paint = .plain then utf8s (rowText width (layoutOf rows width.isSome) r)
        else renderPieces paint (rowPiecesIn width (layoutOf rows width.isSome) r)) ++
        [0x0A]

/-! ## Records -/

/-- Text as a listing record holds it: each control character, C0, DEL and C1, as U+FFFD
(`Render.textChar`), so that no key or value holds a character a terminal acts on, and of the
characters ExactJSON escapes (`ExactJSON.mustEscape`) it holds only U+2028 and U+2029
(`records_clean`). -/
def clean (text : String) : String := text.map Terminal.Render.textChar

/-- **Listing rows as records**: each row's fields as its record holds them (`Record.ofRow`), every
key and value clean text (`clean`). -/
def records (rows : List (List (String × String))) : List Record :=
  rows.map fun row => Record.ofRow (row.map fun (key, value) => (clean key, clean value))

/-- **Records as JSON Lines**: each record's canonical JSON object (`ExactJSON.Value.renderTo`)
and a line feed, in order. -/
def jsonLines (records : List Record) : String :=
  records.foldl
    (fun out record => (ExactJSON.Value.renderTo out (ExactJSON.toValue record)).push '\n') ""

/-- **What `ls --porcelain` prints for listing rows**: their records (`records`) as JSON Lines, one
canonical JSON object a line (`jsonLines`). -/
def porcelain (rows : List (List (String × String))) : String := jsonLines (records rows)

end Linger.Display.Listing

namespace Linger.Display

/-- linger's listings, the bundle `listing_exact`, `status_declared`, `writes_clean`,
`views_stable`, `chooser_shows`, `chooser_explicit` and `patient` state: each field is the function
of its name here, in `Linger/Display/CoreSpec.lean` or in `Linger/Display/CoreCode/View.lean`,
`Title.lean` and `Alert.lean`, which the pure code calls by that name and the `WorldCode` modules
through the bundle. -/
def listing : Listings where
  rowFields := Listing.rowFields
  rowStatus := Listing.rowStatus
  terminalListing := Listing.terminalListing
  rowText := Listing.rowText
  columns := Listing.columns
  cells := Listing.cells
  caption := Listing.caption
  program := Listing.program
  porcelain := Listing.porcelain
  sort := View.sort
  before := View.before
  hidden := View.hidden
  compose := Title.compose
  attention := Title.attention
  announce := Alert.announce
  notification := Alert.notification
  held := Alert.held

end Linger.Display
