module

public import Terminal.CoreSpec
public import ExactJSON.Value

public section

/-! # What the status headline theorems mean

A session's status says what linger saw of it in two columns, each a fact of its own: whether
there is something for you since you last looked, its attention, and what the session is, its
state. The observation a listing row is classified from, and the legend line each attention and
each state stands for, are written as predicates on that observation independently of the
classifier that computes them. -/

namespace Linger.Display.Status

/-- Whether there is something for you since you last looked, a row's first column. Three
mutually exclusive answers, read from the bells, notifications and history lines alone: an ask
wins when both hold. -/
inductive Attention where
  /-- `⚑` — the program rang the bell or posted a desktop notification since you looked. -/
  | asked
  /-- `∙` — new lines entered the session's history since you looked, or its program ended
  while nobody was attached. -/
  | unread
  /-- blank — neither. -/
  | none
  deriving DecidableEq, Repr

instance : Inhabited Attention := ⟨.none⟩

/-- What the session is, a row's second column: eight mutually exclusive states, read from the
answer, the daemon, the ending, the progress the program declared and its shell's marks alone. -/
inductive State where
  /-- `?` — no answer: the daemon did not answer, or the saved session could not be read. -/
  | unknown
  /-- `✗` — the program ended any other way: a nonzero exit, a signal, or an ending linger did
  not see. -/
  | exitedBad
  /-- `✓` — the program exited 0. -/
  | exitedOk
  /-- `~` — no daemon, but a checkpoint is on disk whose program was interrupted before it
  ended: attach resumes it. -/
  | resumable
  /-- `!` — its program declared that an error stopped its progress, ConEmu's OSC `9;4` state 2,
  and it still runs. -/
  | errored
  /-- `⣷` — its program says it is working: it declared progress under way, OSC `9;4` state 1 or
  3, or, declaring none, its shell's marks say a command runs. -/
  | working
  /-- `⣤` — its program declared its progress paused, ConEmu's OSC `9;4` state 4. -/
  | paused
  /-- `⣀` — it runs and declares nothing. -/
  | idle
  deriving DecidableEq, Repr

instance : Inhabited State := ⟨.unknown⟩

/-- A row's status: its attention and its state, two columns. -/
structure Status where
  /-- Whether there is something for you. -/
  attention : Attention
  /-- What the session is. -/
  state : State
  deriving Repr

/-- Two statuses are equal when both columns are, decided column by column so that a proof by
`decide` reduces it. -/
instance : DecidableEq Status := fun a b =>
  if h : a.attention = b.attention ∧ a.state = b.state then
    isTrue
      (by
        cases a; cases b; simp_all)
  else
    isFalse fun e =>
      h
        (by
          subst e; exact ⟨rfl, rfl⟩)

instance : Inhabited Status := ⟨⟨.none, .unknown⟩⟩

/-- A state of a running program: `!`, `⣷`, `⣤` or `⣀`. -/
@[expose]
def State.live : State → Bool
  | .errored | .working | .paused | .idle => true
  | _ => false

/-- What a row is classified from. Booleans the runtime computes, so the
classifier depends on nothing else — no clock, no filesystem. Each is a signal's: none is a guess
from timing. The last two are attention's sources and the first five the state's. -/
structure Obs where
  /-- We got a trustworthy answer about this row. -/
  known : Bool := true
  /-- The session's socket is live. -/
  daemonUp : Bool := true
  /-- The status a shell reports for how the program ended, once it has: from the daemon while
  it ends, then from the name's end record, which a socket-less row reads. -/
  exit : Option Nat := none
  /-- The progress the program last declared, ConEmu's OSC `9;4`, `none` when it declared none
  or removed it. -/
  progress : Option Terminal.Mediation.Progress := none
  /-- The program's shell's marks say a command runs. -/
  running : Bool := false
  /-- New lines entered the session's history since it was last looked at (attach, output while
  attached, or capture), or its program ended while nobody was attached. -/
  unseen : Bool := false
  /-- A bell or a desktop notification since the session was last looked at. -/
  asks : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The attention legend, as predicates on an observation: the observation each attention's
line in `linger help` describes. -/
@[expose]
def Attention.Is : Attention → Obs → Prop
  | .asked, o => o.asks = true
  | .unread, o => o.asks = false ∧ o.unseen = true
  | .none, o => o.asks = false ∧ o.unseen = false

/-- The state legend, as predicates on an observation: the observation each state's line in
`linger help` describes. -/
@[expose]
def State.Is : State → Obs → Prop
  | .unknown, o => o.known = false
  | .exitedOk, o => o.known = true ∧ o.exit = some 0
  | .exitedBad, o => o.known = true ∧ ∃ n, o.exit = some n ∧ n ≠ 0
  | .resumable, o => o.known = true ∧ o.exit = none ∧ o.daemonUp = false
  | .errored, o => o.known = true ∧ o.exit = none ∧ o.daemonUp = true ∧ o.progress = some .error
  | .working, o =>
    o.known = true ∧
      o.exit = none ∧
      o.daemonUp = true ∧
      (o.progress = some .normal ∨
        o.progress = some .indeterminate ∨ o.progress = none ∧ o.running = true)
  | .paused, o => o.known = true ∧ o.exit = none ∧ o.daemonUp = true ∧ o.progress = some .paused
  | .idle, o =>
    o.known = true ∧ o.exit = none ∧ o.daemonUp = true ∧ o.progress = none ∧ o.running = false

/-- The legend, as predicates on an observation: a status describes an observation when its
attention and its state each do. -/
@[expose]
def Is (s : Status) (o : Obs) : Prop := s.attention.Is o ∧ s.state.Is o

/-- What an attention means, in the words its line in `linger help` gives it after its mark: the
observation `Attention.Is` states. -/
@[expose]
def Attention.meaning : Attention → String
  | .asked => "a bell or a notification since you looked"
  | .unread => "new lines since you looked, or an ending nobody saw"
  | .none => "nothing since you looked"

/-- What a state means, in the words its line in `linger help` gives it after its glyph: the
observation `State.Is` states. -/
@[expose]
def State.meaning : State → String
  | .errored => "says an error stopped it"
  | .working => "says it is working"
  | .paused => "says it is paused"
  | .idle => "runs and declares nothing"
  | .exitedOk => "ended with status 0"
  | .exitedBad => "ended with a failure status or a signal"
  | .resumable => "not running, saved: attach resumes it"
  | .unknown => "no answer"

/-- A line of the legend: a glyph, two spaces and what it means. -/
@[expose]
def legendLine (glyph : Char) (meaning : String) : String := s!"{glyph}  {meaning}"

/-- The states a convention gives a glyph, each with it: a check mark (`✓`, U+2713) for a program
that exited 0, a ballot X (`✗`, U+2717) for one that ended any other way, a question mark for no
answer, and an exclamation mark for a program that says an error stopped it. -/
@[expose]
def State.conventional : List (State × Char) :=
  [(.exitedOk, '✓'), (.exitedBad, '✗'), (.unknown, '?'), (.errored, '!')]

/-- A wrong classifier: the rule before asks, which lumps a bell and a notification in with the
rest of what a session shows, so a running session that asks shows another status. The headline
that a bell or a notification since the last look makes a running session ask is shown to reject
it. -/
@[expose]
def lumped (classify : Obs → Status) (o : Obs) : Status := classify { o with asks := false }

/-- A wrong classifier: the single glyph before a row had two columns, which shows one of ten
statuses, so a flag hides what a running program does and what it declared hides its new lines.
The headlines that a row shows every attention with every state, and that each column reads only
its own sources, are shown to reject it. -/
@[expose]
def single (classify : Obs → Status) (o : Obs) : Status :=
  if (classify o).state.live then
    if (classify o).attention = .asked then ⟨.asked, .idle⟩
    else if (classify o).state = .idle then classify o else ⟨.none, (classify o).state⟩
  else ⟨.none, (classify o).state⟩

end Linger.Display.Status

namespace Linger.Display.Listing

/-- Where a listing row came from. **A sum type rather than a handful of
`Bool`s on purpose.** The previous signature took `socketPresent`,
`answered` and `ckptLoadable` separately, and a caller passed a literal
`true` for `answered` — so "the daemon did not answer" became unreachable and
a busy session listed as a healthy idle one, even though the theorem about it
was correct. Booleans a caller has to get right are the hazard; each
constructor here carries exactly the facts its case has, so there is no
argument left to pass wrongly. -/
inductive Row where
  /-- A socket accepted the connection; `info` is whatever it replied (possibly
  nothing, if it was too busy). -/
  | live (info : List (String × String))
  /-- No socket, but a checkpoint file is there, and its end record does not say how its
  program ended: the session was interrupted, as by a reboot. -/
  | stale
  /-- No socket, a checkpoint, and an end record saying its program ended with this status, as
  a shell reports it: the session's result, nobody saw it end, until the first attach shows it
  or `kill` discards it. -/
  | ended (status : Nat)
  /-- No socket, and the saved session cannot be read: its end record, which says whether its
  program ended, cannot be read. A checkpoint that will not load would be one too, but the
  listing does not load checkpoints. -/
  | broken
  /-- From a peer's porcelain over ssh: whether the peer lists the session live, and the peer's
  own `attention` and `status` names, read by `Status.ofAttentionName` and `Status.ofName`. -/
  | remote (live : Bool) (peerAttention peerStatus : String)
  /-- A socket whose daemon holds the name, read from the name's end record instead of asking:
  the progress the daemon last saw its program declare, whether its shell's marks said a command
  runs, new lines in its history since the session was last looked at, and a bell or a
  notification since then (`Session.Record.published`). -/
  | published (progress : Option Terminal.Mediation.Progress) (running unseen asks : Bool)
  deriving Repr

/-- The fields of a listing record a human row reads, each from its one source: the socket's
name; the status and how a saved session ended, from the caller and the name's end record;
its attention, from the same reply or record;
`pid` and `cmd`, which tell a busy daemon or a peer's row; `source`, which marks a row a source
linger only reads, as a saved tmux pane's, gives; the description, which only the user
sets, as the field `description`; the title, which the session's program gave its window, the
status text it last gave through `sd_notify`, and the text of its last notification since the
session was last looked at; the command line and exit
status of the last command that finished since then, as its shell's marks reported them; the
login shell and the foreground program, its process and its directory, which the operating system
reports; the seconds since the program last wrote; and the watchers. No other field changes what
a human row shows. -/
@[expose]
def sources : List String :=
  ["name", "attention", "status", "state", "saved", "signal", "outcome", "exit", "pid", "cmd",
    "source", "description", "title", "status_text", "notice", "lastcmd", "lastexit", "login", "fg",
    "fgpid", "fgdir", "idle", "clients"]

/-- The fields a human row prints of, each as clean text: every field it reads (`sources`) but
the processes and the login flag, which only decide what it prints. -/
@[expose]
def shown : List String := sources.filter fun key => !["pid", "fgpid", "login"].contains key

/-- How a view lays out its rows, one field to a column: the name column's width, then the width of
each later column, the caption, the foreground program, its directory, the age and the watchers,
all in the display columns a terminal gives them. -/
structure Layout where
  /-- The name column's width: the widest name's. -/
  nameCol : Nat := 0
  /-- The widths of the columns after the name, in order. -/
  widths : List Nat := []
  deriving DecidableEq, BEq, Repr, Inhabited

/-- The display columns each part of a row laid out by `layout` takes: the attention's mark and a
space, the state's glyph and a space, the name column, then each later column with a space on each side, or nothing for a column no row
fills. -/
@[expose]
def Layout.spans (layout : Layout) : List Nat :=
  2 :: 2 :: layout.nameCol :: layout.widths.map fun w => if w = 0 then 0 else w + 2

/-- The fields each cell after the name reads, in order: the caption, which says how a session
that is not running stands, the program's title or status text or a description an older linger
saved, a notification's text while it asks and how the last command ended; the foreground program, which the
caption may already name; its directory, which the caption may already hold; the age, which a
printing session lacks; and the watchers. -/
@[expose]
def cellSources : List (List String) :=
  [["attention", "status", "state", "saved", "signal", "outcome", "exit", "pid", "cmd", "source",
      "description", "title", "status_text", "notice", "lastcmd", "lastexit"],
    ["fg", "login", "fgpid", "pid", "cmd", "description", "title", "status_text"],
    ["fgdir", "description", "title", "status_text"], ["status", "idle"], ["clients"]]

/-- The name of the program a command line runs: its first word, after the word's last `/`. -/
@[expose]
def command (line : String) : String := (((line.splitOn " ").headD "").splitOn "/").getLast?.getD ""

/-! ## A session's record as JSON

A listing row holds each field a session reports as a key and its text. Its record, as
`ls --porcelain` and `serve` give it, holds each field once, under its key, and as JSON of the
field's kind: a flag as a JSON boolean, a count as a JSON integer, and every other field as a
string. A key's kind is the same in every record, whatever its value, so a field never takes a
second type. -/

/-- A field of a session's record, as JSON holds it: a flag, a count or text. -/
inductive Field where
  /-- A flag, `true` or `false`. -/
  | flag (value : Bool)
  /-- A count, a natural number. -/
  | count (value : Nat)
  /-- Text. -/
  | text (value : String)
  deriving DecidableEq, Repr

/-- The keys whose fields are flags: whether a full-screen application is live, the program asks
for attention, its terminal echoes, the session's program is its login shell, the program said it
is ready, the daemon renames sessions, a command runs and history lines are unread. -/
@[expose]
def flagKeys : List String :=
  ["alt", "asks", "echo", "login", "ready", "renames", "running", "unseen"]

/-- The keys whose fields are counts: how far a watcher is behind, the daemon's build, its
watchers, the terminal's size and cursor, when the session started, the program's exit status,
the foreground program's process, the handoff version, the seconds since the program last wrote,
the last command's exit status, the real-time clock at its last output, the output counter, the
program's process, the signals that ended or saved it and the daemon's wire protocol level. -/
@[expose]
def countKeys : List String :=
  ["behind", "build", "clients", "cols", "created", "cursorx", "cursory", "exit", "fgpid",
    "handoff", "idle", "lastexit", "lastout", "outseq", "pid", "rows", "saved", "signal", "wire"]

/-- **A row's field as its record holds it**: under a flag key, `true` or `false` as a flag; under
a count key, decimal digits as a count; under any other key, the text itself. None for a flag or a
count whose text is neither, which the record leaves out. -/
@[expose]
def Field.of (key value : String) : Option Field :=
  if key ∈ flagKeys then
    if value = "true" then some (.flag true)
    else if value = "false" then some (.flag false) else none
  else if key ∈ countKeys then value.toNat?.map .count else some (.text value)

/-- A field's text as a row holds it: a flag as `true` or `false`, a count in decimal, and text as
itself. -/
@[expose]
def Field.render : Field → String
  | .flag value => if value then "true" else "false"
  | .count value => toString value
  | .text value => value

/-- **A field as JSON**: a flag a boolean, a count an integer and text a string. -/
instance : ExactJSON.ToValue Field where
  toValue
    | .flag value => .boolean value
    | .count value => .integer value
    | .text value => .string value

/-- **A field read from JSON**: a boolean a flag, a natural integer a count and a string text; any
other value is no field. -/
instance : ExactJSON.FromValue Field where
  fromValue?
    | .boolean value => .ok (.flag value)
    | .integer value => if 0 ≤ value then .ok (.count value.toNat) else .error "a count below 0"
    | .string value => .ok (.text value)
    | _ => .error "a field that is not a flag, a count or text"

/-- A session's record: its fields by key, in increasing order of key, as JSON lists an object's
members. -/
abbrev Record : Type := Std.ExtTreeMap String Field

/-- **How deep linger reads JSON**: the bound on nesting, ExactJSON's `maxDepth`, within which
linger reads every JSON text it reads, a line of a listing the chooser reads, a request `serve`
reads and a line a host's `serve` writes, as any JSON text ExactJSON reads (`Value.read`); a text
nested deeper is refused as one that is not JSON is. -/
@[expose]
def depth : Nat := 64

/-- A record with one more field of a row: the field under its key, as `Field.of` reads it, unless
the record holds the key already or `Field.of` does not read it. -/
@[expose]
def Record.add (record : Record) (field : String × String) : Record :=
  match Field.of field.1 field.2 with
  | some read => record.insertIfNew field.1 read
  | none => record

/-- **A row's record**: each field of the row under its key, as `Field.of` reads it, the first of
each key it reads. -/
@[expose]
def Record.ofRow (row : List (String × String)) : Record := row.foldl Record.add ∅

/-- The fields of a record as a row holds them, by increasing key, each as its text
(`Field.render`). -/
@[expose]
def Record.fields (record : Record) : List (String × String) :=
  record.toList.map fun field => (field.1, field.2.render)

/-- A record's text field under `key`, and none when it holds no text there. -/
@[expose]
def Record.text? (record : Record) (key : String) : Option String :=
  match record[key]? with
  | some (.text value) => some value
  | _ => none

/-- The key a record is kept under: its session's name, `""` for a record without one. -/
@[expose]
def Record.key (record : Record) : String := (record.text? "name").getD ""

/-- A wrong part: the porcelain linger printed before canonical JSON, each row a line for each
field, its key, a tab and its value, then a blank line. -/
@[expose]
def tsv (rows : List (List (String × String))) : String :=
  String.join
    (rows.map fun row =>
      String.join (row.map fun (key, value) => key ++ "\t" ++ value ++ "\n") ++ "\n")

end Linger.Display.Listing

namespace Linger.Display

/-- A character a terminal prints: neither a C0 control, DEL nor a C1 control. -/
@[expose]
def Printable (c : Char) : Prop :=
  0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)

/-- A number's decimal digits, as bytes, most significant first. -/
@[expose]
def digits (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (0x30 + n)] else digits (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
termination_by n
decreasing_by omega

/-- One piece of what linger writes to a terminal on its own account: a character, a line
break or tab, or one of the control sequences linger uses. -/
inductive Piece where
  /-- A character, which must be printable. -/
  | text (c : Char)
  /-- Line feed. -/
  | lf
  /-- Carriage return. -/
  | cr
  /-- Horizontal tab. -/
  | tab
  /-- A control sequence: `ESC [`, `?` when it is private, numeric parameters separated by `;`,
  and a final byte. -/
  | csi (priv : Bool) (params : List Nat) (final : UInt8)
  /-- `ESC ] 2 ;`, a window title, `BEL`. -/
  | title (cs : List Char)
  /-- `ESC` and a final byte. -/
  | esc (final : UInt8)
  /-- `ESC (` or, for G1, `ESC )`, and `B`: ASCII in G0 or G1. -/
  | ascii (g1 : Bool)
  /-- Shift in (`SI`): select G0. -/
  | shiftIn
  /-- `ESC [ 0 SP q` (DECSCUSR 0): the terminal's own cursor shape. -/
  | shapeDefault
  /-- `ESC ] 9 ;`, a desktop notification's text, `ESC \`. -/
  | notify (cs : List Char)
  deriving DecidableEq, Repr

/-- A piece's bytes. -/
@[expose]
def Piece.bytes : Piece → List UInt8
  | .text c => String.utf8EncodeChar c
  | .lf => [0x0A]
  | .cr => [0x0D]
  | .tab => [0x09]
  | .csi priv params final =>
    [0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++
      ((params.map digits).intersperse [0x3B]).flatten ++
      [final]
  | .title cs => [0x1B, 0x5D, 0x32, 0x3B] ++ cs.flatMap String.utf8EncodeChar ++ [0x07]
  | .esc final => [0x1B, final]
  | .ascii g1 => [0x1B, if g1 then 0x29 else 0x28, 0x42]
  | .shiftIn => [0x0F]
  | .shapeDefault => [0x1B, 0x5B, 0x30, 0x20, 0x71]
  | .notify cs => [0x1B, 0x5D, 0x39, 0x3B] ++ cs.flatMap String.utf8EncodeChar ++ [0x1B, 0x5C]

/-- The pieces linger may write. Text, titles and notifications are printable. A control sequence selects
graphic rendition (`m`), moves the cursor (`H`), sets the scroll region (`r`), erases the screen
but not its scrollback (`J` with parameters at most 2), resets a mode (`l`), or sets DEC private
mode 7 (autowrap), 25 (cursor shown), 1049 (alternate screen), 2004 (bracketed paste) or 2026
(synchronized update) (`h`).
An escape ends a string (`\`) or selects the keypad's numeric mode (`>`), and the cursor's shape
goes back to the terminal's own. No piece asks the terminal for a reply, resets it or erases its
scrollback, and bracketed paste is the one mode a piece sets that changes what the terminal
sends. -/
@[expose]
def Piece.Ok : Piece → Prop
  | .text c => Printable c
  | .csi priv params final =>
    (priv = false ∧
        (final = 0x6D ∨ final = 0x48 ∨ final = 0x72 ∨ (final = 0x4A ∧ ∀ n ∈ params, n ≤ 2))) ∨
      final = 0x6C ∨ (final = 0x68 ∧ priv = true ∧ ∀ n ∈ params, n ∈ [7, 25, 1049, 2004, 2026])
  | .title cs | .notify cs => ∀ c ∈ cs, Printable c
  | .esc final => final = 0x5C ∨ final = 0x3E
  | .lf | .cr | .tab | .ascii _ | .shiftIn | .shapeDefault => True

/-- Bytes made only of pieces linger may write. -/
@[expose]
def Clean (bytes : List UInt8) : Prop :=
  ∃ pieces : List Piece, (∀ p ∈ pieces, p.Ok) ∧ pieces.flatMap Piece.bytes = bytes

/-- A wrong order: it keeps rows as they arrived, whatever their statuses. The headline that a
view lists the sessions that want attention first is shown to reject it. -/
@[expose]
def View.arrival {α : Type} (_ : α → Status.Status) (rows : List α) : List α := rows

/-- The first key a view orders rows by, whether there is something for you: `⚑` 0, `∙` 1, and
2 for nothing. -/
@[expose]
def View.needs : Status.Attention → Nat
  | .asked => 0
  | .unread => 1
  | .none => 2

/-- The second key a view orders rows by, where a session is in its life: running 0, `!`, `⣷`,
`⣤` and `⣀` in one place, saved 1, `~`, which a resume runs again, ended 2, `✓` and `✗`, and 3 for
`?`, a session linger could not read. -/
@[expose]
def View.lifecycle : Status.State → Nat
  | .errored | .working | .paused | .idle => 0
  | .resumable => 1
  | .exitedOk | .exitedBad => 2
  | .unknown => 3

/-- Rows in the order of `places`, each a list of statuses, every attention's places in turn
from `⚑` to blank. -/
@[expose]
def View.byPlaces {α : Type} (places : List (List Status.State)) (status : α → Status.Status)
    (rows : List α) : List α :=
  ([Status.Attention.asked, .unread, .none].flatMap fun a =>
        places.map fun place => (a, place)).flatMap
    fun (a, place) =>
    rows.filter fun x => (status x).attention == a && place.contains (status x).state

/-- A wrong order: each state has its own place, a working session's before a quiet one's, so
a row moves whenever its program starts or stops saying it works. The headline that a running
session's row keeps its place is shown to reject it. -/
@[expose]
def View.byActivity {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.working], [.paused], [.errored], [.idle], [.resumable], [.exitedOk, .exitedBad], [.unknown]]
    status rows

/-- A wrong order: one that puts ended sessions above those a resume runs again. The headline
that a view is ordered by attention, then by lifecycle, is shown to reject it. -/
@[expose]
def View.endedAboveSaved {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.errored, .working, .paused, .idle], [.exitedOk, .exitedBad], [.resumable], [.unknown]] status
    rows

/-- A wrong order: one that puts a session that ended or can only be resumed above the live ones
of its attention. The headline that no row that ended or can only be resumed sits above a live one
of its attention is shown to reject it. -/
@[expose]
def View.doneAboveLive {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.exitedOk, .exitedBad, .resumable], [.errored, .working, .paused, .idle], [.unknown]] status
    rows

end Linger.Display

namespace Linger.Display.Alert

open Linger.Display.Status (Attention)

/-- A wrong alert: one for every session that asks in each sample, the first included, whether
or not it asked before, and never for the attached session. The headline that an alert fires once
per change into asking is shown to reject it. -/
@[expose]
def everySample (_ : Option (List (String × Attention))) (current : List (String × Attention))
    (own : String) : List String :=
  (current.filter fun row => row.2 == .asked && row.1 != own).map (·.1)

/-- A wrong alert: one for every session that changed into asking since the previous sample, the
attached session included, whose own bell its terminal already hears. The headline that an
alert never names the attached session is shown to reject it. -/
@[expose]
def withSelf (previous : Option (List (String × Attention))) (current : List (String × Attention))
    (_ : String) : List String :=
  match previous with
  | none => []
  | some before => (current.filter fun row => row.2 == .asked && !before.contains row).map (·.1)

end Linger.Display.Alert

/-! ## linger's statuses and listings

What linger shows of a session's status is one bundle, linger's statuses (`Statuses`), which
`status_declared` and `listing_exact` state, and how it lists sessions, orders their rows and their
names, counts what a chooser leaves out, titles a terminal and alerts is another, linger's listings
(`Listings`), which those two, `writes_clean`, `views_stable` and `chooser_explicit` state. Each
wrong bundle below is linger's with one field changed, the part a kill puts in place of linger's. -/

namespace Linger.Display

/-- linger's statuses: how a row's status is classified from what linger observes of it, the
glyphs of its two columns, the legend, the attention summary, and the words porcelain gives each
attention and state and the attention and state each word names. -/
structure Statuses where
  /-- A row's status, classified from what linger observes of its session. -/
  classify : Status.Obs → Status.Status
  /-- An attention's glyph, in a listing's first column. -/
  mark : Status.Attention → Char
  /-- A state's glyph, in a listing's second column. -/
  icon : Status.State → Char
  /-- The legend: a line for each glyph, under its column's heading. -/
  legend : List String
  /-- The attention summary: the asks and the unread, each counted with its mark. -/
  summary : List Status.Attention → String
  /-- The word porcelain gives an attention. -/
  attentionName : Status.Attention → String
  /-- The attention a porcelain word names. -/
  ofAttentionName : String → Status.Attention
  /-- The word porcelain gives a state. -/
  name : Status.State → String
  /-- The state a porcelain word names. -/
  ofName : String → Status.State

/-- linger's listings: a row's fields and its status, a terminal listing, a row's text, columns,
cells, caption and program, `ls --porcelain`'s text, the order of a listing's rows and of names,
the rows a chooser leaves out, a terminal's title, the sessions an alert names and a
notification. It lives in `Type 1`, since its order of rows takes rows of any type. -/
structure Listings : Type 1 where
  /-- A row's fields, of its socket's name and its session's `info` answer. -/
  rowFields : String → List (String × String) → List (String × String)
  /-- The status a listing shows of a row. -/
  rowStatus : Listing.Row → Status.Status
  /-- A terminal listing's bytes, of whether it colors, the terminal's width, if known, and its
  rows. -/
  terminalListing : Bool → Option Nat → List (List (String × String)) → List UInt8
  /-- A row's text, within a width, if any, in a layout. -/
  rowText : Option Nat → Listing.Layout → List (String × String) → List Char
  /-- A row's columns in a layout. -/
  columns : Listing.Layout → List (String × String) → List (List Char)
  /-- A row's cells after its name. -/
  cells : List (String × String) → List String
  /-- A row's caption. -/
  caption : List (String × String) → String
  /-- A row's foreground program. -/
  program : List (String × String) → String
  /-- `ls --porcelain`'s text of a listing's rows. -/
  porcelain : List (List (String × String)) → String
  /-- A listing's rows in order, by each one's status. -/
  sort : {α : Type} → (α → Status.Status) → List α → List α
  /-- Whether one name comes before another. -/
  before : String → String → Bool
  /-- The count of the targets a chooser leaves out, and the counts it names. -/
  hidden : List String → Nat × List (String × Nat)
  /-- A terminal's title, of its session, its application's title, the attention summary and the
  title's capacity. -/
  compose : String → String → String → Nat → String
  /-- The sessions an alert names, of the earlier listing's attentions, if any, the current
  one's and one's own session. -/
  announce :
    Option (List (String × Status.Attention)) →
      List (String × Status.Attention) → String → List String
  /-- A notification's bytes, of a session's name and its notice. -/
  notification : String → String → List UInt8
  /-- The attention an attached client's sample counts of each row, by its name, of each row's
  status, what the sample before it counted, if any, and the rows: a live row whose daemon gave no
  answer within the sample's window keeps what the sample before counted for its name. -/
  held :
    (List (String × String) → Status.Status) →
      Option (List (String × Status.Attention)) →
      List (List (String × String)) → List (String × Status.Attention)

/-- Wrong listings: `L`, but a sample counts each row's attention as its status says, so that a
live row whose daemon did not answer in time counts nothing, as though it no longer asked. The
headline that no verdict rests on a wait shorter than the hang bound rejects them. -/
@[expose]
def Listings.unheld (L : Listings) : Listings :=
  { L with
    held := fun status _ rows =>
      rows.map fun row => ((row.lookup "name").getD "", (status row).attention) }

/-- Wrong statuses: `S`, but every row classified idle with no attention. The headline that a
status is the classification the legend's predicates state is shown to reject them. -/
@[expose]
def Statuses.allIdle (S : Statuses) : Statuses :=
  { S with classify := fun _ => { attention := .none, state := .idle } }

/-- Wrong statuses: `S`, but a row classified as if no bell or notification had asked
(`Status.lumped`). The headline that a status is the classification the legend's predicates state
is shown to reject them. -/
@[expose]
def Statuses.lumped (S : Statuses) : Statuses := { S with classify := Status.lumped S.classify }

/-- Wrong statuses: `S`, but a row classified by the single glyph before a row had two columns
(`Status.single`). The headlines that a status is the classification the legend's predicates
state, and that each attention and state is the status of some observation, are shown to reject
them. -/
@[expose]
def Statuses.single (S : Statuses) : Statuses := { S with classify := Status.single S.classify }

/-- Wrong statuses: `S`, but `?` the icon of every state. The headline that each state has one
icon is shown to reject them. -/
@[expose]
def Statuses.unknownIcon (S : Statuses) : Statuses := { S with icon := fun _ => '?' }

/-- Wrong statuses: `S`, but each ending shown with the other's icon, a ballot X for a program that
exited 0 and a check mark for one that failed, under a legend that tells them so, each ending's
line its new icon with its own words: statuses consistent with themselves. The headline that a
state a convention gives a glyph has that icon is shown to reject them. -/
@[expose]
def Statuses.swappedIcons (S : Statuses) : Statuses :=
  { S with
    icon := fun x =>
      if x = .exitedOk then S.icon .exitedBad
      else if x = .exitedBad then S.icon .exitedOk else S.icon x
    legend :=
      S.legend.map fun l =>
        if l = Status.legendLine (S.icon .exitedOk) Status.State.exitedOk.meaning then
          Status.legendLine (S.icon .exitedBad) Status.State.exitedOk.meaning
        else
          if l = Status.legendLine (S.icon .exitedBad) Status.State.exitedBad.meaning then
            Status.legendLine (S.icon .exitedOk) Status.State.exitedBad.meaning
          else l }

/-- Wrong statuses: `S`, but a legend that tells each ending's icon with the other's words, the
check mark as a failure and the ballot X as a success. The headline that the legend tells each
glyph with what it means is shown to reject them. -/
@[expose]
def Statuses.swappedWords (S : Statuses) : Statuses :=
  { S with
    legend :=
      S.legend.map fun l =>
        if l = Status.legendLine (S.icon .exitedOk) Status.State.exitedOk.meaning then
          Status.legendLine (S.icon .exitedOk) Status.State.exitedBad.meaning
        else
          if l = Status.legendLine (S.icon .exitedBad) Status.State.exitedBad.meaning then
            Status.legendLine (S.icon .exitedBad) Status.State.exitedOk.meaning
          else l }

/-- Wrong statuses: `S`, but a summary that is the count of the attentions. The headline that the
summary counts the asks and the unread with their marks is shown to reject them. -/
@[expose]
def Statuses.counting (S : Statuses) : Statuses :=
  { S with summary := fun all => toString all.length }

/-- Wrong listings: `L`, but every row shown unknown with no attention. The headline that a saved
session reads as its ending is shown to reject them. -/
@[expose]
def Listings.unknownRows (L : Listings) : Listings :=
  { L with rowStatus := fun _ => { attention := .none, state := .unknown } }

/-- Wrong listings: `L`, but every row shown idle with no attention. The headline that a daemon
that does not answer reads `?` is shown to reject them. -/
@[expose]
def Listings.idleRows (L : Listings) : Listings :=
  { L with rowStatus := fun _ => { attention := .none, state := .idle } }

/-- Wrong listings: `L`, but a row's fields the session's answer as it came. The headline that a
row's fields name its socket is shown to reject them. -/
@[expose]
def Listings.asReplied (L : Listings) : Listings := { L with rowFields := fun _ info => info }

/-- Wrong listings: `L`, but a row's text every value of its fields. The headline that a row's
text reads only the keys a listing shows is shown to reject them. -/
@[expose]
def Listings.everyField (L : Listings) : Listings :=
  { L with rowText := fun _ _ info => info.flatMap fun kv => kv.2.toList }

/-- Wrong listings: `L`, but a caption that is always the description. The headline that the
caption is the title, else the status text, else the description is shown to reject them. -/
@[expose]
def Listings.described (L : Listings) : Listings :=
  { L with caption := fun info => (info.lookup "description").getD "" }

/-- Wrong listings: `L`, but a row's text its columns before its name, by `S`'s glyphs, its name,
each of its characters as `textChar` shows it, and an ellipsis, whatever its width. The headline
that a row's text is no wider than its width is shown to reject them. -/
@[expose]
def Listings.overflowing (S : Statuses) (textChar : Char → Char) (L : Listings) : Listings :=
  { L with
    rowText := fun _ _ info =>
      S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
        ' ' ::
        S.icon (S.ofName ((info.lookup "status").getD "")) ::
        ' ' :: (((info.lookup "name").getD "").toList.map textChar ++ ['…', '…', '…']) }

/-- Wrong listings: `L`, but a row's values joined in one column. The headline that a row's
columns lay out its text is shown to reject them. -/
@[expose]
def Listings.joined (L : Listings) : Listings :=
  { L with columns := fun _ info => [(String.intercalate " " (info.map (·.2))).toList] }

/-- Wrong listings: `L`, but a row's values in one cell. The headline that a cell reads only its
sources is shown to reject them. -/
@[expose]
def Listings.oneCell (L : Listings) : Listings :=
  { L with cells := fun info => [String.join (info.map (·.2))] }

/-- Wrong listings: `L`, but porcelain as tab-separated values (`Listing.tsv`). The headline that
porcelain is the records, one JSON line each, is shown to reject them. -/
@[expose]
def Listings.tsv (L : Listings) : Listings := { L with porcelain := Listing.tsv }

/-- Wrong listings: `L`, but a row's text an escape. The headline that a row's text is printable
is shown to reject them. -/
@[expose]
def Listings.escapedRow (L : Listings) : Listings := { L with rowText := fun _ _ _ => ['\x1b'] }

/-- Wrong listings: `L`, but a terminal listing that resets the terminal. The headline that a
listing is clean is shown to reject them. -/
@[expose]
def Listings.resetting (L : Listings) : Listings :=
  { L with terminalListing := fun _ _ _ => [0x1B, 0x63] }

/-- Wrong listings: `L`, but a notification that writes its notice as it came, with no OSC 9
around it and nothing taken out of it, so that a notice can reset the terminal. The headline that
a notification is clean is shown to reject them. -/
@[expose]
def Listings.rawNotice (L : Listings) : Listings :=
  { L with notification := fun _ notice => notice.toList.flatMap String.utf8EncodeChar }

/-- Wrong listings: `L`, but a title that begins with the attention summary. The headline that a
title keeps its end for the summary is shown to reject them. -/
@[expose]
def Listings.summaryFirst (L : Listings) : Listings :=
  { L with compose := fun session application summary _ => summary ++ session ++ application }

/-- Wrong listings: `L`, but alerts for every session that asks in each sample
(`Alert.everySample`). The headline that an alert fires once per change into asking is shown to
reject them. -/
@[expose]
def Listings.everySample (L : Listings) : Listings := { L with announce := Alert.everySample }

/-- Wrong listings: `L`, but alerts that name one's own session too (`Alert.withSelf`). The
headline that an alert never names one's own session is shown to reject them. -/
@[expose]
def Listings.withSelf (L : Listings) : Listings := { L with announce := Alert.withSelf }

/-- Wrong listings: `L`, but rows as they arrived (`View.arrival`). The headline that a sort puts
the rows that need attention first is shown to reject them. -/
@[expose]
def Listings.arrival (L : Listings) : Listings := { L with sort := View.arrival }

/-- Wrong listings: `L`, but rows by activity, a working session's before a quiet one's
(`View.byActivity`). The headline that a sort keeps each row's place when no row's attention
changed and every live row stays live is shown to reject them. -/
@[expose]
def Listings.byActivity (L : Listings) : Listings := { L with sort := View.byActivity }

/-- Wrong listings: `L`, but rows that ended above the live ones of their attention
(`View.doneAboveLive`). The headline that no row that ended sits above a live one of its attention
is shown to reject them. -/
@[expose]
def Listings.doneAboveLive (L : Listings) : Listings := { L with sort := View.doneAboveLive }

/-- Wrong listings: `L`, but ended rows above those a resume runs again (`View.endedAboveSaved`).
The headline that a sort orders the rows by attention, then by lifecycle, is shown to reject
them. -/
@[expose]
def Listings.endedAboveSaved (L : Listings) : Listings := { L with sort := View.endedAboveSaved }

/-- Wrong listings: `L`, but no name before another. The headline that names compare as a strict
total order is shown to reject them. -/
@[expose]
def Listings.unordered (L : Listings) : Listings := { L with before := fun _ _ => false }

/-- Wrong listings: `L`, but names compared character by character. The headline that names
compare reading numbers by value is shown to reject them. -/
@[expose]
def Listings.lexicographic (L : Listings) : Listings :=
  { L with before := fun a b => decide (a < b) }

/-- Wrong listings: `L`, but one target left out of any targets, under a count that names none.
The headline that the count of the targets left out is the sum of the counts it names is shown to
reject them. -/
@[expose]
def Listings.shortHidden (L : Listings) : Listings := { L with hidden := fun _ => (1, [("a", 0)]) }

end Linger.Display
