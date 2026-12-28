module

public import Terminal.CoreSpec
public import ExactJSON.Value
public import Linger.Target.CoreSpec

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

/-- What a row is classified from. Booleans the runtime computes, so the
classifier depends on nothing else — no clock, no filesystem. Each is a signal's: none is a guess
from timing. The last two are attention's sources and the first five the state's. -/
structure Obs where
  /-- We got a trustworthy answer about this row. -/
  known : Bool := true
  /-- The session's socket is live. -/
  daemonUp : Bool := true
  /-- The status a shell reports for how the program ended, once it has: from the daemon while
  it ends, then from the name's end record, which a socket-less row reads of a session no attach
  resumes. -/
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
line in `linger --help` describes. -/
@[expose]
def Attention.Is : Attention → Obs → Prop
  | .asked, o => o.asks = true
  | .unread, o => o.asks = false ∧ o.unseen = true
  | .none, o => o.asks = false ∧ o.unseen = false

/-- The state legend, as predicates on an observation: the observation each state's line in
`linger --help` describes. -/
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

/-- What an attention means, in the words its line in `linger --help` gives it after its mark: the
observation `Attention.Is` states. -/
@[expose]
def Attention.meaning : Attention → String
  | .asked => "a bell or a notification since you looked"
  | .unread => "new lines since you looked, or an ending nobody saw"
  | .none => "nothing since you looked"

/-- What a state means, in the words its line in `linger --help` gives it after its glyph: the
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

/-- The states in the order `linger --help` lists them: a running program's, an ended one's, then
a session with no program running. -/
@[expose]
def State.listed : List State :=
  [.errored, .working, .paused, .idle, .exitedOk, .exitedBad, .resumable, .unknown]

/-- A line of the legend: a glyph, two spaces and what it means. -/
@[expose]
def legendLine (glyph : Char) (meaning : String) : String := s!"{glyph}  {meaning}"

/-- The states a convention gives a glyph, each with it: a check mark (`✓`, U+2713) for a program
that exited 0, a ballot X (`✗`, U+2717) for one that ended any other way, a question mark for no
answer, and an exclamation mark for a program that says an error stopped it. -/
@[expose]
def State.conventional : List (State × Char) :=
  [(.exitedOk, '✓'), (.exitedBad, '✗'), (.unknown, '?'), (.errored, '!')]

/-- A state's style, as the parameters of the SGR sequence that selects it. Foreground styles
use the terminal's standard palette: what linger could not read is yellow, a failure red, success
green and activity cyan. Quiet states dim the default foreground; no background or selection
attribute belongs to a status. -/
@[expose]
def style : State → List Nat
  | .working => [36]
  | .unknown => [33]
  | .exitedOk => [32]
  | .exitedBad | .errored => [31]
  | .idle | .paused | .resumable => [2, 39]

/-- An attention's style: what asks for someone is yellow, and a blank mark has none. -/
@[expose]
def markStyle : Attention → Option (List Nat)
  | .asked | .unread => some [33]
  | .none => none

end Linger.Display.Status

namespace Linger.Display

/-- **A character as linger draws text that is not a local session's name**, a program's title, a
notification's text, a cell of a listing or a row a host's older linger gave: itself, or the
replacement character U+FFFD for a bidirectional control (`Target.Name.bidiControl`). -/
@[expose]
def drawnChar (c : Char) : Char := if Target.Name.bidiControl c then '\uFFFD' else c

/-- **The columns a text takes as linger draws it**: as the terminal's reference types it after a
blank (`Terminal.Vt.Ref.columns`), each bidirectional control drawn as U+FFFD (`drawnChar`), so
that a glyph's marks take no column, a VS16 makes a glyph of one column two and two regional
indicators make one flag. -/
@[expose]
def drawnColumns (cs : List Char) : Nat := Terminal.Vt.Ref.columns (cs.map drawnChar)

end Linger.Display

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
  /-- A socket accepted the connection, and did not tell that its session ended; `info` is whatever
  it replied (possibly nothing, if it was too busy). -/
  | live (info : List (String × String))
  /-- No socket, or a daemon that tells its session ended, and a checkpoint is kept, and its program
  did not end by itself: a signal to its daemon saved it, it was interrupted, as by a reboot, with
  no end record saying how its program ended, or a signal that linger did not send ended its
  program, or linger did not see how it ended (`Session.Outcome.interrupts`): an attach resumes
  it. -/
  | stale
  /-- No socket, or a daemon that tells its session ended, a checkpoint, and an end record saying
  its program exited with this status by itself: the session's result, nobody saw it end, until a
  typist's attach shows it or `kill` discards it. -/
  | ended (status : Nat)
  /-- No socket and no checkpoint, and an end record saying its program ended with this status, as
  a shell reports it: no session is left to look at, so nothing of it is unread. The listing of
  every session does not show it; a listing of its name shows how it ended. -/
  | recorded (status : Nat)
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
linger only reads, as a saved tmux pane's, gives; `reach`, which says how the listing's linger
reaches the session's daemon; `savefailed` and `savelate`, which say that its daemon's last save
failed and that the save that runs is late; the description, which only the user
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
    "source", "reach", "savefailed", "savelate", "description", "title", "status_text", "notice",
    "lastcmd", "lastexit", "login", "fg", "fgpid", "fgdir", "idle", "clients"]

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
that is not running stands, or that the listing's linger does not reach its daemon, or that its
saves fall behind, the program's title or status text or a description an older linger saved, a
notification's text while it asks and how the last command ended; the foreground program, which
the caption may already name; its directory, which the caption may already hold; the age, which a
printing session lacks; and the watchers. -/
@[expose]
def cellSources : List (List String) :=
  [["attention", "status", "state", "saved", "signal", "outcome", "exit", "pid", "cmd", "source",
      "reach", "savefailed", "savelate", "description", "title", "status_text", "notice", "lastcmd",
      "lastexit"],
    ["fg", "login", "fgpid", "pid", "cmd", "description", "title", "status_text"],
    ["fgdir", "description", "title", "status_text"], ["status", "idle"], ["clients"]]

/-- The name of the program a command line runs: its first word, after the word's last `/`. -/
@[expose]
def command (line : String) : String := (((line.splitOn " ").headD "").splitOn "/").getLast?.getD ""

/-- **The foreground program's command line**, from the operating system's report: nothing while
that is the session's login shell itself, as at its prompt. A row whose daemon reports no
foreground but which has no `pid`, as a peer's, has its command. -/
@[expose]
def foreground (info : List (String × String)) : String :=
  if (info.lookup "fg").isSome then
    if
        (info.lookup "login").getD "" == "true" &&
          (info.lookup "fgpid").getD "" == (info.lookup "pid").getD "" then
      ""
    else (info.lookup "fg").getD ""
  else if ((info.lookup "pid").getD "").isEmpty then (info.lookup "cmd").getD "" else ""

/-- A count of seconds, in its largest whole unit: `42s`, `5m`, `3h` or `2d`. -/
@[expose]
def ago (seconds : Nat) : String :=
  if seconds < 60 then s!"{seconds}s"
  else
    if seconds < 3600 then s!"{seconds / 60}m"
    else if seconds < 86400 then s!"{seconds / 3600}h" else s!"{seconds / 86400}d"

/-- A field of a record, `""` when the record lacks it. -/
@[expose]
def look (info : List (String × String)) (key : String) : String := (info.lookup key).getD ""

/-- The row's words: the title the program gave its window, else the status text it last gave
through `sd_notify`, else a description an older linger saved, which shows where the program's
words would while it gives none. The program's own words come first, its window's name before
its status, and what linger kept last. -/
@[expose]
def caption (info : List (String × String)) : String :=
  if (look info "title").isEmpty then
    if (look info "status_text").isEmpty then look info "description" else look info "status_text"
  else look info "title"

/-- The text of the program's last notification since the session was last looked at, while the
session asks, as `ofAttentionName` reads its attention; nothing for any other attention. -/
@[expose]
def notice (ofAttentionName : String → Status.Attention) (info : List (String × String)) :
    String := if ofAttentionName (look info "attention") == .asked then look info "notice" else ""

/-- How the last command that finished since the session was last looked at ended, as its
shell's marks reported it: its command line and `exit` with its status, as `make test: exit 2`,
or `ended` when its shell gave no status; the status alone when no command line reads; nothing
when no command finished unseen. -/
@[expose]
def lastText (info : List (String × String)) : String :=
  match info.lookup "lastcmd", info.lookup "lastexit" with
  | some line, some code => s!"{line}: exit {code}"
  | some line, none => s!"{line}: ended"
  | none, some code => s!"exit {code}"
  | none, none => ""

/-- The program in the terminal's foreground, as its command line (`foreground`): nothing while
that is the session's login shell itself, as at its prompt, or when the caption already names it.
A row whose daemon reports no foreground but which has no `pid`, as a peer's, shows its command. -/
@[expose]
def program (info : List (String × String)) : String :=
  if decide ((command (foreground info)).toList <:+: (caption info).toList) then ""
  else foreground info

/-- How a saved row's program ended, in the words a client prints when a session ends, from the
`exit`, `signal` and `outcome` fields `Session.outcomeFields` writes: `none` for a row that
carries none of them. -/
@[expose]
def endingText (info : List (String × String)) : Option String :=
  match info.lookup "signal", info.lookup "outcome", info.lookup "exit" with
  | some signal, _, _ => some s!"killed by signal {signal}"
  | none, some "unknown", _ => some "outcome unknown"
  | none, _, some code => some s!"status {code}"
  | none, _, none => none

/-- What a row says of a session that is not running: that it ended, and how, or that it is
resumable, and which signal stopped its daemon when one saved it (the `saved` field
`Session.endingFields` writes), or, for a row of a source linger only reads, which source saved it,
as `(saved by tmux)`, or else how its program ended, in the words a row that ended says it
(`endingText`), as of one a signal ended that linger did not send; `(busy)` for a local daemon that
did not answer, which carries no `pid` and no `cmd`; that it ended, and how, for a row no daemon
answered either that carries no state and whose status is an ending's, as the row of a name that
keeps only how its program ended; and nothing for a running session. Its state is the one `ofName`
reads of its status. -/
@[expose]
def stateText (ofName : String → Status.State) (info : List (String × String)) : String :=
  let st := ofName (look info "status")
  if look info "state" == "resumable" then
    if st == .exitedOk || st == .exitedBad then
      "ended" ++ ((endingText info).map (s!" ({·})")).getD ""
    else
      match info.lookup "saved", info.lookup "source", endingText info with
      | some signal, _, _ => s!"(resumable, saved by signal {signal})"
      | none, some source, _ => s!"(saved by {source})"
      | none, none, some ending => s!"(resumable, {ending})"
      | none, none, none => "(resumable)"
  else
    if st == .unknown && (look info "pid").isEmpty && (look info "cmd").isEmpty then "(busy)"
    else
      if
          (st == .exitedOk || st == .exitedBad) && (look info "state").isEmpty &&
            (look info "pid").isEmpty &&
            (look info "cmd").isEmpty then
        "ended" ++ ((endingText info).map (s!" ({·})")).getD ""
      else ""

/-- What a row says of a live session whose daemon the listing's linger does not reach, as the
`reach` field says: that an older linger started it, which cannot hand it over to this one, or that
a newer one did; nothing for one it reaches, at its own wire level or by a handover. -/
@[expose]
def reachText (info : List (String × String)) : String :=
  match info.lookup "reach" with
  | some "older" => "(older linger)"
  | some "newer" => "(newer linger)"
  | _ => ""

/-- What a row or a title says of a session whose saves fall behind, of whether its last save
failed and whether the one that runs is late: that its last save failed, `(save failed)`, else that
the save that runs is late, `(save late)`; nothing while its saves keep up. -/
@[expose]
def savesText (failed late : Bool) : String :=
  if failed then "(save failed)" else if late then "(save late)" else ""

/-- What a row says of a session whose saves fall behind, as its daemon tells them (`savesText`):
that its last save failed, `(save failed)`, else that the save that runs is late, `(save late)`;
nothing while its saves keep up, nor for a row whose record tells none. -/
@[expose]
def saveText (info : List (String × String)) : String :=
  savesText (look info "savefailed" == "true") (look info "savelate" == "true")

/-- The fields of `info` that `keys` names, in their order: a cell built from them cannot read any
other field. -/
@[expose]
def only (keys : List String) (info : List (String × String)) : List (String × String) :=
  keys.filterMap fun key => (info.lookup key).map ((key, ·))

/-- The caption cell: how a session that is not running stands, that the listing's linger does not
reach a live one's daemon (`reachText`), that its saves fall behind (`saveText`), the caption,
`caption`, the text of a notification while the session asks and how the last command that
finished unseen ended, two spaces apart, its state and its attention as `ofName` and
`ofAttentionName` read them. -/
@[expose]
def captionCell (ofName : String → Status.State) (ofAttentionName : String → Status.Attention)
    (caption : String) (info : List (String × String)) : String :=
  String.intercalate "  "
    ([stateText ofName info, reachText info, saveText info, caption, notice ofAttentionName info,
          lastText info].filter
      (!·.isEmpty))

/-- The directory cell: the foreground program's directory, unless the caption, `caption`, holds
it. -/
@[expose]
def dirCell (caption : String) (info : List (String × String)) : String :=
  if decide ((look info "fgdir").toList <:+: caption.toList) then "" else look info "fgdir"

/-- The age cell: how long ago the session last printed, unless it prints now, as `ofName` reads
its status. -/
@[expose]
def ageCell (ofName : String → Status.State) (info : List (String × String)) : String :=
  if ofName (look info "status") == .working then ""
  else ((look info "idle").toNat?.map ago).getD ""

/-- The watchers cell: `+N` watchers, or nothing for none. -/
@[expose]
def watchCell (info : List (String × String)) : String :=
  if (look info "clients").isEmpty || look info "clients" == "0" then ""
  else s!"+{look info "clients"}"

/-! ## What `ls` prints and shows -/

/-- The widest each column after the name grows within a terminal's width, in display columns:
the caption's, the program's, its directory's, the age's and the watchers'. -/
@[expose]
def caps : List Nat := [48, 24, 32, 4, 5]

/-- **The layout of a view of `rows`**, a row's cells after its name as `cells` gives them: the name
column as wide as the widest name as linger draws it (`drawnColumns`), and each later column as
wide as its widest cell, at most its cap (`caps`) when `capped`, so that each field starts at one
column in every row. -/
@[expose]
def Layout.of (cells : List (String × String) → List String) (rows : List (List (String × String)))
    (capped : Bool) : Layout
    where
  nameCol :=
    rows.foldl (fun widest row => max widest (drawnColumns ((row.lookup "name").getD "").toList)) 0
  widths :=
    caps.zipIdx.map fun (cap, i) =>
      let widest :=
        rows.foldl (fun widest row => max widest (drawnColumns ((cells row).getD i "").toList)) 0
      if capped then min cap widest else widest

/-- **What a terminal listing prints**, of each row's text: the text of each row, in order, as
UTF-8, on a line of its own that a line feed ends, or `no sessions` on its line when there is no
row. -/
@[expose]
def printed (rowText : List (String × String) → List Char) (rows : List (List (String × String))) :
    List UInt8 :=
  if rows.isEmpty then "no sessions\n".toList.flatMap String.utf8EncodeChar
  else rows.flatMap fun row => (rowText row ++ ['\n']).flatMap String.utf8EncodeChar

/-- **Characters in their styles**: each character in the style given at its place, if any,
between the sequence that selects the style, `CSI <params> m`, and the one that resets every
attribute, `CSI 0 m` (select graphic rendition, ECMA-48 8.3.117, written as the terminal's
specification writes a control sequence, `Terminal.Vt.Ref.csi`), and every other character, one
with no style or past the styles given, as itself; each character in UTF-8. -/
@[expose]
def paint : List (Option (List Nat)) → List Char → List UInt8
  | _, [] => []
  | some params :: styles, c :: cs =>
    Terminal.Vt.Ref.csi params 0x6D ++ String.utf8EncodeChar c ++ Terminal.Vt.Ref.csi [0] 0x6D ++
      paint styles cs
  | none :: styles, c :: cs => String.utf8EncodeChar c ++ paint styles cs
  | [], c :: cs => String.utf8EncodeChar c ++ paint [] cs

/-- **The styles of a row's badges**, of how a listing reads an attention's and a state's word: the
row's attention mark in its attention's style (`Status.markStyle`), the blank after it in none,
and its state icon in its state's style (`Status.style`). -/
@[expose]
def badges (ofAttention : String → Status.Attention) (ofState : String → Status.State)
    (row : List (String × String)) : List (Option (List Nat)) :=
  [Status.markStyle (ofAttention ((row.lookup "attention").getD "")), none,
    some (Status.style (ofState ((row.lookup "status").getD "")))]

/-- **What a terminal listing prints in styles**, of each row's styles and text: what `printed`
prints, the text of each row on a line of its own or `no sessions` when there is no row, with each
row's first characters in the styles `styles` gives the row (`paint`), so that with no style it is
what `printed` prints. -/
@[expose]
def styled (styles : List (String × String) → List (Option (List Nat)))
    (rowText : List (String × String) → List Char) (rows : List (List (String × String))) :
    List UInt8 :=
  if rows.isEmpty then "no sessions\n".toList.flatMap String.utf8EncodeChar
  else rows.flatMap fun row => paint (styles row) (rowText row ++ ['\n'])

/-- **A style's parameters without their colours**, read in order as a terminal reads the
parameters of a select graphic rendition (`Terminal.Vt`'s reader): each colour they select left
out, a foreground or a background of the eight colours, 30 to 37 and 40 to 47, or of the bright
eight, 90 to 97 and 100 to 107, a default one, 39 and 49, a palette one, 38 or 48 followed by 5
and its index, and a direct one, 38 or 48 followed by 2 and its red, green and blue; a 38 or 48
followed by 2 and fewer than three values leaves out the two alone, since the terminal reads what
follows as parameters of their own, and one followed by anything else leaves out the rest, which
the terminal reads as nothing; and every other parameter kept. -/
@[expose]
def uncolored : List Nat → List Nat
  | [] => []
  | n :: rest =>
    if n = 38 ∨ n = 48 then
      match rest with
      | 5 :: _ :: more => uncolored more
      | 2 :: _ :: _ :: _ :: more => uncolored more
      | 2 :: more => uncolored more
      | _ => []
    else
      if (30 ≤ n ∧ n ≤ 49) ∨ (90 ≤ n ∧ n ≤ 97) ∨ (100 ≤ n ∧ n ≤ 107) then uncolored rest
      else n :: uncolored rest

/-- **How a listing paints its styles**, those of its rows' badges, which `ls` prints and the
chooser shows: none at all, on an output that is no terminal or on a terminal that takes no
escape sequences (`plain`); each without its colours, where NO_COLOR asks for none, as
no-color.org says (`attributes`); or each whole (`colors`). One value rather than two `Bool`s,
since a colour written without escape sequences means nothing. The chooser's own styles, its faint
lines and the reverse video of the row under the cursor, are outside it: the chooser's frame takes
a paint for its badges alone, and the chooser never draws a `plain` one, since it refuses a
terminal that takes no escape sequences. -/
inductive Paint where
  /-- No style. -/
  | plain
  /-- Each style without its colours (`uncolored`). -/
  | attributes
  /-- Each style whole. -/
  | colors
  deriving DecidableEq, Repr

/-- The paint of an output, of whether linger writes escape sequences to it and whether it colors
what it writes there (`Os.Env.escapesOf`, `Os.Env.colorOf`): `plain` without escape sequences,
`colors` with color, and `attributes` otherwise. -/
@[expose]
def Paint.of (escapes withColor : Bool) : Paint :=
  if !escapes then .plain else if withColor then .colors else .attributes

/-- **A style as a paint keeps it**: none in `plain`; in `attributes` its parameters without their
colours (`uncolored`), or none when that leaves no parameter, since `CSI m` alone resets every
attribute; and the whole style in `colors`. -/
@[expose]
def Paint.keep : Paint → Option (List Nat) → Option (List Nat)
  | .plain, _ => none
  | .attributes, style =>
    style.bind fun params => if uncolored params = [] then none else some (uncolored params)
  | .colors, style => style

/-- **The longest start of `cs` that fits `room` columns as linger draws it** (`drawnColumns`) and
parts no glyph from a character that joins it (`Terminal.Vt.Ref.cuts`): what a terminal shows of a
line it cuts at its edge, each glyph whole or left out. -/
@[expose]
def fit (room : Nat) (cs : List Char) : List Char :=
  cs.take
    (((List.range (cs.length + 1)).filter fun n =>
          decide (drawnColumns (cs.take n) ≤ room) &&
            Terminal.Vt.Ref.cuts (cs.map drawnChar) n).foldl
      max 0)

/-- **`cs` cut to `room` columns as linger draws it** (`drawnColumns`): whole when it fits, else
what fits before an ellipsis (`fit`), its trailing blanks dropped, or nothing when there is no
room. -/
@[expose]
def clip (room : Nat) (cs : List Char) : List Char :=
  if drawnColumns cs ≤ room then cs
  else if room = 0 then [] else ((fit (room - 1) cs).reverse.dropWhile (· == ' ')).reverse ++ ['…']

/-- `cs` padded with blanks to `width` columns as linger draws it (`drawnColumns`). -/
@[expose]
def padTo (width : Nat) (cs : List Char) : List Char :=
  cs ++ List.replicate (width - drawnColumns cs) ' '

/-- The progress a field of an answer names, as a daemon writes it: `normal`, `error`,
`indeterminate` and `paused` each the state of its name, and any other text none. -/
@[expose]
def progressNamed : String → Option Terminal.Mediation.Progress
  | "normal" => some .normal
  | "error" => some .error
  | "indeterminate" => some .indeterminate
  | "paused" => some .paused
  | _ => none

/-- **What a live session's answer says of it**, the observation its row is classified from: that
its daemon answered, when the answer carries a `pid` or a `cmd` that is not empty, as every answer
does; that its daemon is up, as the socket that answered is, unless its `saved` field says that a
signal to it saved the session, whose program it stopped, as it holds the name only for its last
writes before an attach resumes the session; the status its `exit` field gives in decimal, once its
program ended; the progress its `progress` field names; that a command runs, when its `running`
field is `true`; that new lines entered its history since the last look, when its `unseen` field is
`true` and the answer carries `running`, since a daemon older than that field meant by `unseen` any
output since the look; and an ask, when its `asks` field is `true`. A field that is missing or reads
otherwise says no. -/
@[expose]
def observe (info : List (String × String)) : Status.Obs where
  known := info.any fun field => (field.1 == "pid" || field.1 == "cmd") && field.2 != ""
  daemonUp := (info.lookup "saved").isNone
  exit := (info.lookup "exit").bind String.toNat?
  progress := progressNamed ((info.lookup "progress").getD "")
  running := info.lookup "running" == some "true"
  unseen := (info.lookup "running").isSome && info.lookup "unseen" == some "true"
  asks := info.lookup "asks" == some "true"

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
is ready, the daemon renames sessions, a command runs, the last save failed, the save that runs is
late and history lines are unread. -/
@[expose]
def flagKeys : List String :=
  ["alt", "asks", "echo", "login", "ready", "renames", "running", "savefailed", "savelate",
    "unseen"]

/-- The keys whose fields are counts: how far a watcher is behind, the daemon's build, its
watchers, the terminal's size and cursor, when the session started, the program's exit status,
the foreground program's process, the handoff version, the seconds since the program last wrote,
the last command's exit status, the real-time clock at its last output and at the ask of its last
save that landed, the output counter, the program's process, the signals that ended or saved it
and the daemon's wire protocol level. -/
@[expose]
def countKeys : List String :=
  ["behind", "build", "clients", "cols", "created", "cursorx", "cursory", "exit", "fgpid",
    "handoff", "idle", "lastexit", "lastout", "lastsave", "outseq", "pid", "rows", "saved",
    "signal", "wire"]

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
reads and a line a host's `serve` writes, as any JSON text ExactJSON reads (`readSpec`); a text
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

end Linger.Display.Listing

namespace Linger.Display

/-- A character a terminal prints: neither a C0 control, DEL nor a C1 control. -/
@[expose]
def Printable (c : Char) : Prop :=
  0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)

/-- Whether a terminal prints a character (`Printable`) is decided by its code point. -/
instance Printable.decidable (c : Char) : Decidable (Printable c) :=
  inferInstanceAs (Decidable (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)))

/-- **A character a terminal draws as it is written**: one it prints (`Printable`) that is no
bidirectional control (`Target.Name.bidiControl`), which a terminal that applies the bidirectional
algorithm would take as an order to reorder the text after it. -/
@[expose]
def Drawable (c : Char) : Prop := Printable c ∧ Target.Name.bidiControl c = false

/-- Whether a terminal draws a character as it is written (`Drawable`) is decided by its code
point. -/
instance Drawable.decidable (c : Char) : Decidable (Drawable c) :=
  inferInstanceAs (Decidable (Printable c ∧ Target.Name.bidiControl c = false))

/-- A character as a listing draws it, of how the listing makes a character printable: printable,
then drawn (`drawnChar`). -/
@[expose]
def drawnText (textChar : Char → Char) (c : Char) : Char := drawnChar (textChar c)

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
  /-- `ESC [ 7 SP q` (DECSCUSR 7): the terminal's own cursor shape, as xterm 414 reads it, its
  cursor as its resources set it, which Ghostty 1.4.0, VTE 0.84.3 and tmux 3.8a ignore and kitty
  0.51.1 reads as 0. -/
  | shapeOwn
  /-- `ESC ] 9 ;`, a desktop notification's text, `ESC \`. -/
  | notify (cs : List Char)
  /-- `ESC ] 8 ; ; ESC \`: the end of a hyperlink, OSC 8 with no parameters and no URI. -/
  | unlink
  /-- `ESC ]`, a number's digits, `ESC \`: OSC `code` with no parameters, xterm's reset of the
  colours `code` names to the terminal's own. -/
  | colourReset (code : Nat)
  /-- A control sequence with a parameter marker other than `?`: `ESC [`, the marker, `<`, `=` or
  `>`, numeric parameters separated by `;`, and a final byte. -/
  | marked (marker : UInt8) (params : List Nat) (final : UInt8)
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
  | .shapeOwn => [0x1B, 0x5B, 0x37, 0x20, 0x71]
  | .notify cs => [0x1B, 0x5D, 0x39, 0x3B] ++ cs.flatMap String.utf8EncodeChar ++ [0x1B, 0x5C]
  | .unlink => [0x1B, 0x5D, 0x38, 0x3B, 0x3B, 0x1B, 0x5C]
  | .colourReset code => [0x1B, 0x5D] ++ digits code ++ [0x1B, 0x5C]
  | .marked marker params final =>
    [0x1B, 0x5B, marker] ++ ((params.map digits).intersperse [0x3B]).flatten ++ [final]

/-- The pieces linger may write. Text, titles and notifications are printable. A control sequence selects
graphic rendition (`m`), moves the cursor (`H`) or to a column (`G`), sets the scroll region
(`r`), erases the screen but not its scrollback (`J` with parameters at most 2), clears every tab
stop (`3 g`), resets a mode (`l`), sets DEC private mode 7 (autowrap), 25 (cursor shown), 1049
(alternate screen), 2004 (bracketed paste) or 2026 (synchronized update) (`h`), or sets a tab stop
every eight columns (DECST8C, `? 5 W`).
An escape ends a string (`\`), selects the keypad's numeric mode (`>`) or sets a tab stop at the
cursor (`H`), a hyperlink ends, the cursor's shape goes back to the terminal's own, and the
palette (OSC 104), the default foreground (110), the default background (111) and the cursor's
colour (112) go back to the terminal's own. A marked control sequence returns xterm's
modifyOtherKeys to the resource the person set (`CSI > 4 m`) or pops entries of kitty's keyboard
flags (`CSI < n u`), so that keys arrive as the person set the terminal to send them. No piece asks
the terminal for a reply, resets it or erases its scrollback, and bracketed paste is the one mode a
piece sets that changes what the terminal sends. -/
@[expose]
def Piece.Ok : Piece → Prop
  | .text c => Printable c
  | .csi priv params final =>
    (priv = false ∧
        (final = 0x6D ∨
          final = 0x48 ∨
          final = 0x72 ∨
          (final = 0x4A ∧ ∀ n ∈ params, n ≤ 2) ∨ final = 0x47 ∨ (final = 0x67 ∧ params = [3]))) ∨
      final = 0x6C ∨
      (final = 0x68 ∧ priv = true ∧ ∀ n ∈ params, n ∈ [7, 25, 1049, 2004, 2026]) ∨
      (final = 0x57 ∧ priv = true ∧ params = [5])
  | .title cs | .notify cs => ∀ c ∈ cs, Printable c
  | .esc final => final = 0x5C ∨ final = 0x3E ∨ final = 0x48
  | .colourReset code => code ∈ [104, 110, 111, 112]
  | .marked marker params final =>
    marker = 0x3E ∧ params = [4] ∧ final = 0x6D ∨ marker = 0x3C ∧ params.length = 1 ∧ final = 0x75
  | .lf | .cr | .tab | .ascii _ | .shiftIn | .shapeDefault | .shapeOwn | .unlink => True

/-- Bytes made only of pieces linger may write. -/
@[expose]
def Clean (bytes : List UInt8) : Prop :=
  ∃ pieces : List Piece, (∀ p ∈ pieces, p.Ok) ∧ pieces.flatMap Piece.bytes = bytes

/-- The characters a piece writes as text: a character's, a title's and a notification's. -/
@[expose]
def Piece.chars : Piece → List Char
  | .text c => [c]
  | .title cs | .notify cs => cs
  | _ => []

/-- **A piece a terminal draws as written**: one linger may write (`Piece.Ok`) whose text holds no
bidirectional control (`Target.Name.bidiControl`). -/
@[expose]
def Piece.Drawn (p : Piece) : Prop := p.Ok ∧ ∀ c ∈ p.chars, Target.Name.bidiControl c = false

/-- **Bytes a terminal draws as written**: made only of pieces linger may write whose text holds no
bidirectional control (`Piece.Drawn`), so that what a terminal shows of them is in the order
they were written. Such bytes are `Clean`. -/
@[expose]
def Drawn (bytes : List UInt8) : Prop :=
  ∃ pieces : List Piece, (∀ p ∈ pieces, p.Drawn) ∧ pieces.flatMap Piece.bytes = bytes

/-- **The text of a desktop notification that a session asks**, of its name and its notice: the
name, `: ` and the notice, or `bell` when it has none, as a window title shows text
(`Terminal.Title.shown`), each bidirectional control as U+FFFD (`drawnChar`). -/
@[expose]
def noticeText (name notice : String) : List Char :=
  (Terminal.Title.shown s!"{name}: {if notice.isEmpty then "bell" else notice}").map drawnChar

/-- Whether a byte may stand among a select graphic rendition's parameters: a decimal digit or
`;`. -/
@[expose]
def sgrParameter (b : UInt8) : Bool := (0x30 ≤ b && b ≤ 0x39) || b == 0x3B

/-- **Bytes without their styles**: the bytes with each select graphic rendition sequence left out,
`ESC [`, parameters of decimal digits and `;`, and `m`, and every other byte kept, in order. -/
@[expose]
def unstyled : List UInt8 → List UInt8
  | [] => []
  | [b] => [b]
  | b :: c :: rest =>
    if b = 0x1B ∧ c = 0x5B ∧ (rest.dropWhile sgrParameter).head? = some 0x6D then
      unstyled (rest.dropWhile sgrParameter).tail
    else b :: unstyled (c :: rest)
termination_by bytes => bytes.length
decreasing_by
  all_goals simp_wf
  · have := (List.dropWhile_suffix sgrParameter (l := rest)).length_le
    omega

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

end Linger.Display

namespace Linger.Display.Title

/-- **A terminal's title**, of its session's name, its application's title, the attention summary
and the title's capacity: the name as a title shows it (`Target.Name.shown`), then ` · ` and as
much of the application's title, each bidirectional control as U+FFFD (`drawnChar`), as leaves
room within the capacity for its separator and the summary and ends between glyphs
(`Terminal.Vt.Ref.glyphsWithin`), when any of it is left, then ` · ` and the summary, when there
is one. -/
@[expose]
def composed (session application summary : String) (capacity : Nat) : String :=
  let name := Target.Name.shown session
  let suffix := if summary.isEmpty then "" else " · " ++ summary
  let shown :=
    String.ofList
      (Terminal.Vt.Ref.glyphsWithin (fun _ => 1) (capacity - name.length - suffix.length - 3)
        (application.toList.map drawnChar))
  name ++ (if shown.isEmpty then "" else " · " ++ shown) ++ suffix

/-- **The attention a terminal's title shows**, of the attention summary and whether the session's
last save failed and whether the one that runs is late: what a row says of its saves
(`Listing.savesText`), then the summary, a space apart, each when there is one, so that a title
says of its session's saves what its row does, in the room a title keeps for the attention
(`Title.composed`). -/
@[expose]
def attention (summary : String) (failed late : Bool) : String :=
  " ".intercalate ([Listing.savesText failed late, summary].filter (!·.isEmpty))

end Linger.Display.Title

namespace Linger.Display.View

/-! ## Names as people read them

Within a place a view keeps the listing's order, and a listing orders names as people read
them: a run of digits counts by its value, so `w2` comes before `w10`, a value's leading zeros
break a tie between runs of equal value, and every other character compares as a string's
characters do. -/

/-- A name's runs: each maximal run of digits, and each other character alone. -/
@[expose]
def runs : List Char → List (List Char)
  | [] => []
  | c :: cs =>
    if c.isDigit then (c :: cs.takeWhile Char.isDigit) :: runs (cs.dropWhile Char.isDigit)
    else [c] :: runs cs
termination_by cs => cs.length
decreasing_by
  · have := (List.dropWhile_sublist (l := cs) Char.isDigit).length_le
    simp only [List.length_cons]
    omega
  · simp

/-- The value of a run of digits. -/
@[expose]
def value (digits : List Char) : Nat := digits.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

/-- What a run compares by: a digit run as `0x30`, the code of `0`, then its value, its length
and its characters, so it sits where its digits would among other characters; any other run as
its character's code. -/
@[expose]
def code (run : List Char) : List Nat :=
  if run.head?.any Char.isDigit then 0x30 :: value run :: run.length :: run.map Char.toNat
  else run.map Char.toNat

/-- What a name compares by: its runs' codes in order. -/
@[expose]
def key (name : String) : List Nat := (runs name.toList).flatMap code

/-- Whether name `a` comes before name `b` as people read them: `key a` is lexicographically less
than `key b`. -/
@[expose]
def before (a b : String) : Bool := decide (key a < key b)

end Linger.Display.View

/-! ## linger's statuses and listings

What linger shows of a session's status is one bundle, linger's statuses (`Statuses`), which
`status_declared`, `chooser_shows` and `listing_exact` state, and how it lists sessions, orders
their rows and their names, counts what a chooser leaves out, titles a terminal and alerts is
another, linger's listings (`Listings`), which those three, `writes_clean`, `views_stable` and
`chooser_explicit` state. The wrong bundles, each linger's with one field changed, the parts the
kills put in place of linger's, are in `Linger.Display.CoreSpec.Wrong`. -/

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

/-- **The status a listing shows of a row**, by where the row came from (`Listing.Row`), as these
statuses classify what linger observes and read a peer's words. Of a live session, they classify
what its daemon's answer says (`Listing.observe`); of one an attach resumes, no daemon and no
ending; of an ended one, no daemon, the status its end record holds and news nobody saw; of one
with no checkpoint either, the same with no news, as no session is left to look at; of an
unreadable one, no answer; and of one whose end record speaks for its daemon, what the record
says. A remote one shows its peer's attention, and its peer's state while the peer lists it live
or says that its program ended, and resumable otherwise. -/
@[expose]
def Statuses.ofRow (S : Statuses) : Listing.Row → Status.Status
  | .live info => S.classify (Listing.observe info)
  | .stale => S.classify { daemonUp := false }
  | .ended status => S.classify { daemonUp := false, exit := some status, unseen := true }
  | .recorded status => S.classify { daemonUp := false, exit := some status }
  | .broken => S.classify { known := false }
  | .published progress running unseen asks => S.classify { progress, running, unseen, asks }
  | .remote live attention status =>
    ⟨S.ofAttentionName attention,
      if live = true ∨ S.ofName status = .exitedOk ∨ S.ofName status = .exitedBad then
        S.ofName status
      else .resumable⟩

/-- linger's listings: a row's fields and its status, a terminal listing, a row's text, columns,
cells, caption and program, `ls --porcelain`'s text, the order of a listing's rows and of names,
the rows a chooser leaves out, a terminal's title and the attention it shows, the sessions an alert
names and a notification. It lives in `Type 1`, since its order of rows takes rows of any type. -/
structure Listings : Type 1 where
  /-- A row's fields, of its socket's name and its session's `info` answer. -/
  rowFields : String → List (String × String) → List (String × String)
  /-- The status a listing shows of a row. -/
  rowStatus : Listing.Row → Status.Status
  /-- A terminal listing's bytes, of its paint, the terminal's width, if known, and its rows. -/
  terminalListing : Listing.Paint → Option Nat → List (List (String × String)) → List UInt8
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
  /-- The attention a terminal's title shows, of the attention summary and whether the session's
  last save failed and whether the one that runs is late. -/
  attention : String → Bool → Bool → String
  /-- The sessions an alert names, of when the client attached, when the latest ask it knows of
  each session began, when each session's ask in the current listing began, if it asks and its
  daemon dated it, and one's own session; times are milliseconds of the host's monotonic clock. -/
  announce : Nat → List (String × Nat) → List (String × Option Nat) → String → List String
  /-- A notification's bytes, of a session's name and its notice. -/
  notification : String → String → List UInt8
  /-- The attention an attached client's sample counts of each row, by its name, of each row's
  status, what the sample before it counted, if any, and the rows: a live row whose daemon gave no
  answer within the sample's window keeps what the sample before counted for its name. -/
  held :
    (List (String × String) → Status.Status) →
      Option (List (String × Status.Attention)) →
      List (List (String × String)) → List (String × Status.Attention)

end Linger.Display
