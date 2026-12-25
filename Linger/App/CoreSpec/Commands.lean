module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec

public section

/-! # What the command line is stated in

The executor a command line reaches and where each command line goes, the operations of the
session model, the command table, its rows and a command's line in help, an operation's one
command, a record's fields and the table of them, what a command does with a name's saved session
and what an attach to it does, the requests a command line makes and what each can find, what
`wait` hears on each look at a name and does next, what `kill` hears on each look at a name once
a daemon has taken its request and does next, and the steps of `capture` of a saved session,
which of them hold the name's locks and which wait on a party outside linger, what such a capture
shows, what a daemon's `info` answer says that decides whether an attach hands the daemon over to
the attaching binary, and what linger's commands decide as a daemon answers them. What a command
answers is the operating system's vocabulary, `Linger.Os.Answer`, which the selector answers in
too. -/

namespace Linger.App.Entry

/-- The executor that receives a command line: the interactive selector or the session CLI. -/
inductive Route where
  /-- `attach` without a target: open the selector, read-only on request. -/
  | selector (readOnly : Bool)
  /-- Every other command line, with its exact arguments; an empty one becomes `--help`. -/
  | session (args : List String)
  deriving BEq, Repr

/-- Where a command line goes: bare invocation explains the CLI, as `--help` does, `attach` with no
operand, after `--` or not, opens the selector, read-only on request, and every other command line
reaches the session CLI with its exact words. -/
@[expose]
def Route.of (args : List String) : Route :=
  if args = [] then .session ["--help"]
  else
    if args = ["attach"] ∨ args = ["attach", "--"] then .selector false
    else
      if args = ["attach", "--read-only"] ∨ args = ["attach", "--read-only", "--"] then
        .selector true
      else .session args

end Linger.App.Entry

namespace Linger.App.Commands

/-- The operations of the session model, each with the meaning it has for a session, in the order
help lists them. A command exists only for an `Op`, and each `Op` has exactly one command, spelled
one way: adding a command adds an `Op` here, which changes what linger claims. -/
inductive Op where
  /-- Connect this terminal to a session, starting one under the name when there is none, and
  resuming the latest tmux-resurrect save's pane of that name when no record names it, or choose
  one when no name is given; read-only on request. -/
  | attach
  /-- Report sessions: every local one, with the panes of the latest tmux-resurrect save no
  record names, the named ones, the remote hosts' too, the attention counts, or the names and
  directories as a tmux-resurrect save. -/
  | list
  /-- Start a program, exactly as named, in a new session. -/
  | start
  /-- Run a saved or ended session's program again, from its saved screen and directory, or a
  shell from a saved tmux pane's. -/
  | resume
  /-- Deliver bytes to a session's program as its input. -/
  | send
  /-- Disconnect every client attached to a session; the session runs on. -/
  | detach
  /-- End a session, discard a saved or ended one, or hide a saved tmux pane for good. -/
  | kill
  /-- Give a session a new name; its ID, and so everything else of it, stays. -/
  | rename
  /-- Read a session's screen, or its history. -/
  | capture
  /-- Set the terminal size of a session no client is attached to. -/
  | resize
  /-- Wait for sessions' programs to end, and answer how they ended. -/
  | wait
  /-- Answer the operations above, one JSON-RPC 2.0 request each, on standard input and output,
  for a client that runs linger as a child with pipes (`Serve.methods`). -/
  | serve
  /-- Serve one session's screen to a pane on standard input and output as serve-table 2 frames,
  attached as `attach` attaches with no command, read-only on request, typing the pane's keys
  into the session and sizing it to the pane's size (`Serve.Table.Peer`). -/
  | serveTable
  deriving Repr, DecidableEq

/-- Every operation, once each, in the order of its constructors. -/
@[expose]
def Op.all : List Op :=
  [.attach, .list, .start, .resume, .send, .detach, .kill, .rename, .capture, .resize, .wait,
    .serve, .serveTable]

/-- The keys of a session's record an operation's command writes, of a session that exists: a
rename gives the session its new name, and no other command writes a field of its record, though
what one does may change what linger or the program reports there, as a detach changes who
watches the session. -/
@[expose]
def Op.writes : Op → List String
  | .rename => ["name"]
  | _ => []

/-- How many of a command's operands, from the first, it reads as session names: so many, or all
of them. The operands after its names it reads as they are. -/
inductive Named where
  /-- The first `count` operands. -/
  | first (count : Nat)
  /-- Every operand. -/
  | all
  deriving Repr, DecidableEq

/-- Whether a command line's names and the operands after them are as many as `Named` says: `count`
names, or every operand a name and none after them. -/
@[expose]
def Named.Fits : Named → List String → List String → Prop
  | .first count, names, _ => names.length = count
  | .all, _, words => words = []

/-- One row of the command table: the one command of an operation. -/
structure Command where
  /-- The word that names the command, its only spelling. -/
  word : String
  /-- The operation it performs. -/
  op : Op
  /-- The options it takes, each a flag that takes no argument, in the order a command line gives
  them. -/
  options : List String
  /-- How many of its operands are session names. -/
  named : Named
  /-- Its operands, as help and its usage error show them. -/
  operands : String
  /-- What it does, in a few words. -/
  summary : String
  deriving Repr, DecidableEq

/-- **A command's arguments, as help and its usage error show them**: each option it takes, in its
row's order, in brackets, since a command line may leave each out, then its operands. -/
@[expose]
def Command.args (command : Command) : String :=
  String.intercalate " "
    (command.options.map (fun option => "[" ++ option ++ "]") ++
      if command.operands = "" then [] else [command.operands])

/-- The command table, in the order `linger --help` lists it: one row for each `Op`. -/
@[expose]
def table : List Command :=
  [{ word := "attach", op := .attach, options := ["--read-only"], named := .first 1,
     operands := "[name] [command...]", summary := "Choose, create or attach to a session" },
    { word := "ls", op := .list, options := ["-r", "--porcelain", "--summary", "--resurrect"],
      named := .all, operands := "[name...]", summary := "List sessions and tmux panes" },
    { word := "start", op := .start, options := [], named := .first 1,
      operands := "<name> <program> [args...]",
      summary := "Start a program, exactly, in a new session" },
    { word := "resume", op := .resume, options := [], named := .first 1, operands := "<name>",
      summary := "Run a saved or ended session's program again" },
    { word := "send", op := .send, options := [], named := .first 1, operands := "<name> <text|->",
      summary := "Send raw input; - reads stdin" },
    { word := "detach", op := .detach, options := [], named := .first 1, operands := "<name>",
      summary := "Detach all clients from a session" },
    { word := "kill", op := .kill, options := [], named := .first 1, operands := "<name>",
      summary := "End a session, or discard a saved one or tmux pane" },
    { word := "rename", op := .rename, options := [], named := .first 2,
      operands := "<name> <new-name>", summary := "Give a session a new name" },
    { word := "capture", op := .capture, options := ["--history"], named := .first 1,
      operands := "<name>", summary := "Print the live or saved screen" },
    { word := "resize", op := .resize, options := [], named := .first 1,
      operands := "<name> <cols> <rows>", summary := "Resize a detached session" },
    { word := "wait", op := .wait, options := [], named := .all, operands := "<name>...",
      summary := "Wait for programs to end" },
    { word := "serve", op := .serve, options := [], named := .first 0, operands := "",
      summary := "Answer JSON-RPC 2.0 on stdin and stdout, a message a line" },
    { word := "serve-table", op := .serveTable, options := ["--read-only"], named := .first 1,
      operands := "<name>", summary := "Serve a session's screen to a pane as serve-table 2" }]

/-- The column help starts each summary at. -/
@[expose]
def summaryColumn : Nat := 42

/-- A command's line in `linger --help`: its word and arguments (`Command.args`), then its summary
from `summaryColumn` on, at least two spaces after them, in columns as the terminal's reference
draws them (`Terminal.Vt.Ref.columns`). -/
@[expose]
def helpLine (command : Command) : String :=
  command.word ++ " " ++
    (command.args.pushn ' '
        (max 2
          (summaryColumn - Terminal.Vt.Ref.columns (command.word ++ " " ++ command.args).toList)) ++
      command.summary)

/-- The usage error a command with the wrong arguments prints: its own row's arguments. -/
@[expose]
def usageLine (command : Command) : String :=
  if command.args.isEmpty then s!"usage: linger {command.word}"
  else s!"usage: linger {command.word} {command.args}"

/-- A line of the exit statuses `linger --help` lists: a status, in a column five wide as the
terminal's reference draws it (`Terminal.Vt.Ref.columns`), and what the answer it gives means. -/
@[expose]
def exitLine (status : UInt32) (meaning : String) : String :=
  (toString status).pushn ' ' (5 - Terminal.Vt.Ref.columns (toString status).toList) ++ meaning

/-- **What `linger --help` prints after the commands' lines**, of the status legend `legend`, the
marks titles and `ls --summary` count, `counted`, and each answer's exit status, `code`: a blank
line, the program's two options, `--help` and `--version`, and a blank line; the legend, each
column's heading as it is and each glyph's line indented two spaces; which marks titles and
`ls --summary` count; and, after a blank line, the exit statuses every command shares, a
program's and a signal's, then a line for each of linger's own answers, in the order
`Os.Answer.listed` gives them, indented two spaces: its status and what it means (`exitLine`,
`Os.Answer.meaning`). -/
@[expose]
def helpFooter (legend : List String) (counted : List Char) (code : Os.Answer → UInt32) :
    List String :=
  ["", "--help shows this; --version prints the version and state paths", ""] ++
    legend.map (fun line => if line = "Attention" ∨ line = "State" then line else "  " ++ line) ++
    ["Titles and ls --summary count " ++ String.intercalate " " (counted.map String.singleton), "",
      "Exit statuses: the program's own, when the command waits for it to end; 128+N when",
      "signal N stops the command, or the session it attaches to or waits for; otherwise"] ++
    Os.Answer.listed.map fun answer => "  " ++ exitLine (code answer) answer.meaning

/-! ## A command line

linger's command lines are POSIX utility syntax (XBD 12.2): after its command's word, a line gives
the options it takes, each a flag of its row's that takes no argument (guideline 7), so that no
option-argument is optional, each at most once and in its row's order, then its operands
(guideline 9). Its operands are the session names its command reads, as many as its row's `named`
says, then the words it reads as they are. A command takes `--` before its operands (guideline 10)
and writes it exactly when one of its names starts with `-`, so that the name reads as a name and
not as an option; no word after the first operand reads as an option, so the words after the names
need none. A command line has one spelling and the `--` the standard lets it give
(`CliOrthogonal`). -/

/-- **A command line**, after `linger`: its command's word, the options it gives, the session names
it gives, and the words after them. -/
structure Line where
  /-- Its command's word. -/
  word : String
  /-- The options it gives, in its row's order. -/
  options : List String
  /-- The session names it gives. -/
  names : List String
  /-- The operands after its names, as they are. -/
  words : List String
  deriving Repr, DecidableEq

/-- **How a command line is written**: its word, its options, then `--` exactly when one of its
names starts with `-`, then its names and the words after them. -/
@[expose]
def Line.render (line : Line) : List String :=
  line.word ::
    (line.options ++
      ((if line.names.any (·.startsWith "-") then ["--"] else []) ++ (line.names ++ line.words)))

/-- **A command line that ends its options with `--`**, which every command takes, whatever its
operands begin with (guideline 10). -/
@[expose]
def Line.ended (line : Line) : List String :=
  line.word :: (line.options ++ ("--" :: (line.names ++ line.words)))

end Linger.App.Commands

namespace Linger.App.Fields

/-- What a field is to its reader: shown in a human row as clean text, or exact, a machine's,
which only `--porcelain` gives and no human row shows. -/
inductive Kind where
  /-- Shown in human rows, as clean text. -/
  | human
  /-- Exact: an ID, a process, a path, a protocol or a format, for porcelain readers alone. -/
  | machine
  deriving DecidableEq, Repr

/-- Who writes a field, its one owner: the user, through the one command of this operation; the
session's program, through what it writes to its terminal; or linger, from what it observes and
keeps. Only a field the user owns has a command that writes it. -/
inductive Owner where
  /-- The user, through the one command of this operation. -/
  | user (op : Commands.Op)
  /-- The session's program, its shell included. -/
  | program
  /-- linger, from what it observes and keeps. -/
  | linger
  deriving DecidableEq, Repr

/-- A field of a session's record, as listings report it: its key, its kind, its owner, and its
role, what it tells, which no other field of the same owner tells. -/
structure Field where
  /-- The key listings report it under. -/
  key : String
  /-- Whether human rows show it. -/
  kind : Kind
  /-- Who writes it. -/
  owner : Owner
  /-- What it tells. -/
  role : String
  deriving DecidableEq, Repr

/-- Whether a table gives the field of this key this owner. -/
@[expose]
def owns (table : List Field) (owner : Owner) (key : String) : Bool :=
  table.any fun f => f.key == key && f.owner == owner

/-! ## A record's fields

**Fields are human or machine, each with one owner.** A human field is shown in rows as clean
text; a machine field is exact, never shown in a human row, and only `--porcelain` gives it. Each
field has one writer: the user, through exactly one command, the session's program, through what
it writes and what the operating system reports of its terminal, or linger. The program's fields
a listing reports are readings of what the session keeps of it (`Session.Owned`), which only their
sources change (`fields_from_owners`). The name is the one field the user owns, which
`rename` writes: it says what the session is. A description an older linger saved is linger's to
keep, read only, and shows where the program's title would while the program sets none. The name
the session's starter gave, `started_by`, is a fact of its start, which linger writes once, when
the session starts new, and keeps. -/

/-- The fields of a session's record listings report, each once. -/
@[expose]
def table : List Field :=
  [{ key := "name", kind := .human, owner := .user .rename,
     role := "what the user calls the session" },
    { key := "title", kind := .human, owner := .program,
      role := "what the program calls its window" },
    { key := "status_text", kind := .human, owner := .program,
      role := "the status text the program last gave" },
    { key := "notice", kind := .human, owner := .program,
      role := "the program's last notification since a look" },
    { key := "lastcmd", kind := .human, owner := .program,
      role := "the shell's last command since a look" },
    { key := "lastexit", kind := .human, owner := .program,
      role := "how the shell's last command ended" },
    { key := "attention", kind := .human, owner := .linger,
      role := "whether there is something for you since a look" },
    { key := "status", kind := .human, owner := .linger, role := "what the session is" },
    { key := "state", kind := .human, owner := .linger,
      role := "whether the session runs or is saved" },
    { key := "saved", kind := .human, owner := .linger,
      role := "the signal that saved the session" },
    { key := "signal", kind := .human, owner := .linger,
      role := "the signal that killed the program" },
    { key := "outcome", kind := .human, owner := .linger,
      role := "that linger did not see the end" },
    { key := "exit", kind := .human, owner := .linger, role := "the program's exit status" },
    { key := "cmd", kind := .human, owner := .linger, role := "the command the session runs" },
    { key := "source", kind := .human, owner := .linger,
      role := "the source a saved pane came from" },
    { key := "reach", kind := .human, owner := .linger,
      role := "how this linger reaches the session's daemon" },
    { key := "savefailed", kind := .human, owner := .linger,
      role := "whether the session's last save failed" },
    { key := "savelate", kind := .human, owner := .linger,
      role := "whether the save that runs is late" },
    { key := "description", kind := .human, owner := .linger,
      role := "the caption an older linger saved" },
    { key := "fg", kind := .human, owner := .program, role := "the program in the foreground" },
    { key := "fgdir", kind := .human, owner := .program,
      role := "the foreground program's directory" },
    { key := "idle", kind := .human, owner := .linger,
      role := "how long the program has been quiet" },
    { key := "clients", kind := .human, owner := .linger, role := "who watches the session" },
    { key := "pid", kind := .machine, owner := .linger, role := "the program's process" },
    { key := "lastsave", kind := .machine, owner := .linger,
      role := "when the last save that landed was asked" },
    { key := "fgpid", kind := .machine, owner := .program,
      role := "the foreground program's process" },
    { key := "echo", kind := .machine, owner := .program,
      role := "whether the program's terminal echoes what is typed" },
    { key := "ready", kind := .machine, owner := .program,
      role := "whether the program said it is ready" },
    { key := "login", kind := .machine, owner := .linger,
      role := "whether the foreground program is the login shell" },
    { key := "wire", kind := .machine, owner := .linger,
      role := "the wire protocol level the daemon speaks" },
    { key := "started_by", kind := .machine, owner := .linger,
      role := "the name the session's starter gave" }]

end Linger.App.Fields

namespace Linger.App

/-- What a command does with a name no live session holds, from what the name's checkpoint
file holds, given what a checkpoint holds: start a new session, resume the saved one, or start
nothing, leave the file as it is and answer why. -/
inductive Recovery (C : Type) where
  /-- Start a new session under the name. -/
  | fresh
  /-- Resume the session this checkpoint saved. -/
  | resume (c : C)
  /-- Start nothing, leave the file as it is, and answer this. -/
  | refuse (answer : Os.Answer)
  deriving Repr, DecidableEq

end Linger.App

namespace Linger.App.Visit

/-- One step of an attach to a session its checkpoint saved, which an attach takes when no
daemon answers for the name. -/
inductive Step where
  /-- Run the session's program again from its saved screen, as `resume` does. -/
  | resume
  /-- Show the saved screen until the viewer leaves with the detach key. A viewer a signal
  interrupts may not have shown it, and takes no later step. -/
  | show
  /-- Tell the viewer how the session's program ended, and answer as its ending does. -/
  | tell (outcome : Linger.Session.Outcome)
  /-- Discard the session: delete its checkpoint, when it is still the one shown, and leave its
  end record, which `wait` and `ls` read, and its final screen, which `capture` shows until the
  next session takes the name or a kill discards it. -/
  | discard
  deriving Repr, DecidableEq

/-- Who attaches to a session no daemon answers for, as the attach's mode and terminal say: a
person at the attach client's own terminal, whose keys reach the program (`typist`); a program that
attaches writable on a terminal it gives, as `serve`'s `session/attach` and `session/table` and the
Lean API with a terminal of its own do (`agent`); or any attach that is read-only (`watcher`). -/
inductive Viewer where
  /-- A writable attach on the attach client's own terminal. -/
  | typist
  /-- A writable attach on a terminal the program that attaches gives. -/
  | agent
  /-- A read-only attach. -/
  | watcher
  deriving Repr, DecidableEq

end Linger.App.Visit

namespace Linger.App.Recovery

/-- What an attach does with a saved session, by who attaches (`Visit.Viewer`), from the bytes of
the name's end record, `none` when there is none. A watcher views the saved screen, and tells how
its program ended when the record says it did, discarding nothing. A writer resumes a session
whose program did not end by itself: a saved or running one, one with no record, and one whose
program a signal ended or whose end linger did not see (`Session.Outcome.interrupts`), which a
kill would have left with no checkpoint to resume. Of a program that ended with an exit status, a
writer shows the result and tells how it ended, and a typist, who has then seen it, discards it. -/
@[expose]
def visit (viewer : Visit.Viewer) (record : Option (List UInt8)) : List Visit.Step :=
  match record.bind Linger.Session.Record.decode with
  | some (.ended outcome) =>
    if viewer == .watcher then [.show, .tell outcome]
    else
      if outcome.interrupts then [.resume]
      else if viewer == .typist then [.show, .tell outcome, .discard] else [.show, .tell outcome]
  | _ => if viewer == .watcher then [.show] else [.resume]

end Linger.App.Recovery

namespace Linger.App.Attach

/-- How many daemons a writable attach begins over its looks at a name, each look `true` when it
found no session there, no daemon answering and no ended session to show, so that the attach would
create or resume the name's session, where `starts` decides, of whether the attach began one at an
earlier look, whether it begins one at such a look. An attach looks again when a daemon hangs up
before it says what it is, as one whose program cannot start does, so that a look after the one
that began a daemon can find no session. -/
@[expose]
def begun (starts : Bool → Bool) : List Bool → Bool → Nat
  | [], _ => 0
  | found :: looks, began =>
    if found && starts began then begun starts looks true + 1 else begun starts looks began

/-- **What an attach says once it left holding `unsent` bytes typed for the session `name` that its
daemon did not take**: those it held that its daemon took none of within the reply wait
(`Session.replyMs`), and, once its hold filled (`Session.Attach.holdCap`), those its terminal still
held, which it read so that the shell that ran the attach reads none of them. The attach answers as
its leave does, 0 for a detach and 128 + N for signal N. -/
@[expose]
def says (name : String) (unsent : Nat) : String :=
  s!"{unsent} bytes typed for '{name}' were not sent: its daemon did not take them in time"

end Linger.App.Attach

namespace Linger.App.Api

/-- What `ls` reports. -/
inductive View where
  /-- The attention counts, `--summary`. -/
  | summary
  /-- The local sessions' names and directories as a tmux-resurrect save, `--resurrect`. -/
  | resurrect
  /-- Every local session, with the panes of the latest tmux-resurrect save no record names, and
  with `-r` the remotes file's hosts' too; as records with `--porcelain`. -/
  | every (porcelain remote : Bool)
  /-- The named sessions, in the order named; as records with `--porcelain`. -/
  | named (porcelain : Bool) (names : List String)
  deriving Repr, DecidableEq

/-- What `send` delivers to a session's program. -/
inductive Input where
  /-- This text, one operand, as one input. -/
  | text (text : String)
  /-- Standard input's bytes, exactly, as they arrive, until it ends: `-`. -/
  | stdin
  deriving Repr, DecidableEq

/-- What a command line asks for: its operation, with each of the operation's options and operands
one typed parameter. A target is an exact session name or `name@host`. -/
inductive Request where
  /-- `attach`: connect this terminal to the target, read-only on request, starting the session
  with this command, or the shell when it is empty, when none holds the name. -/
  | attach (readOnly : Bool) (target : String) (command : List String)
  /-- `ls`: report sessions. -/
  | list (view : View)
  /-- `start`: run `program` with `args`, exactly, in a new session under the target. -/
  | start (target program : String) (args : List String)
  /-- `resume`: run a saved or ended session's program again. -/
  | resume (target : String)
  /-- `send`: deliver input to the session's program. -/
  | send (target : String) (input : Input)
  /-- `detach`: disconnect every client attached to the session. -/
  | detach (target : String)
  /-- `kill`: end the session, or discard a saved one or a saved tmux pane. -/
  | kill (target : String)
  /-- `rename`: give the session the name `new`. -/
  | rename (target new : String)
  /-- `capture`: read the session's screen, or its history. -/
  | capture (history : Bool) (target : String)
  /-- `resize`: set the size of a session no client is attached to. -/
  | resize (target : String) (cols rows : Nat)
  /-- `wait`: wait for the sessions' programs to end. -/
  | wait (targets : List String)
  /-- `serve`: answer the JSON-RPC requests standard input carries, one message a line, until it
  ends. -/
  | serve
  /-- `serve-table`: serve the target's screen to a pane on standard input and output as
  serve-table 2, read-only on request. -/
  | serveTable (readOnly : Bool) (target : String)
  deriving Repr, DecidableEq

/-- The operation a request performs. -/
@[expose]
def Request.op : Request → Commands.Op
  | .attach .. => .attach
  | .list _ => .list
  | .start .. => .start
  | .resume _ => .resume
  | .send .. => .send
  | .detach _ => .detach
  | .kill _ => .kill
  | .rename .. => .rename
  | .capture .. => .capture
  | .resize .. => .resize
  | .wait _ => .wait
  | .serve => .serve
  | .serveTable .. => .serveTable

/-- **The command line of a request**, after `linger`, as help spells its command
(`Commands.Command.args`): its command's word, each option the request takes, in its row's order,
the session names it gives, and then its other operands: `ls`'s `-r`, then `--porcelain`, with the
names it lists; `send`'s text, or `-` for standard input; and a size in decimal. -/
@[expose]
def Request.line : Request → Commands.Line
  | .attach readOnly target command =>
    ⟨"attach", if readOnly then ["--read-only"] else [], [target], command⟩
  | .list .summary => ⟨"ls", ["--summary"], [], []⟩
  | .list .resurrect => ⟨"ls", ["--resurrect"], [], []⟩
  | .list (.every porcelain remote) =>
    ⟨"ls", (if remote then ["-r"] else []) ++ if porcelain then ["--porcelain"] else [], [], []⟩
  | .list (.named porcelain names) => ⟨"ls", if porcelain then ["--porcelain"] else [], names, []⟩
  | .start target program args => ⟨"start", [], [target], program :: args⟩
  | .resume target => ⟨"resume", [], [target], []⟩
  | .send target .stdin => ⟨"send", [], [target], ["-"]⟩
  | .send target (.text text) => ⟨"send", [], [target], [text]⟩
  | .detach target => ⟨"detach", [], [target], []⟩
  | .kill target => ⟨"kill", [], [target], []⟩
  | .rename target new => ⟨"rename", [], [target, new], []⟩
  | .capture history target => ⟨"capture", if history then ["--history"] else [], [target], []⟩
  | .resize target cols rows => ⟨"resize", [], [target], [toString cols, toString rows]⟩
  | .wait targets => ⟨"wait", [], targets, []⟩
  | .serve => ⟨"serve", [], [], []⟩
  | .serveTable readOnly target =>
    ⟨"serve-table", if readOnly then ["--read-only"] else [], [target], []⟩

/-- **The command line that makes a request**, as it is written (`Commands.Line.render`): `--`
before its names exactly when one of them starts with `-`. -/
@[expose]
def Request.argv (request : Request) : List String := request.line.render

/-- **The requests a command line makes**: every request but a read-only attach given a command,
which `attach --read-only` does not take; a listing of named sessions that names none, which `ls`
reads as every session's; the text `-`, which `send` reads as standard input; a size the emulator
would clamp (`Terminal.Vt.clampDim`); and a wait for no session. -/
@[expose]
def Request.Spelled : Request → Prop
  | .attach readOnly _ command => readOnly = true → command = []
  | .list (.named _ names) => names ≠ []
  | .send _ (.text text) => text ≠ "-"
  | .resize _ cols rows => Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows
  | .wait targets => targets ≠ []
  | _ => True

/-- **The sessions a request names**: its target, a wait's targets, and none for a listing, whose
view says what it lists, and for `serve`. -/
@[expose]
def Request.targets : Request → List String
  | .attach _ target _ | .start target .. | .resume target | .send target _ | .detach target |
    .kill target | .rename target _ | .capture _ target | .resize target .. |
    .serveTable _ target => [target]
  | .wait targets => targets
  | .list _ | .serve => []

/-- Why the words after an operation's command name no request, when its usage line alone does
not say it: a read-only attach given a command, or a size that is a number but one the emulator
would clamp or one not written in plain decimal, as `080` and `1_000` are not. -/
@[expose]
def complaint (targetArgs : List String → Option (String × List String)) :
    Commands.Op → List String → Option String
  | .attach, "--read-only" :: args =>
    match targetArgs args with
    | some (_, _ :: _) => some "read-only attach does not accept a command"
    | _ => none
  | .resize, args =>
    match targetArgs args with
    | some (_, [cols, rows]) =>
      match cols.toNat?, rows.toNat? with
      | some _, some _ =>
        some "size must be 1..1000, in plain decimal (the emulator clamps at 1000)"
      | _, _ => none
    | _ => none
  | _, _ => none

/-- What a request does to the sessions it names, as the session model reads it: the message it
sends each one's daemon, or the transition it takes. -/
inductive Act where
  /-- Connect as a client in this mode, `Wire.Msg.attach`, starting the session with this command
  when none holds the name. -/
  | attach (mode : Session.Mode) (command : List String)
  /-- Read the sessions' records, asking each live daemon `Wire.Msg.info`, as the view says. -/
  | list (view : View)
  /-- Start a new session running this program with these arguments, as `Start.plan` decides. -/
  | start (program : String) (args : List String)
  /-- Run a saved session's program again, as `Session.Start.resumeOf` decides. -/
  | resume
  /-- Ask the session's daemon its wire level, `Wire.Msg.info`, and, once it said that it speaks
  this linger's, deliver these bytes to the program, in the input frames `Wire.inputFrames` cuts,
  and then ask `Wire.Msg.info` on the same connection, whose answer tells how many of their bytes
  the daemon dropped and whose `done` confirms them, as `Send.Heard` reads it. -/
  | deliver (bytes : List UInt8)
  /-- Ask the session's daemon its wire level as `deliver` does, and then deliver standard input's
  bytes as they arrive, in the same frames, each read's followed by `Wire.Msg.info` on the same
  connection, whose `done`s confirm them all once it ends. -/
  | pipe
  /-- Send each named session's daemon this one request, and answer from its reply. -/
  | ask (request : Session.Wire.Msg)
  /-- Give the session this name, as `Names.Rename.plan` decides and `Names.rename` moves it. -/
  | rename (new : String)
  /-- Read JSON-RPC requests from standard input until it ends, and take each one's transition as
  its method's command line would (`Serve.words`), answering on standard output. -/
  | serve
  /-- Connect as a client in this mode, as an attach with no command does, `Wire.Msg.attach`, whose
  terminal is a pane on standard input and output that speaks serve-table 2 (`Serve.Table.Peer`):
  its frames show the session's screen, and its controls carry the pane's keys and its size. -/
  | table (mode : Session.Mode)
  deriving Repr, DecidableEq

/-- **What each request means**: the transition its operation takes, each operation's its own;
`serve-table`'s is a pane's attach, `Act.table`. -/
@[expose]
def Request.act : Request → Act
  | .attach readOnly _ command => .attach (if readOnly then .readOnly else .writable) command
  | .list view => .list view
  | .start _ program args => .start program args
  | .resume _ => .resume
  | .send _ (.text text) => .deliver text.toUTF8.toList
  | .send _ .stdin => .pipe
  | .detach _ => .ask .detachAll
  | .kill _ => .ask .kill
  | .rename _ new => .rename new
  | .capture history _ => .ask (if history then .history else .screen)
  | .resize _ cols rows => .ask (.resize cols.toUInt32 rows.toUInt32)
  | .wait _ => .ask .wait
  | .serve => .serve
  | .serveTable readOnly _ => .table (if readOnly then .readOnly else .writable)

/-- **Whether a transition must speak this linger's wire to the session's daemon**, beyond the
`info` and `kill` frames every level reads alike: an attach, in either mode, a pane's, a delivery, a
pipe and a rename, which hand a daemon of an older build over to this binary first, when it can
hand its session over (`Handover.plan`), and go on only with a daemon that speaks this linger's
wire level (`Handover.Reach`); a listing, a request a daemon answers as it is (`ask`), a start, a
resume and `serve`, whose methods take their own requests' transitions, do not. -/
@[expose]
def Act.needsWire : Act → Bool
  | .attach .. | .table _ | .deliver _ | .pipe | .rename _ => true
  | .list _ | .start .. | .resume | .ask _ | .serve => false

/-- What a command found, each the condition of the answer it gives (`Found.answer`). -/
inductive Found where
  /-- It did what was asked. -/
  | done
  /-- No session has the name it was given. -/
  | missing
  /-- It did not do what was asked, and says why: the daemon refused or went silent, the
  connection was lost, the session ended first, another process holds the name, or a session
  holds a name the request was to take. -/
  | refused
  /-- An operand is not one linger takes: a malformed target or name, or a size outside the
  emulator's. -/
  | invalid
  /-- Its deadline passed first, or a daemon did not answer in time, so that nothing was done: the
  daemon it began, which started nothing, the one it was to send keys to, which it sent nothing,
  the one it asked, whose queue of connections stayed full, as the queue of a daemon that takes
  no connection stays, so that it took none of the command's (`Session.connectWaitMs`), or a
  host's `serve`, which gave no answer within `Patience.remoteWaitMs` to a command that asked it
  nothing that changes anything there (`Serve.Remote.reads`), or wrote nothing for that long while
  `wait` awaited its answer (`Serve.Remote.noticed`). -/
  | late
  /-- The daemon it began took its request and did not say, within the waits linger states
  (`Patience.takenWaitMs`), whether the program started: that daemon decides it, and the command
  cannot tell; or a host's `serve`, which linger asked something that changes something there,
  gave no answer within `Patience.remoteWaitMs`, and the command cannot tell what was done
  there. -/
  | untold
  /-- linger failed, or could not find out what was asked. -/
  | unknown
  /-- The program it was to run did not start, and a shell or `env -C` reports this status for
  that: 125 for a directory it cannot enter, 126 for a program it cannot run, 127 for one it
  cannot find. -/
  | unstarted (status : UInt8)
  /-- The session it attached to or waited for ended this way. -/
  | ended (ending : Session.Ending)
  /-- What it ran exited with this status, as a shell reports it: the program of a session whose
  daemon, an older linger's, told no more. -/
  | status (status : UInt32)
  /-- What a remote linger answered, through its host's `serve`: its answer, as it gave it. -/
  | heard (answer : Os.Answer)
  /-- A signal stopped it, once it had handed its terminal back. -/
  | stopped (signal : UInt8)
  deriving Repr, DecidableEq

/-- **The answer true of what a command found**, whose code is its exit status. -/
@[expose]
def Found.answer : Found → Os.Answer
  | .done => .done
  | .missing => .notFound
  | .refused => .notDone
  | .invalid => .usage
  | .late => .timedOut
  | .untold => .timedOut
  | .unknown => .failed
  | .unstarted code => if code = 126 then .cannotRun else if code = 127 then .notFound else .failed
  | .ended ending => ending.answer
  | .status code => .program code
  | .heard answer => answer
  | .stopped signal => .stopped signal

/-- **The worse of two findings** of one command's requests, as its exit status tells them: the
one whose answer's standard status is the higher (`Os.Answer.standard`), and of two of one status
the first. -/
@[expose]
def Found.worse (a b : Found) : Found := if a.answer.standard < b.answer.standard then b else a

/-- One thing a command says about its request as it goes, which the command line writes to
standard error and a Lean caller reads as it likes. -/
structure Said where
  /-- What it says. -/
  text : String
  /-- Whether it says it on a terminal it has just handed back, where it starts a line of its
  own. -/
  fresh : Bool := false
  deriving Repr, DecidableEq

/-- **A character of what a command says, as the command line writes it**: a line break as it is,
which an error that names a file holds (`IO.Error.toString`), and any other character as linger
writes it in a sequence of its own (`Terminal.Render.scrub`), with a bidirectional control
(`Target.Name.bidiControl`) as U+FFFD, the replacement character, as well: a name a person typed
or a reason a host gave may hold a control or an escape, which a terminal would act on. -/
@[expose]
def Said.drawn (c : Char) : Char :=
  if c = '\n' then c else if Target.Name.bidiControl c then '\uFFFD' else Terminal.Render.scrub c

end Linger.App.Api

namespace Linger.App.Commands

/-- **What each operation can find**, and so the answers it gives: every operation can find
that it did what was asked, refused, met an operand linger does not take, could not find out,
relayed the status an older daemon told, or heard what a remote linger answered; each other
finding belongs to the operations named. -/
@[expose]
def Op.finds : Op → Api.Found → Bool
  | _, .done | _, .refused | _, .invalid | _, .unknown | _, .status _ | _, .heard _ => true
  | op, .missing => op != .start && op != .serve
  | op, .late => op != .serve
  | op, .untold => op != .list && op != .capture && op != .wait && op != .serve
  | op, .unstarted _ => op == .attach || op == .start || op == .resume || op == .serveTable
  | op, .ended _ => op == .attach || op == .wait || op == .serveTable
  | op, .stopped _ => op == .attach || op == .list

end Linger.App.Commands

namespace Linger.App.Entry

/-! ## What a session command line is -/

/-- The first words of linger's own entries, a daemon and the steps of its start, resume, upgrade
and handover, which linger writes for itself and no person types. -/
@[expose]
def internal : List String :=
  ["__handed", "__dirs", "__daemon", "__start", "__resume", "__upgraded", "__handoff-formats",
    "__handoff-takes"]

/-- What a session command line is (`top`). -/
inductive Top where
  /-- `--help`: what the command line is. -/
  | help
  /-- `--version`: what linger is. -/
  | version
  /-- A request, which its command performs. -/
  | request (request : Api.Request)
  /-- Words that make no request, of the command the first of them names, if any. -/
  | usage (command : Option Commands.Command)
  /-- One of linger's own entries (`internal`). -/
  | internal
  deriving Repr, DecidableEq

/-- **What a session command line is**: `--help` alone is help and `--version` alone the version,
as GNU's coding standards spell them; a line whose first word is one of linger's own entries'
(`internal`) is that entry; and any other line is the request it makes (`parse`), or a usage error
of the command its first word names (`lookup`), if it names one. -/
@[expose]
def top (parse : List String → Option Api.Request) (lookup : String → Option Commands.Command)
    (args : List String) : Top :=
  if args = ["--help"] then .help
  else
    if args = ["--version"] then .version
    else
      if internal.contains (args.headD "") then .internal
      else
        match parse args with
        | some request => .request request
        | none => .usage (lookup (args.headD ""))

/-- A standard stream linger writes. -/
inductive Stream where
  /-- Standard output. -/
  | out
  /-- Standard error. -/
  | err
  deriving Repr, DecidableEq

/-- **Where a command line that makes no request writes, and what it answers**: help and the
version on standard output, answering done, as GNU's coding standards say; a usage error on
standard error, answering usage, exit status 2; none for a request, whose command writes what it
shows on standard output and what it says on standard error and answers what it found, and none for
one of linger's own entries. -/
@[expose]
def Top.told : Top → Option (Stream × Os.Answer)
  | .help | .version => some (.out, .done)
  | .usage _ => some (.err, .usage)
  | .request _ | .internal => none

end Linger.App.Entry

namespace Linger.App

/-- **linger's command line**: where a command line goes, the command table, the command a word
names, a command's line in help, help's lines, what help prints after them, the version line, the
request a session command line makes, the transition a request takes, the answer to what a
command found, what the command line writes for what a command says, the fields a session's record
holds, each answer's exit status, this binary's build, the worse of two findings of a command's
requests, the answer an exit status read back gives, what a session command line is, the answer
of an error no command catches, and what a command finds when no thread can start for it. -/
structure Cli where
  /-- Where a command line goes: interactive selection or the session CLI. -/
  route : List String → Entry.Route
  /-- The command table, in the order help lists it. -/
  table : List Commands.Command
  /-- The command a word names, if any. -/
  lookup : String → Option Commands.Command
  /-- A command's line in help. -/
  helpLine : Commands.Command → String
  /-- What help lists first: a line for each command. -/
  helpLines : List String
  /-- What help prints after the commands' lines: the program's options, the status legend, the
  marks titles and `ls --summary` count, and the exit statuses. -/
  helpFooter : List String
  /-- The usage error a command prints when its words make no request. -/
  usageLine : Commands.Command → String
  /-- Why a command's words make no request, when its usage line alone does not say it. -/
  complaint : Commands.Op → List String → Option String
  /-- What `--version` says linger is, its first line. -/
  versionLine : String
  /-- The request a session command line makes, if its words make one. -/
  parse : List String → Option Api.Request
  /-- The transition a request takes. -/
  plan : Api.Request → Api.Act
  /-- The answer to what a command found. -/
  answer : Api.Found → Os.Answer
  /-- What the command line writes to standard error for what a command says. -/
  render : Api.Said → String
  /-- The fields a session's record holds: each key, its kind and its owner. -/
  fields : List Fields.Field
  /-- The exit status of each answer. -/
  code : Os.Answer → UInt32
  /-- This binary's build. -/
  build : Nat
  /-- The finding a command of several requests answers, of two of their findings. -/
  worse : Api.Found → Api.Found → Api.Found
  /-- The answer an exit status gives when that status is all a command has. -/
  ofCode : UInt32 → Os.Answer
  /-- What a session command line is: help, the version, a request, a usage error or one of
  linger's own entries. -/
  top : List String → Entry.Top
  /-- What linger answers for an error no command catches, which it writes on standard error
  after `linger: `. -/
  uncaught : Os.Answer
  /-- What a command, an attach or a call of `serve` finds when no thread can start for it now, as
  on a host at its limit of processes, where Lean's runtime would end the process: it starts none
  and says so (`Os.Shell.dedicated`). -/
  noThread : Api.Found

end Linger.App

namespace Linger.App

/-! ## What a name keeps while no daemon answers for it -/

/-- What a name keeps while no daemon answers for it, as every command reads its files
(`Kept.of`): `ls NAME`, `wait`, `resume`, `capture` and `kill` each act on what it keeps, and a kill
discards the newest of it (`Kill.Discard`). -/
inductive Kept where
  /-- A session's checkpoint, whose program did not end by itself, which `resume` runs again from
  its screen: by the signal that stopped its daemon, which saved it, or `none` when its end record
  does not say, as of a daemon that died while its program ran. -/
  | save (signal : Option UInt8)
  /-- The checkpoint of a session whose program ended this way: by itself, with an exit status,
  while nobody watched, which a writer's attach shows, telling how it ended, or by a signal linger
  did not send or as linger did not see (`Session.Outcome.interrupts`), seen or not, which a
  writer's attach resumes; `resume` runs either again from its screen. -/
  | unseen (outcome : Linger.Session.Outcome)
  /-- The final screen a session's program left when it ended, which `capture` shows, and how it
  ended, `unknown` when its end record does not say; nothing runs it again. -/
  | screen (outcome : Linger.Session.Outcome)
  /-- Only how the program of the session that last held the name ended. -/
  | ending (outcome : Linger.Session.Outcome)
  /-- No session: the latest tmux-resurrect save's pane of the name, which `resume` takes as a
  save and runs. -/
  | pane
  /-- Nothing: a kill discarded what the name kept, when `dismissed`, or no session took it. -/
  | nothing (dismissed : Bool)
  deriving Repr, DecidableEq

/-- **What a name no daemon answers for keeps**, read from the bytes of its end record, `none` for
no file, whether it has a checkpoint and a final screen, and whether the latest tmux-resurrect save
has a pane of the name that no record of it hides, the newest first: a checkpoint, of a session
whose program ended unseen when its end record says that it ended (`Session.Record.decode`), and
otherwise a save, by the signal its record names; then a final screen, with how its program
ended; then the end record alone, how a program ended, `unknown` of a running session's record or
of bytes that are no record; then the pane. A record that says that a kill discarded what the name
kept keeps nothing, and so does one that says that a signal saved a session whose checkpoint is
gone, as a kill of an older linger left it, or one cut short before it left `dismissed`, which no
`resume` runs. -/
@[expose]
def Kept.of (record : Option (List UInt8)) (checkpoint final pane : Bool) : Kept :=
  if checkpoint then
    match record.bind Linger.Session.Record.decode with
    | some (.ended outcome) => .unseen outcome
    | some (.saved signal) => .save (some signal)
    | _ => .save none
  else
    if final then
      match record.bind Linger.Session.Record.decode with
      | some (.ended outcome) => .screen outcome
      | _ => .screen .unknown
    else
      match record.bind Linger.Session.Record.decode with
      | some (.ended outcome) => .ending outcome
      | some (.saved _) | some .dismissed => .nothing true
      | some (.running _) => .ending .unknown
      | none => if record.isSome then .ending .unknown else if pane then .pane else .nothing false

/-- **What `wait` and `ls NAME` hear of what a name keeps** while no daemon answers for it
(`Wait.Heard.recorded`, `Named.Heard.recorded`): of a save, that a signal to its daemon saved it, by
that signal, and otherwise that linger did not see how it ended; how its program ended, of a
session whose program ended; that a kill discarded what the name kept, of a name it did; and
nothing of a pane, which is no session, or of a name no session took. -/
@[expose]
def Kept.answer : Kept → Option Linger.Session.Ending
  | .save (some signal) => some (.saved signal)
  | .save none => some (.program .unknown)
  | .unseen outcome | .screen outcome | .ending outcome => some (.program outcome)
  | .pane => none
  | .nothing true => some .dismissed
  | .nothing false => none

end Linger.App

namespace Linger.App.Wait

/-- What one look at a name tells `wait`: its daemon's reply, or, with no daemon to answer, what
the name keeps, that a daemon of another runtime directory holds the name or that another process
does. -/
inductive Heard where
  /-- The daemon said how the session ended: how its program ended, or that a signal stopped the
  daemon, which saved the session. -/
  | ended (ending : Linger.Session.Ending)
  /-- A daemon from before `Wire.Msg.ended` gave only the status a shell would report. -/
  | status (status : UInt32)
  /-- The daemon said nothing before the time limit. -/
  | silent
  /-- The daemon refused, or answered without saying how the program ended. -/
  | refused
  /-- No daemon answered, and what the name keeps says this (`Kept.answer`): `none` when no
  session has taken the name, or of a tmux pane, which is no session. -/
  | recorded (answer : Option Linger.Session.Ending)
  /-- No daemon answered, and another process holds the name, as a daemon does while it starts
  or ends, while none holds it as a daemon does while it listens. -/
  | held
  /-- No daemon answered, and a daemon holds the name as one does exactly while it listens, as
  one of another runtime directory that shares this state directory does while its session runs
  there. -/
  | elsewhere
  deriving Repr, DecidableEq

/-- What `wait` does after a look: answer, or look again, keeping when it first found the name
held with no daemon answering or listening (`Heard.held`), while it still finds it so. -/
inductive Next where
  /-- The wait is over, having found this. -/
  | answer (found : Api.Found)
  /-- Look again; `heldSince` is when the name was first found so held, or `none` when it was
  not on this look. -/
  | again (heldSince : Option Nat)
  deriving Repr, DecidableEq

/-- The answer a wait gives after a look, if it is over. -/
@[expose]
def Next.told : Next → Option Os.Answer
  | .answer found => some found.answer
  | .again _ => none

/-- What `wait` does after a look that heard `heard` at `now` on the monotonic clock, with an
optional `deadline` on the same clock and `heldSince`, when the looks before this one first found
the name held with no daemon answering. An ending, from the daemon or the end record, is what it
found; so are a refusal and a name no session took. A held name is looked at again until it has
been held for `heldNameMs`, and then `wait` could not find out; silence, and a name a daemon of
another runtime directory holds, are looked at again; each of the three is late once the deadline
has passed. -/
@[expose]
def decide (heldNameMs : Nat) (deadline heldSince : Option Nat) (now : Nat) : Heard → Next
  | .ended ending => .answer (.ended ending)
  | .status status => .answer (.status status)
  | .refused => .answer .refused
  | .recorded none => .answer .missing
  | .recorded (some ending) => .answer (.ended ending)
  | .silent | .elsewhere => if deadline.any (· ≤ now) then .answer .late else .again none
  | .held =>
    let since := heldSince.getD now
    if since + heldNameMs ≤ now then .answer .unknown
    else if deadline.any (· ≤ now) then .answer .late else .again (some since)

end Linger.App.Wait

namespace Linger.App.Kill

/-- What one look at a name tells `kill` once the daemon it asked to end the session has taken the
request: who holds the name now. A daemon gives its name up only once its session has ended, and
another session can take the name only after that, so a name no process holds, one a newer
session holds, or the daemon it asked saying that its session ended, means that the session `kill`
asked to end has ended. -/
inductive Heard where
  /-- No process holds the name: the session `kill` asked to end gave it up. -/
  | free
  /-- The daemon `kill` asked still answers for the name as itself: its session has not ended, as
  while its program saves its work. -/
  | asked
  /-- A daemon answers for the name that is not the one `kill` asked: a newer session took the
  name, after the session `kill` asked to end gave it up. -/
  | newer
  /-- A process holds the name that `kill` cannot tell from the daemon it asked: no daemon answers
  for the name, as while a stopped or stuck one answers nobody, while that daemon removes its
  socket and exits, while a newer one starts or while a reader holds the name. -/
  | held
  /-- The daemon `kill` asked answers as itself and says that its session ended: it holds the name
  only until its last write is over (`Session.Disk.Fence.release`). -/
  | ended
  deriving Repr, DecidableEq

/-- What `kill` does after a look: answer, or look again. -/
inductive Next where
  /-- The kill is over, having found this. -/
  | answer (found : Api.Found)
  /-- Look again. -/
  | again
  deriving Repr, DecidableEq

/-- **What a kill says of what a look heard**, of the session's name: while it waits, that it waits
for the session to end, which a kill again ends by force (`Session.Stop.Ask.force`), or that
nothing answers for the session yet; and of a newer session that took the name, that the one it
asked ended and that the name is not free. Nothing of an ending, which its answer, `done`, says. -/
@[expose]
def says (name : String) : Heard → Option String
  | .asked =>
    some s!"waiting for session '{name}' to end; `linger kill {name}` again ends it by force"
  | .held => some s!"no answer from session '{name}' yet; waiting for it"
  | .newer => some s!"session '{name}' ended; the name now belongs to a newer session"
  | .free | .ended => none

/-- What `kill` discards of a name no daemon answers for, holding the name: the newest thing the
name keeps (`Kept`). -/
inductive Discard where
  /-- The saved session: its checkpoint and a final screen an older session left with it, and
  then its end record, in whose place it leaves `dismissed`, so that no command finds a session
  there and a tmux pane of the name stays hidden. -/
  | save
  /-- The screen of a session whose program ended: its checkpoint, kept for an attach to show,
  and its final screen, leaving the end record, which tells how its program ended. -/
  | screen
  /-- How the program of the session that last held the name ended: it leaves `dismissed` in place
  of the end record. -/
  | ending
  /-- The latest tmux-resurrect save's pane of the name, which linger only reads: it leaves the
  import's dismissal as the name's end record (`Import.Importer.dismissal`), which hides the
  pane. -/
  | pane
  /-- Nothing: the name keeps nothing, and no session has it. -/
  | nothing
  deriving Repr, DecidableEq

/-- What a kill that discards this answers: `done`, and that no session has the name, `missing`,
of a name that keeps nothing, as `resume` finds it. -/
@[expose]
def Discard.found : Discard → Api.Found
  | .nothing => .missing
  | _ => .done

end Linger.App.Kill

namespace Linger.App.Named

/-- What `ls NAME` found of a local name: the row the listing of every session gives it, of its
live or saved session, or of the latest tmux-resurrect save's pane of the name, which that listing
lists while no record names it; when that listing gives the name no row, what the name keeps says
(`Kept.answer`), `none` when the name leads to no session or none has taken it; or that another
process held the name for as long as a command looks at a held name (`Wait.heldNameMs`), as a
daemon holds it while it starts or ends, and the listing, asked again, still gave it no row. -/
inductive Heard where
  /-- The listing of every session gives the name this row. -/
  | listed (row : List (String × String))
  /-- That listing gives the name no row, and what the name keeps says this. -/
  | recorded (answer : Option Linger.Session.Ending)
  /-- That listing gives the name no row, and another process held the name throughout. -/
  | held
  deriving Repr, DecidableEq

/-- What `ls NAME` does with a local name, having found what it holds: list a row of it, or list
none and answer. -/
inductive Next where
  /-- List this row of the name. -/
  | lists (row : List (String × String))
  /-- List no row of the name, and answer this. -/
  | answer (found : Api.Found)
  deriving Repr, DecidableEq

end Linger.App.Named

namespace Linger.App.Send

/-- What `send` heard of the daemon of the session it sends to, on one connection: it asked first
the daemon's wire level, `Wire.Msg.info`, and wrote nothing before the daemon answered that it
speaks this linger's (`Session.wire.admits`); then it wrote the frames of what it sends, for
`send -` each read's of standard input, each run of them followed by its fence, an `info`. The
daemon steps a connection's messages in the order they came, as its framer releases them
(`Framer.run_stream`), and answers an `info` only once it stepped every frame before it: first how
many bytes of the connection's input it dropped, when it dropped any, each in a frame it dropped
whole, which came while its program left unread all the input it holds for it (`queue_exact`,
`drops_counted`), and then the session's fields and `done`. A daemon of this linger's level tells
every drop so; one of another level, which may tell none, `send` refused before it wrote, so that a
`done` with no drop told before it means that the daemon dropped nothing. -/
inductive Heard where
  /-- The daemon answered every fence `send` wrote with `done`, having told it that it dropped this
  many bytes of what it wrote, the most it told, 0 when it told none; for `send -`, standard input
  then ended with no byte more. -/
  | confirmed (dropped : Nat)
  /-- The daemon answered nothing in time, so that `send` sent nothing: its queue of connections
  stayed full for as long as a command connects again (`Session.connectWaitMs`), it did not answer
  the request for its wire level within the reply budget, or, once it did, took none of what `send`
  then had to send within it. -/
  | unanswered
  /-- `send` knows what it sent, and it is not all it was to send, as `why` says: before `send`
  sent anything, the daemon said that it speaks another wire level, or none, or it refused or hung
  up; or, every fence `send` wrote answered, having told it that it dropped this many of their
  bytes, the daemon refused, went or was found gone, or, once `send` had sent some, took none of
  the bytes it wrote next within the reply budget, while `send` had more to send. -/
  | cut (dropped : Nat) (why : String)
  /-- `send` wrote bytes no `done` confirmed: the daemon did not answer their fence, or took no
  more of them, within the reply budget, or it refused the fence, hung up or its session ended
  before it answered, as `why` says, so that what `send` wrote may or may not have reached the
  session; the daemon had told it that it dropped this many bytes of what it wrote before. -/
  | unconfirmed (dropped : Nat) (why : String)
  /-- No daemon answers for the session: none listens on its socket, or none answered once the
  command handed it over or took it over. -/
  | gone
  /-- The session's daemon answered `send`'s request for its wire level saying that its session
  ended, so that `send` wrote nothing: it holds the name only until its last write is over
  (`Session.Disk.Fence.release`). -/
  | ended
  deriving Repr, DecidableEq

/-- What `send` says of the bytes the daemon of the session `name` told it dropped, `count` of the
`total` it sent: nothing when it dropped none, and otherwise how many, at least that many once the
count reached the most a daemon counts (`Peer.droppedCap`), and why the daemon dropped them. -/
@[expose]
def dropped (name : String) (count total : Nat) : List String :=
  if count = 0 then []
  else
    [s!"session '{name}' dropped {if count < Session.Peer.droppedCap then "" else "at least "}\
        {count} of the {total} bytes sent: its program left unread all the input its daemon \
        holds for it"]

/-- **What `send` says of what it heard** of the daemon of the session `name`, of the `total`
bytes it sent: the bytes the daemon told it dropped (`dropped`), and, when it sent nothing, or not
all, or what it sent may or may not have reached the session, which, and why; nothing when the
daemon confirmed all it sent and dropped none; and that no session holds the name when no daemon
answers for it or its daemon says that its session ended, one line for both. -/
@[expose]
def says (name : String) (total : Nat) : Heard → List String
  | .confirmed count => dropped name count total
  | .unanswered => [s!"no answer from '{name}': nothing was sent"]
  | .cut count why => dropped name count total ++ [why]
  | .unconfirmed count why =>
    dropped name count total ++ [why ++ ": what was sent may or may not have reached it"]
  | .gone | .ended => [s!"no session '{name}'"]

end Linger.App.Send

namespace Linger.App.Connect

/-- **What a command says once the daemon of the session `name` took none of its connections**, its
queue of connections full for as long as a command connects again (`Session.connectWaitMs`), as the
queue of a daemon that takes no connection stays, stopped, stuck or holding as many clients as it
takes (`Session.maxClients`): that the daemon did not answer, and that nothing was done, since
the command sent it nothing, which it answers as a daemon that did not answer in time
(`Api.Found.late`). `send` says it as it says of any daemon that answered nothing in time
(`Send.says`), and `wait` looks again, as at a daemon that said nothing in time
(`Wait.Heard.silent`), until its deadline. -/
@[expose]
def says (name : String) : String :=
  s!"no answer from '{name}': its daemon took no connection, so nothing was done"

end Linger.App.Connect

namespace Linger.App.Capture

/-- One step of `capture` of a saved session, which a command takes when no daemon answers for
the name. -/
inductive Step where
  /-- Take both of the name's locks, as every offline reader does: one attempt each. -/
  | acquire
  /-- Read the bytes of the name's checkpoint file, or of its final screen when it has none. -/
  | load
  /-- Render what they decode to: the saved or final screen or history, or why there is none. -/
  | render
  /-- Let both locks go. -/
  | release
  /-- Write what it rendered: the session to standard output, or why there is none to standard
  error. -/
  | write
  deriving Repr, DecidableEq

/-- Whether a step can wait on a party outside linger, for as long as that party likes: a write
waits for whoever reads it, as a pager that is not reading or a pipe nobody reads makes it wait
for good. The other steps wait on no one outside linger: a lock is tried once, the checkpoint is
a file on the local disk, and rendering and letting go of the locks compute and close. -/
@[expose]
def Step.waitsOutside : Step → Bool
  | .write => true
  | .acquire | .load | .render | .release => false

/-- The steps of `plan` but those that take and let go of the name's locks, in order, each with
whether it runs holding them: from an `acquire` to the next `release`, given `held`, whether the
plan holds them when it begins. -/
@[expose]
def work : (plan : List Step) → (held : Bool) → List (Step × Bool)
  | [], _ => []
  | .acquire :: rest, _ => work rest true
  | .release :: rest, _ => work rest false
  | step :: rest, held => (step, held) :: work rest held

/-- What the shell does with a run of a plan's steps: run them holding the name's locks, taken
once before the first and let go after the last however they end, or run one step without them.
-/
inductive Phase where
  /-- Take both of the name's locks, run these steps in order, and let the locks go. -/
  | locked (steps : List Step)
  /-- Run this step holding no lock. -/
  | unlocked (step : Step)
  deriving Repr, DecidableEq

/-- The steps a phase runs, each with whether it runs holding the name's locks. -/
@[expose]
def Phase.work : Phase → List (Step × Bool)
  | .locked steps => steps.map (·, true)
  | .unlocked step => [(step, false)]

/-- **A capture holds the name's locks only to read**, given how the shell runs a plan's steps
(`phases`) and the plan: the shell holds the locks exactly where `work` says, whatever the steps;
and the plan loads, renders and writes, in that order, loads holding them, and takes no step
holding them that waits on a party outside linger. -/
@[expose, reducible]
def LocksToRead (phases : List Step → List Phase) (plan : List Step) : Prop :=
  (∀ steps, (phases steps).flatMap Phase.work = work steps false) ∧
    (work plan false).map Prod.fst = [.load, .render, .write] ∧
    (.load, true) ∈ work plan false ∧
    ∀ step, (step, true) ∈ work plan false → step.waitsOutside = false

/-- A file a capture of a saved session reads: the name's checkpoint, or, when it has none, the
final screen its program left when it ended by itself. -/
inductive File where
  /-- The name's checkpoint. -/
  | checkpoint
  /-- The name's final screen. -/
  | finalScreen
  deriving Repr, DecidableEq

/-- What a capture of a name no live session holds shows, of the terminals `V`: a terminal a file
saved, or why it shows none. -/
inductive Shown (V : Type) where
  /-- The terminal the file holds, to render: the saved session's, or its final screen's. -/
  | screen (vt : V)
  /-- None: the name has neither a checkpoint nor a final screen, so no session holds it. -/
  | missing
  /-- None: the file does not decode, and stays as it is for a kill to discard. -/
  | damaged (file : File)
  /-- None: a read of the file failed, as `why` says, which tells nothing of it, and the file
  stays as it is. -/
  | unread (file : File) (why : String)

/-- The words a command calls a file of a name's by. -/
@[expose]
def File.noun : File → String
  | .checkpoint => "checkpoint"
  | .finalScreen => "final screen"

end Linger.App.Capture

namespace Linger.App.Recovery

/-- **What a command says of a file of a name's it loads no session from**, its checkpoint or its
final screen, of the name, the file's path and what its read found, each saying that the file stays
as it is: of no file there, that no session holds the name; of a read that failed for any other
reason, that the file could not be read, in the system's words; of bytes whose header names a
format past the one this linger writes (`Session.Checkpoint.newer`), that a newer linger wrote
them, which reads them; and of any other bytes, that the file is damaged and does not decode. None
tells the person to discard the file, which may hold a session the linger that wrote it, or a read
that succeeds, resumes. -/
@[expose]
def says (file : Capture.File) (name path : String) : Os.Found ByteArray → String
  | .missing => s!"no session '{name}'"
  | .failed why =>
    s!"session '{name}': its {file.noun} {path} could not be read, so it stays as it is: {why}"
  | .found bytes =>
    match Session.Checkpoint.newer bytes.data.toList with
    | some format =>
      s!"session '{name}': its {file.noun} {path} was written by a newer linger, in format \
        {format}, which this one does not read, so it stays as it is; use that linger"
    | none =>
      s!"session '{name}': its {file.noun} {path} is damaged and does not decode, so it stays \
        as it is"

/-- **What a command answers and says of a name a read of the names directory tells nothing of**
(`Session.Names.Unread`), of the name, the state directory's path, which holds the names directory
`names` and each session's name record, and why, each saying which file and why: of an entry that
holds no session ID, that it holds none and stays as it is, answering that the command did not do
it, as of a checkpoint that does not decode; of an entry whose read failed, that it could not be
read and stays as it is, in the system's words; of a names directory that could not be listed, that
nothing changes, in the system's words; of a key's name record a newer linger wrote, that it did,
in a format this one does not read, which that linger reads, and that it stays as it is, answering
that the command did not do it, as of a checkpoint a newer linger wrote; of one that holds no name,
that it holds none and that a listing of every session writes it again with the name an entry
leads to the session by, or re-links the session and tells under which name, or removes the
session's files where it left no checkpoint or end record, answering that the command did not do
it; and of one whose read failed, that it could not be read and stays as it is, in the system's
words; each failed read answering that linger failed. None says that no session holds the name, or
tells the person to discard anything. -/
@[expose]
def unresolved (name state : String) : Session.Names.Unread → Os.Answer × String
  | .empty file =>
    (.notDone,
      s!"session '{name}': its names entry {state}/names/{file} holds no session ID, so it stays \
        as it is")
  | .failed file why =>
    (.failed,
      s!"session '{name}': its names entry {state}/names/{file} could not be read, so it stays as \
        it is: {why}")
  | .unlisted why =>
    (.failed,
      s!"session '{name}': the names directory {state}/names could not be listed, so nothing \
        changes: {why}")
  | .recordNewer id format =>
    (.notDone,
      s!"session '{name}': its name record {state}/{id}.name was written by a newer linger, in \
        format {format}, which this one does not read, so it stays as it is; use that linger")
  | .recordUndecodable id =>
    (.notDone,
      s!"session '{name}': its name record {state}/{id}.name holds no name; `linger ls` writes it \
        again with the name an entry leads to the session by, or re-links the session and tells \
        under which name, or removes the session's files where it left no checkpoint or end \
        record")
  | .recordFailed id why =>
    (.failed,
      s!"session '{name}': its name record {state}/{id}.name could not be read, so it stays as it \
        is: {why}")

end Linger.App.Recovery

namespace Linger.App.Handover

/-! ## Whether an attach hands the session's daemon over to the attaching binary -/

/-- What a daemon's `info` answer says that decides whether a command that must speak the session's
wire hands the daemon over: the handoff format it writes and its build number, each when it reports
it as a number. -/
structure Daemon where
  /-- The handoff format the daemon writes, which it reports as `handoff`. -/
  handoff : Option Nat
  /-- The daemon's build number, which it reports as `build`: the step of linger's history its
  binary was built at. A daemon an older linger started reports none. -/
  build : Option Nat
  deriving Repr, DecidableEq

/-- A daemon as the fields of its `info` answer describe it. -/
@[expose]
def Daemon.ofInfo (fields : List (String × String)) : Daemon :=
  { handoff := (fields.lookup "handoff").bind String.toNat?
    build := (fields.lookup "build").bind String.toNat? }

/-- Whether the daemon can hand its session to this version's binary: it writes a handoff format
this version reads. -/
@[expose]
def Daemon.hands (d : Daemon) : Bool := d.handoff.any (Session.Handoff.formats.contains ·)

/-- Whether the daemon's binary is older than build `b`: it reports a lower build number, or
none, as a daemon an older linger started does. -/
@[expose]
def Daemon.older (d : Daemon) (b : Nat) : Bool := d.build.all (· < b)

/-- What a command does with the session's daemon before it speaks to it. -/
inductive Plan where
  /-- Hand the daemon over to the command's binary, by the handoff `Wire.Msg.upgrade` asks for. -/
  | handOver
  /-- Take the session over from the daemon, which hands nothing over to the command's binary: a
  daemon of that binary takes the daemon's terminal, socket and locks, and ends it, its program
  going on (`Session.Takeover.next`). -/
  | takeOver
  /-- Leave the daemon as it is. -/
  | keep
  deriving Repr, DecidableEq

/-- The build of the session's daemon after a command by build `b` that planned `p` for the
daemon `d`, which `took` the handoff, or the takeover took the session, or not: `b` when the
command handed the daemon over and the daemon took it, or took the session over, the new daemon
being the command's binary, and `d`'s own otherwise, since a daemon that refuses a handoff serves
on as it was (`upgrade_continues`), and so does one a takeover gave up on. -/
@[expose]
def after (p : Plan) (took : Bool) (d : Daemon) (b : Nat) : Option Nat :=
  match p, took with
  | .handOver, true => some b
  | .takeOver, true => some b
  | _, _ => d.build

/-- How this linger reaches the daemon of a session, as the daemon's `info` answer tells, the
`reach` of the session's record: the daemon speaks this linger's wire level; it speaks an older
one, or reports none, and can hand its session to this linger, which a command that must speak the
wire asks it to first (`Api.Act.needsWire`); it speaks an older one, or reports none, and cannot;
or it speaks a newer one. -/
inductive Reach where
  /-- The daemon speaks this linger's wire level (`Session.Wire.protocol`). -/
  | this
  /-- It speaks an older level, or reports none, and can hand its session to this linger, being of
  an older build. -/
  | handover
  /-- It speaks an older level, or reports none, and cannot hand its session to this linger. -/
  | older
  /-- It speaks a newer level. -/
  | newer
  deriving Repr, DecidableEq

/-- **How this linger, of build `b`, reaches the daemon whose `info` answer gave `fields`**: by the
wire level the answer reports, `wire`, and, of an older level or none, by whether the daemon can
hand its session to this binary and is of an older build (`Daemon.hands`, `Daemon.older`). -/
@[expose]
def Reach.of (b : Nat) (fields : List (String × String)) : Reach :=
  let handing := (Daemon.ofInfo fields).hands && (Daemon.ofInfo fields).older b
  match (fields.lookup "wire").bind String.toNat? with
  | some level =>
    if level = Session.Wire.protocol then .this
    else if Session.Wire.protocol < level then .newer else if handing then .handover else .older
  | none => if handing then .handover else .older

/-- The word a session's record holds of how this linger reaches its daemon, under `reach`. -/
@[expose]
def Reach.word : Reach → String
  | .this => "this"
  | .handover => "handover"
  | .older => "older"
  | .newer => "newer"

/-- Why a command that must speak a session's wire refuses its daemon: it speaks this older level,
or reports none, or this newer one. -/
inductive Refusal where
  /-- The daemon speaks this older level, `none` when it reports none. -/
  | older (level : Option Nat)
  /-- The daemon speaks this newer level. -/
  | newer (level : Nat)
  deriving Repr, DecidableEq

/-- The refusal of the daemon whose `info` answer gave `fields`, of the level it reports, `wire`: a
newer one than this linger's, or else an older one, or none. -/
@[expose]
def Refusal.of (fields : List (String × String)) : Refusal :=
  match (fields.lookup "wire").bind String.toNat? with
  | some level => if Session.Wire.protocol < level then .newer level else .older (some level)
  | none => .older none

/-- **What a command says when it refuses the daemon of the session `name`** for its wire level,
whose `info` answer gave `fields`, on one line: which linger started the session, and at which
level (`Refusal.of`), that this one does not speak it, and what can be done, with that linger or
by ending the session, which `kill` does whatever its daemon's level. -/
@[expose]
def Refusal.says (name : String) (fields : List (String × String)) : String :=
  match Refusal.of fields with
  | .older (some level) =>
    s!"session '{name}' was started by an older linger (wire {level}), which this one does not \
      speak; use that linger, or end the session with `linger kill {name}`"
  | .older none =>
    s!"session '{name}' was started by an older linger (no wire level), which this one does not \
      speak; use that linger, or end the session with `linger kill {name}`"
  | .newer level =>
    s!"session '{name}' was started by a newer linger (wire {level}), which this one does not \
      speak; use that linger, or end the session with `linger kill {name}`"

/-! ## Whether a command runs the image of a daemon it cannot reach -/

/-- What a command that must speak a session's wire knows of the session once it can neither hand
its daemon over nor take the session over: how it reaches the daemon; whether the daemon proved
to be the session's; the words the person gave the command; the session's ID; and what the
command's environment and the system allow. -/
structure Stranded where
  /-- How this linger reaches the daemon (`Reach.of`). -/
  reach : Reach
  /-- Whether the daemon proved to be the session's: this user's process that called listen(2) on
  the session's socket, answered there and holds the socket, pinned by a pidfd; and of an older
  daemon also, as a takeover found before it stopped the daemon, its program's parent and the
  holder of the master of its program's terminal, neither stopped, traced nor ending
  (`Session.Takeover.order`). -/
  verified : Bool
  /-- The words the person gave the command after `linger`, `none` for a request of `serve` or of
  the Lean API. -/
  argv : Option (List String)
  /-- The session's ID. -/
  id : String
  /-- Whether an older linger reads the command's environment as another namespace than this one:
  as one that sets `XDG_RUNTIME_DIR` empty and no `LINGER_DIR`, which an older linger reads as the
  directory `/linger`, a relative XDG base directory, which an older linger takes as a directory
  where this one ignores it, or, with no `LINGER_DIR` and no absolute `XDG_STATE_HOME`, a `HOME`
  that is not an absolute path, below which, or below `/tmp` where it is unset or empty, an older
  linger keeps its state where this one keeps it in the account's home or nowhere
  (`Os.Env.stateOf`). -/
  misread : Bool
  /-- Whether the daemon's image is the command's own binary. -/
  self : Bool
  /-- Whether the system shows a process's image by `/proc`, as Linux does and macOS does not. -/
  images : Bool
  deriving Repr, DecidableEq

/-- Whether an older linger reads `name` as the name of a session: 1 to 80 ASCII letters, digits
or `-_.+`, not starting with `.`, and not with `-`, which it would read as an option. -/
@[expose]
def oldName (name : String) : Bool :=
  0 < name.length && name.length ≤ 80 &&
    name.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '+') &&
    name.toList.head? != some '.' &&
    name.toList.head? != some '-'

/-- **Whether every older linger reads the words `argv` as this one does, of the session with ID
`id`**: as a writable attach of it, with any command, an attach that makes a session only when
none holds the name in every linger; or as a send of one text to it, other than `-`, which an
older linger sent as it is; its ID a name an older linger reads as one (`oldName`). A read-only
attach, which an older linger read as a session named `--read-only`, a target after `--`, a send
of standard input, a send of more than one word, which an older linger joined and this one refuses
(`Input.text`), and a rename, which no older linger had, are read otherwise. -/
@[expose]
def sameAct (id : String) : List String → Bool
  | "attach" :: target :: _ => target == id && oldName id
  | ["send", target, text] => target == id && oldName id && text != "-"
  | _ => false

/-- **Whether a command runs the image of a session's daemon in its own place**, the words it was
given unchanged, once it can neither hand the daemon over nor take the session over (`Stranded`):
on a system that shows a process's image by `/proc`, of a daemon that proved to be the session's
and whose image is not the command's own binary, for a command line alone; of a newer daemon for
any words, which that image reads with the meaning this one does (`commands_minimal`); and of an
older one only for words every older linger reads as this one does (`sameAct`), and where it
reads the environment's directories as this one does. -/
@[expose]
def runsImage (s : Stranded) : Bool :=
  s.images && s.verified && !s.self &&
    match s.reach, s.argv with
    | .newer, some _ => true
    | .older, some argv => !s.misread && sameAct s.id argv
    | _, _ => false

end Linger.App.Handover

namespace Linger.App

/-! ## What linger's commands decide as a daemon answers them -/

/-- What linger's commands decide as the daemon of a name answers them, or as no daemon does, of the
terminals `V`: how long a held name is looked at, what `wait` and `kill` do after a look, what
`kill` says of it, what `ls NAME` does with what it found of a local name, what a name no daemon
answers for keeps and what `kill` discards of it, what a command does with a name no live session
holds and an attach with a saved session, whether an attach that found no session begins a daemon,
the steps of a capture of a saved session, the phases it runs them in and what it shows, what a
command does with the session's daemon before it speaks to it, how it reaches the daemon, what it
says when it refuses it and whether it runs the daemon's image in its place, what `send` answers and
says of what it heard, what a command answers and says once its daemon took none of its connections,
what an attach says of what it typed that its daemon did not take, and how long its commands wait
for a daemon. linger's is `Linger.App.client`. -/
structure Client.Policy (V : Type) where
  /-- How long a command looks at a name another process holds while no daemon answers on it:
  `wait`, which looks again after each look, and every command whose answer rests on the name's
  files, which it reads holding the name (`Wait.heldNameMs`). -/
  heldNameMs : Nat
  /-- What `wait` does after a look, given its deadline, when the looks before it first found the
  name held, the time and what the look heard (`Wait.decide`). -/
  wait : Option Nat → Option Nat → Nat → Wait.Heard → Wait.Next
  /-- What `kill` does after a look, given what the look heard (`Kill.decide`): it is given no
  time, so that no clock ends its wait for a session's program. -/
  kill : Kill.Heard → Kill.Next
  /-- What `kill` says of what a look heard, given the session's name (`Kill.says`). -/
  killSays : String → Kill.Heard → Option String
  /-- What `ls NAME` does with a local name, given the name and what it found of it
  (`Named.decide`). -/
  named : String → Named.Heard → Named.Next
  /-- What a name no daemon answers for keeps, given the bytes of its end record, `none` for no
  file, whether it has a checkpoint and a final screen, and whether the latest tmux-resurrect save
  has a pane of the name that no record of it hides (`Kept.of`). -/
  kept : Option (List UInt8) → Bool → Bool → Bool → Kept
  /-- What `kill` discards of a name no daemon answers for, given what it keeps
  (`Kill.discard`). -/
  discard : Kept → Kill.Discard
  /-- What a command does with a name no live session holds, given whether it may start a new
  session and what its read of the name's checkpoint found (`Recovery.decide`). -/
  recover : Bool → Os.Found ByteArray → Recovery (Session.Checkpoint.Ckpt V)
  /-- What an attach does with a saved session, given who attaches and the bytes of the name's end
  record, `none` for no record (`Recovery.visit`). -/
  visit : Visit.Viewer → Option (List UInt8) → List Visit.Step
  /-- Whether a writable attach whose look at a name found no session begins a daemon for it,
  given whether it began one at an earlier look (`Recovery.starts`). -/
  starts : Bool → Bool
  /-- The steps of `capture` of a saved session (`Capture.plan`). -/
  capture : List Capture.Step
  /-- The phases the shell runs a plan's steps in (`Capture.phases`). -/
  phases : List Capture.Step → List Capture.Phase
  /-- What a capture of a name no live session holds shows, given what its reads of the name's
  checkpoint and of its final screen found (`Capture.shows`). -/
  shows : Os.Found ByteArray → Os.Found ByteArray → Capture.Shown V
  /-- What a command says of a file of a name's, its checkpoint or its final screen, that it loads
  no session from, of the name, the file's path and what its read found (`Recovery.says`). -/
  unloaded : Capture.File → String → String → Os.Found ByteArray → String
  /-- What a command answers and says of a name a read of the names directory tells nothing of, of
  the name, the state directory's path and why (`Recovery.unresolved`). -/
  unresolved : String → String → Session.Names.Unread → Os.Answer × String
  /-- What a request's transition, by the binary of a build, does with the daemon whose `info`
  answer gave these fields before it speaks to it (`Handover.plan`). -/
  handover : Api.Act → Nat → List (String × String) → Handover.Plan
  /-- How this linger, of a build, reaches the daemon whose `info` answer gave these fields
  (`Handover.Reach.of`). -/
  reach : Nat → List (String × String) → Handover.Reach
  /-- What a command says when it refuses the daemon of the session of a name for its wire level,
  whose `info` answer gave these fields (`Handover.Refusal.says`). -/
  refusal : String → List (String × String) → String
  /-- Whether a command runs the image of a session's daemon in its own place once it can neither
  hand the daemon over nor take the session over (`Handover.runsImage`). -/
  runsImage : Handover.Stranded → Bool
  /-- What `send` answers of what it heard of its daemon (`Send.decide`). -/
  send : Send.Heard → Api.Found
  /-- What `send` says of what it heard of the daemon of the session of a name, of the bytes it
  sent (`Send.says`). -/
  sendSays : String → Nat → Send.Heard → List String
  /-- What a command answers once its session's daemon took none of its connections for as long
  as a command connects again (`Session.Start.Dial.late`). -/
  unconnected : Api.Found
  /-- What a command says then of the session of a name (`Connect.says`). -/
  unconnectedSays : String → String
  /-- What an attach says once it left holding bytes typed for the session of a name that its
  daemon did not take, of how many (`Attach.says`). -/
  unsentSays : String → Nat → String
  /-- How long, in milliseconds, `ls --summary` waits for the daemons it asks, all of them
  together, before it counts what they answered (`Patience.summaryMs`). -/
  summaryMs : Nat
  /-- The longest, in milliseconds, `start` and `resume` wait for their daemon's report before they
  say the daemon did not answer, which then starts nothing; past it, they wait on only while a
  daemon that took their request lives, until it reports or ends, at most `takenWaitMs` more
  (`Patience.startWaitMs`). -/
  startWaitMs : Nat
  /-- The longest, in milliseconds, an attach waits for the socket or the report of a daemon it
  spawned before it says the daemon did not answer, which then starts nothing; past it, it waits on
  only while a daemon that took its request lives, until that daemon reports, answers on the socket
  or ends, at most `takenWaitMs` more (`Patience.socketWaitCapMs`). -/
  socketWaitCapMs : Nat
  /-- How much longer, in milliseconds, than `startWaitMs` or `socketWaitCapMs` a command waits for
  a daemon that took its request to report, before it says that it cannot tell whether the program
  started (`Patience.takenWaitMs`). -/
  takenWaitMs : Nat
  /-- How long, in milliseconds, a command that hands its daemon over waits in silence for the
  daemon's answer, which comes once the daemon's image is replaced, and one that begins a daemon to
  take its session over waits for that daemon to serve the session or give up
  (`Patience.upgradeWaitMs`). -/
  upgradeWaitMs : Nat

end Linger.App
