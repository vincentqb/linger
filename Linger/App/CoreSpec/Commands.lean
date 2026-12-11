module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec

public section

/-! # What the command line is stated in

The executor a command line reaches and where each command line goes, the operations of the
session model and one row of the command table, an operation's one command, a record's fields,
what a command does with a name's saved session and what an attach to it does, the requests a
command line makes and what each can find, what `wait` hears on each look at a name and does
next, what `kill` hears on each look at a name once a daemon has taken its request and does
next, and the steps of `capture` of a saved session, which of them hold the name's locks and
which wait on a party outside linger, what such a capture shows, what a daemon's `info` answer
says that decides whether an attach hands the daemon over to the attaching binary, and what
linger's commands decide as a daemon answers them. What a command answers is the operating
system's vocabulary, `Linger.Os.Answer`, which the selector answers in too. -/

namespace Linger.App.Entry

/-- The executor that receives a command line: the interactive selector or the session CLI. -/
inductive Route where
  /-- `attach` without a target: open the selector, read-only on request. -/
  | selector (readOnly : Bool)
  /-- Every other command line, with its exact arguments; an empty one becomes `--help`. -/
  | session (args : List String)
  deriving BEq, Repr

/-- Where a command line goes: bare invocation explains the CLI, as `--help` does, `attach` alone
opens the selector, read-only on request, and every other command line reaches the session CLI
with its exact words. -/
@[expose]
def Route.of (args : List String) : Route :=
  if args = [] then .session ["--help"]
  else
    if args = ["attach"] then .selector false
    else if args = ["attach", "--read-only"] then .selector true else .session args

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
  /-- Carry live sessions over to this linger's image, their programs running on. -/
  | upgrade
  /-- Answer the operations above, one JSON-RPC 2.0 request each, on standard input and output,
  for a client that runs linger as a child with pipes (`Serve.methods`). -/
  | serve
  /-- Serve one session's screen to a pane on standard input and output as serve-table 1 frames,
  attached as `attach` attaches with no command, read-only on request, typing the pane's keys
  into the session and sizing it to the pane's size (`Serve.Table.Peer`). -/
  | serveTable
  deriving Repr, DecidableEq

/-- Every operation, once each, in the order of its constructors. -/
@[expose]
def Op.all : List Op :=
  [.attach, .list, .start, .resume, .send, .detach, .kill, .rename, .capture, .resize, .wait,
    .upgrade, .serve, .serveTable]

/-- The keys of a session's record an operation's command writes, of a session that exists: a
rename gives the session its new name, and no other command writes a field of its record, though
what one does may change what linger or the program reports there, as a detach changes who
watches the session. -/
@[expose]
def Op.writes : Op → List String
  | .rename => ["name"]
  | _ => []

/-- One row of the command table: the one command of an operation. -/
structure Command where
  /-- The word that names the command, its only spelling. -/
  word : String
  /-- The operation it performs. -/
  op : Op
  /-- The arguments it takes, as help and its usage error show them. -/
  args : String
  /-- What it does, in a few words. -/
  summary : String
  deriving Repr, DecidableEq

/-- The command table before commands were one to one with operations, a wrong part: each of a
command's spellings its own row, and `info` and `get` readers of what `ls` reports. Every
operation has a command in it, but some have several. -/
@[expose]
def aliased : List Command :=
  [("attach", .attach), ("a", .attach), ("ls", .list), ("list", .list), ("l", .list),
        ("start", .start), ("resume", .resume), ("send", .send), ("s", .send), ("detach", .detach),
        ("d", .detach), ("kill", .kill), ("k", .kill), ("info", .list), ("i", .list),
        ("capture", .capture), ("c", .capture), ("resize", .resize), ("wait", .wait), ("w", .wait),
        ("get", .list), ("g", .list), ("rename", .rename), ("upgrade", .upgrade)].map
    fun (word, op) => { word, op, args := "", summary := "" }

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

end Linger.App.Visit

namespace Linger.App.Api

/-- What `ls` reports. -/
inductive View where
  /-- The attention counts, `--summary`. -/
  | summary
  /-- The local sessions' names and directories as a tmux-resurrect save, `--resurrect`. -/
  | resurrect
  /-- Every local session, with the panes of the latest tmux-resurrect save no record names, and
  with `-r` the remote hosts' too: those named, `some []` for the remotes file's, `none` for
  none; as records with `--porcelain`. -/
  | every (porcelain : Bool) (hosts : Option (List String))
  /-- The named sessions, in the order named; as records with `--porcelain`. -/
  | named (porcelain : Bool) (names : List String)
  deriving Repr, DecidableEq

/-- What `send` delivers to a session's program. -/
inductive Input where
  /-- These words, joined by spaces, as one input. -/
  | text (words : List String)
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
  /-- `upgrade`: carry the live sessions named, or every local one when none is, over to this
  linger's image. -/
  | upgrade (targets : List String)
  /-- `serve`: answer the JSON-RPC requests standard input carries, one message a line, until it
  ends. -/
  | serve
  /-- `serve-table`: serve the target's screen to a pane on standard input and output as
  serve-table 1, read-only on request. -/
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
  | .upgrade _ => .upgrade
  | .serve => .serve
  | .serveTable .. => .serveTable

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
  /-- Run a saved session's program again, as `Start.resumePlan` decides. -/
  | resume
  /-- Deliver these bytes to the program, in the input frames `Wire.inputFrames` cuts, and then
  ask `Wire.Msg.info` on the same connection, whose `done` confirms them, as `Send.Heard` reads
  it. -/
  | deliver (bytes : List UInt8)
  /-- Deliver standard input's bytes as they arrive, in the same frames, each read's followed by
  `Wire.Msg.info` on the same connection, whose `done`s confirm them all once it ends. -/
  | pipe
  /-- Send each named session's daemon this one request, and answer from its reply. -/
  | ask (request : Session.Wire.Msg)
  /-- Give the session this name, as `Names.Rename.plan` decides and `Names.rename` moves it. -/
  | rename (new : String)
  /-- Ask each named session's daemon to replace its image with this linger's,
  `Wire.Msg.upgrade`. -/
  | upgrade
  /-- Read JSON-RPC requests from standard input until it ends, and take each one's transition as
  its method's command line would (`Serve.words`), answering on standard output. -/
  | serve
  deriving Repr, DecidableEq

/-- **What each request means**: the transition its operation takes; `serve-table`'s is that of an
attach with no command, whose terminal is the pane. -/
@[expose]
def Request.act : Request → Act
  | .attach readOnly _ command => .attach (if readOnly then .readOnly else .writable) command
  | .list view => .list view
  | .start _ program args => .start program args
  | .resume _ => .resume
  | .send _ (.text words) => .deliver (String.intercalate " " words).toUTF8.toList
  | .send _ .stdin => .pipe
  | .detach _ => .ask .detachAll
  | .kill _ => .ask .kill
  | .rename _ new => .rename new
  | .capture history _ => .ask (if history then .history else .screen)
  | .resize _ cols rows => .ask (.resize cols.toUInt32 rows.toUInt32)
  | .wait _ => .ask .wait
  | .upgrade _ => .upgrade
  | .serve => .serve
  | .serveTable readOnly _ => .attach (if readOnly then .readOnly else .writable) []

/-- A wrong part: a route on which `detach` takes `kill`'s transition, and every other request
its own. -/
@[expose]
def Request.crossed : Request → Act
  | .detach target => (Request.kill target).act
  | request => request.act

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
  /-- Its deadline passed first, or the daemon it began did not answer in time, so nothing
  started. -/
  | late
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
  | .unknown => .failed
  | .unstarted code => if code = 126 then .cannotRun else if code = 127 then .notFound else .failed
  | .ended ending => ending.answer
  | .status code => .program code
  | .heard answer => answer
  | .stopped signal => .stopped signal

/-- One thing a command says about its request as it goes, which the command line writes to
standard error and a Lean caller reads as it likes. -/
structure Said where
  /-- What it says. -/
  text : String
  /-- Whether it says it on a terminal it has just handed back, where it starts a line of its
  own. -/
  fresh : Bool := false
  deriving Repr, DecidableEq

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
  | op, .late => op == .start || op == .resume || op == .wait
  | op, .unstarted _ => op == .attach || op == .start || op == .resume || op == .serveTable
  | op, .ended _ => op == .attach || op == .wait || op == .serveTable
  | op, .stopped _ => op == .attach || op == .list

end Linger.App.Commands

namespace Linger.App

/-- **linger's command line**: where a command line goes, the command table, the command a word
names, a command's line in help, help's lines, the version line, the request a session command
line makes, the transition a request takes, the answer to what a command found, what the command
line writes for what a command says, the fields a session's record holds, each answer's exit
status and this binary's build. -/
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

end Linger.App

namespace Linger.App.Wait

/-- What one look at a name tells `wait`: its daemon's reply, or, with no daemon to answer, the
name's end record or that another process holds the name. -/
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
  /-- No daemon answered, and the name's end record says this, as `Record.answer` reads it:
  `none` when no session has taken the name. -/
  | recorded (answer : Option Linger.Session.Ending)
  /-- No daemon answered, and another process holds the name, as a daemon does while it starts
  or ends. -/
  | held
  deriving Repr, DecidableEq

/-- What `wait` does after a look: answer, or look again, keeping when it first found the name
held with no daemon answering, while it still finds it so. -/
inductive Next where
  /-- The wait is over, having found this. -/
  | answer (found : Api.Found)
  /-- Look again; `heldSince` is when the name was first found held, or `none` when it was not
  on this look. -/
  | again (heldSince : Option Nat)
  deriving Repr, DecidableEq

/-- The answer a wait gives after a look, if it is over. -/
@[expose]
def Next.told : Next → Option Os.Answer
  | .answer found => some found.answer
  | .again _ => none

end Linger.App.Wait

namespace Linger.App.Kill

/-- What one look at a name tells `kill` once the daemon it asked to end the session has taken the
request: who holds the name now. A daemon gives its name up only once its session has ended, and
another session can take the name only after that, so a name no process holds, or one a newer
session holds, means that the session `kill` asked to end has ended. -/
inductive Heard where
  /-- No process holds the name: the session `kill` asked to end gave it up. -/
  | free
  /-- The daemon `kill` asked still answers for the name as itself: its session has not ended. -/
  | asked
  /-- A daemon answers for the name that is not the one `kill` asked: a newer session took the
  name, after the session `kill` asked to end gave it up. -/
  | newer
  /-- A process holds the name that `kill` cannot tell from the daemon it asked: no daemon answers
  for the name, as while that daemon removes its socket and exits, while a newer one starts or
  while a reader holds the name, or `kill` could not learn which daemon it asked. -/
  | held
  deriving Repr, DecidableEq

/-- What `kill` does after a look: answer, or look again. -/
inductive Next where
  /-- The kill is over, having found this. -/
  | answer (found : Api.Found)
  /-- Look again. -/
  | again
  deriving Repr, DecidableEq

/-- The answer a kill gives after a look, if it is over. -/
@[expose]
def Next.told : Next → Option Os.Answer
  | .answer found => some found.answer
  | .again => none

/-- The rule before the one `kill` follows, a wrong part, with its patience `patience`: only a name
no process holds was an ending, so a newer session that took the name read as the session not
ended, and so did a process `kill` cannot tell from the daemon it asked, once `patience` had
passed since the daemon took the request at `taken`. -/
@[expose]
def byLock (patience taken now : Nat) : Heard → Next
  | .free => .answer .done
  | _ => if taken + patience ≤ now then .answer .refused else .again

end Linger.App.Kill

namespace Linger.App.Send

/-- What `send` heard once it wrote its frames, and the `Wire.Msg.info` request after them, on one
connection to the session's daemon. The daemon steps a connection's messages in the order they
came, as its framer releases them (`Framer.run_stream`), and answers an `info` with the session's
fields and then `done`, so a `done` after the frames says that the daemon stepped every one of
them: it handed their bytes to the session's terminal, or dropped a frame whole that came while
its program left the 4 MiB the daemon holds for it unread (`queue_exact`). -/
inductive Heard where
  /-- The daemon answered the `info` with `done`. -/
  | confirmed
  /-- The daemon refused, the session ended, or the connection was lost or its framing broke,
  before `done` came. -/
  | broken
  /-- Nothing came within the reply budget: the daemon took none of what `send` wrote, or did not
  answer the `info`, for that long, so what `send` wrote may or may not have reached the
  session. -/
  | silent
  deriving Repr, DecidableEq

end Linger.App.Send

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

end Linger.App.Capture

namespace Linger.App.Handover

/-! ## Whether an attach hands the session's daemon over to the attaching binary -/

/-- What a daemon's `info` answer says that decides whether an attach hands the daemon over: the
handoff format it writes and its build number, each when it reports it as a number. -/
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

/-- What an attach does with the session's daemon before it attaches. -/
inductive Plan where
  /-- Hand the daemon over to the attaching binary, by the handoff `linger upgrade` asks for. -/
  | handOver
  /-- Leave the daemon as it is. -/
  | keep
  deriving Repr, DecidableEq

/-- The build of the session's daemon after an attach by build `b` that planned `p` for the
daemon `d`, which `took` the handoff or not: `b` when the attach handed the daemon over and the
daemon took it, the new image being the attaching binary, and `d`'s own otherwise, since a
daemon that refuses a handoff serves on as it was (`upgrade_continues`). -/
@[expose]
def after (p : Plan) (took : Bool) (d : Daemon) (b : Nat) : Option Nat :=
  match p, took with
  | .handOver, true => some b
  | _, _ => d.build

/-- A wrong plan, which a kill names: hand over every daemon that can hand its session to this
binary, whatever its build, so an attach would hand a daemon over to an equal or a lower build. -/
@[expose]
def anyBuild (mode : Session.Mode) (_ : Nat) (fields : List (String × String)) : Plan :=
  if mode = .writable ∧ (Daemon.ofInfo fields).hands = true then .handOver else .keep

/-- A wrong plan, which a kill names: hand an older daemon over on a read-only attach too. -/
@[expose]
def anyMode (_ : Session.Mode) (b : Nat) (fields : List (String × String)) : Plan :=
  if (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then .handOver
  else .keep

end Linger.App.Handover

namespace Linger.App

/-! ## What linger's commands decide as a daemon answers them -/

/-- What linger's commands decide as the daemon of a name answers them, or as no daemon does, of
the terminals `V`: how long a held name is looked at, what `wait` and `kill` do after a look, what
a command does with a name no live session holds and an attach with a saved session, the steps of
a capture of a saved session, the phases it runs them in and what it shows, what an attach
does with the session's daemon, what `send` answers of what it heard, and how long its commands
wait for a daemon. linger's is `Linger.App.client`. -/
structure Client.Policy (V : Type) where
  /-- How long a command looks at a name another process holds while no daemon answers on it:
  `wait` and `kill`, which look again after each look, and every command whose answer rests on the
  name's files, which it reads holding the name (`Wait.heldNameMs`). -/
  heldNameMs : Nat
  /-- What `wait` does after a look, given its deadline, when the looks before it first found the
  name held, the time and what the look heard (`Wait.decide`). -/
  wait : Option Nat → Option Nat → Nat → Wait.Heard → Wait.Next
  /-- What `kill` does after a look, given when the daemon it asked took the request, the time and
  what the look heard (`Kill.decide`). -/
  kill : Nat → Nat → Kill.Heard → Kill.Next
  /-- What a command does with a name no live session holds, given whether it may start a new
  session and the bytes of the name's checkpoint, `none` for no file (`Recovery.decide`). -/
  recover : Bool → Option ByteArray → Recovery (Session.Checkpoint.Ckpt V)
  /-- What an attach does with a saved session, given whether it is read-only and the bytes of the
  name's end record, `none` for no record (`Recovery.visit`). -/
  visit : Bool → Option (List UInt8) → List Visit.Step
  /-- The steps of `capture` of a saved session (`Capture.plan`). -/
  capture : List Capture.Step
  /-- The phases the shell runs a plan's steps in (`Capture.phases`). -/
  phases : List Capture.Step → List Capture.Phase
  /-- What a capture of a name no live session holds shows, given the bytes it read of the name's
  checkpoint and of its final screen (`Capture.shows`). -/
  shows : Option ByteArray → Option ByteArray → Capture.Shown V
  /-- What an attach in a mode, by the binary of a build, does with the daemon whose `info`
  answer gave these fields (`Handover.plan`). -/
  handover : Session.Mode → Nat → List (String × String) → Handover.Plan
  /-- What `send` answers once it heard what it heard of its daemon, after it wrote its frames and
  the `info` after them (`Send.decide`). -/
  send : Send.Heard → Api.Found
  /-- How long, in milliseconds, `ls --summary` waits for the daemons it asks, all of them
  together, before it counts what they answered (`Patience.summaryMs`). -/
  summaryMs : Nat
  /-- How long, in milliseconds, `start` waits for its daemon's report before it says the daemon
  did not report (`Patience.startWaitMs`). -/
  startWaitMs : Nat
  /-- The longest, in milliseconds, a command waits for the socket of a daemon it spawned while
  that daemon lives (`Patience.socketWaitCapMs`). -/
  socketWaitCapMs : Nat
  /-- How long, in milliseconds, `upgrade`, and an attach that hands its daemon over, wait in
  silence for the daemon's answer (`Patience.upgradeWaitMs`). -/
  upgradeWaitMs : Nat

/-- A wrong client: one whose `wait` answers that it could not find out, whatever a look heard. -/
@[expose]
def Client.waitFails {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with wait := fun _ _ _ _ => .answer .unknown }

/-- A wrong client: one that looks at a held name only for `drainMs`, an ending daemon's drain,
and not for its program's stop too, and declares that patience: its `wait` gives up on a name
held `drainMs` from the look that first found it so, its `kill` on a daemon that still answers as
itself, or a process it cannot tell from it, `drainMs` after the daemon took its request, and both
otherwise decide as `K`'s do, so that it is consistent with itself. -/
@[expose]
def Client.drainOnly {V : Type} (K : Client.Policy V) (drainMs : Nat) : Client.Policy V :=
  { K with
    heldNameMs := drainMs
    wait := fun deadline heldSince now heard =>
      match heard, heldSince with
      | .held, some since =>
        if since + drainMs ≤ now then .answer .unknown else K.wait deadline heldSince now .held
      | heard, _ => K.wait deadline heldSince now heard
    kill := fun taken now heard =>
      match heard with
      | .asked => if taken + drainMs ≤ now then .answer .refused else K.kill taken now .asked
      | .held => if taken + drainMs ≤ now then .answer .unknown else K.kill taken now .held
      | heard => K.kill taken now heard }

/-- A wrong client: `K`, declaring a patience, `patienceMs`, that its `wait` and its `kill` do not
read. -/
@[expose]
def Client.unreadPatience {V : Type} (K : Client.Policy V) (patienceMs : Nat) : Client.Policy V :=
  { K with heldNameMs := patienceMs }

/-- A wrong client: one whose `wait` looks again at a name whose end record says that a signal
stopped its daemon, which saved the session, as a wait for its program's own end would, so that it
waits for a resume nobody may make, where linger's answers that the session was saved, and by which
signal; it otherwise decides as `K`'s does. The headline that what linger says of an ending is what
happened rejects it. -/
@[expose]
def Client.waitsOnSaved {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .recorded (some (.saved _)) => .again none
      | heard => K.wait deadline heldSince now heard }

/-- A wrong client: one whose `wait` counts a held name's time from its latest look, not from the
first that found it held, so that a name held across looks closer together than `K.heldNameMs`
never fails, and the wait goes on until its deadline, or for ever; it otherwise decides as `K`'s
does. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.restartsHold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match K.wait deadline heldSince now heard with
      | .again (some _) => .again (some now)
      | next => next }

/-- A wrong client: one whose `kill` follows the rule before linger's (`Kill.byLock`), with its own
patience. -/
@[expose]
def Client.byLock {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kill := Kill.byLock K.heldNameMs }

/-- A wrong client: one whose `kill` answers that it timed out, as `timeout` does, of a look that
hears `stuck` once `K.heldNameMs` has passed since the daemon it asked took its request, where
linger's answers that the session did not end, when `stuck` is that daemon, or that it could not
find out, when it is a process it cannot tell from that daemon; it otherwise decides as `K`'s does.
The headline that what linger says of an ending is what happened rejects it, for `.asked` and for
`.held`. -/
@[expose]
def Client.killsLate {V : Type} (K : Client.Policy V) (stuck : Kill.Heard) : Client.Policy V :=
  { K with
    kill := fun taken now heard =>
      if heard = stuck ∧ taken + K.heldNameMs ≤ now then .answer .late else K.kill taken now heard }

/-- A wrong client: one whose `kill` looks at the name once: where `K`'s looks again, it answers
that it timed out, as `timeout` does, so that a session still ending reads as a kill that ran out
of time. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.looksOnce {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kill := fun taken now heard =>
      match K.kill taken now heard with
      | .again => .answer .late
      | next => next }

/-- A wrong client: one whose attach resumes a saved session, or shows it when read-only, whatever
its end record says, so that an ended session's record is never told or discarded. -/
@[expose]
def Client.alwaysResumes {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with visit := fun readOnly _ => if readOnly then [.show] else [.resume] }

/-- A wrong client: one whose attach reads a saved session, whose end record says that a signal
stopped its daemon, which saved the session, as one whose program that signal killed: it tells
that ending and discards the session, which a resume would run again. The headline that what
linger says of an ending is what happened rejects it. -/
@[expose]
def Client.savedAsKilled {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match store.readRecord record with
      | some (.saved signal) => [.show, .tell (.signaled signal), .discard]
      | _ => K.visit readOnly record }

/-- A wrong client: one whose attach reads a name's end record as `wait` reads it
(`store.readRecord`): it tells and discards a session whose record reads as its program's end, as
linger's store reads the record of a session whose daemon died while its program ran, which a
resume would run again from its last save. The headline that what linger says of an ending is
what happened rejects it. -/
@[expose]
def Client.visitsAsWaits {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match store.readRecord record with
      | some (.program outcome) => [.show, .tell outcome, .discard]
      | _ => if readOnly then [.show] else [.resume] }

/-- A wrong client: one whose attach takes a saved session whose name has no end record for one
that ended in a way linger did not see: it tells that ending and discards the session, which a
resume would run again. The headline that what linger says of an ending is what happened rejects
it. -/
@[expose]
def Client.missingEnded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match record with
      | none => [.show, .tell .unknown, .discard]
      | some bytes => K.visit readOnly (some bytes) }

/-- A wrong client: one that runs every step of a plan in one hold of the name's locks. -/
@[expose]
def Client.heldThrough {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with phases := fun steps => [.locked steps] }

/-- A wrong client: one whose capture writes what it rendered before it lets the locks go. -/
@[expose]
def Client.writesInside {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .write, .release] }

/-- A wrong client: one whose capture loads and renders under the locks and lets them go, but never
writes what it rendered, so that it prints nothing. -/
@[expose]
def Client.writesNothing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .release] }

/-- A wrong client: one whose capture reads the checkpoint holding none of the name's locks, as a
reader that trusted the atomic rename would, while a resume or a kill of the name may be under
way. -/
@[expose]
def Client.readsUnlocked {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.load, .render, .write] }

/-- A wrong client: one whose attach keeps every daemon as it is. -/
@[expose]
def Client.keeps {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := fun _ _ _ => .keep }

/-- A wrong client: one whose attach hands a daemon over whatever its build
(`Handover.anyBuild`). -/
@[expose]
def Client.anyBuild {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.anyBuild }

/-- A wrong client: one whose read-only attach hands an older daemon over too
(`Handover.anyMode`). -/
@[expose]
def Client.anyMode {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.anyMode }

/-- A wrong client: one that takes a checkpoint that does not load, as `store` reads it, for no
checkpoint, and so starts a new session over it when it may. -/
@[expose]
def Client.damagedAsMissing {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    recover := fun create file =>
      ((file.bind store.load).map Recovery.resume).getD
        (if create then .fresh else .refuse .notFound) }

/-- A wrong client: one whose capture shows a final screen before the checkpoint it read. -/
@[expose]
def Client.finalFirst {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with shows := fun saved final => K.shows (final.or saved) none }

/-- A wrong client: one whose capture reads only a checkpoint, never a final screen. -/
@[expose]
def Client.checkpointOnly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with shows := fun saved _ => K.shows saved none }

/-- A wrong client: one that starts a new session over every name no live session holds, whatever
its checkpoint holds. -/
@[expose]
def Client.alwaysFresh {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with recover := fun _ _ => .fresh }

/-- A wrong client: one whose `send` answers done once it wrote its frames, whatever its daemon
answered, as `send` did before it asked for the `info` after them. -/
@[expose]
def Client.unconfirmed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with send := fun _ => .done }

/-- A wrong client: `K`, but `ls --summary` waits a quarter of a second for the daemons it asks,
as it did, and counts nothing of one a loaded host made later. The headline that no verdict rests
on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.summarizesBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with summaryMs := 250 }

/-- A wrong client: `K`, but `start` waits a second for its daemon's report. The headline that no
verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.startsBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with startWaitMs := 1000 }

/-- A wrong client: `K`, but a command waits at most a second for the socket of a daemon it
spawned. The headline that no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.listensBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with socketWaitCapMs := 1000 }

/-- A wrong client: `K`, but `upgrade` waits a second for its daemon's answer. The headline that no
verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.upgradesBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with upgradeWaitMs := 1000 }

/-- A wrong client: `K`, but a command looks for a second at a name another process holds, as an
offline reader holds it while it reads, before it answers that the name is held. The headline that
no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.looksBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := 1000 }

end Linger.App
