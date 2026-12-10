module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Display.CoreSpec
public import Linger.Import.CoreSpec
public import Linger.Selector.CoreSpec
public import ExactJSON.Value
public import ExactJSONRPC.Spec

public section

/-! # What command-line headlines are stated in

The executor a command line reaches and where each command line goes, the operations of the
session model and one row of the command table, an operation's one command, what a command
does with a name's saved session and what an attach to it does, what `wait` hears on each look
at a name and does next, what `kill` hears on each look at a name once a daemon has taken its
request and does next, and the steps of `capture` of a saved session, which of them hold the
name's locks and which wait on a party outside linger, what such a capture shows, what a resume
restores and what a crash costs a session, where a session's fields come from and what a status
declares, what a daemon's `info` answer says that decides whether an attach hands the daemon
over to the attaching binary, and what an upgrade carries over. What a command
answers is the operating system's vocabulary, `Linger.Os.Answer`, which the selector answers in
too. It also states what every exit status and variable linger reads means, and that what linger
writes to a terminal is clean text. -/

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

/-- A wrong table: today's before names said what a session is, the name and the description
both the user's, and both what the user calls the session. The headline that each owner's fields
have one role each is shown to reject it. -/
@[expose]
def namedTwice : List Field :=
  [{ key := "name", kind := .human, owner := .user .rename,
     role := "what the user calls the session" },
    { key := "description", kind := .human, owner := .user .rename,
      role := "what the user calls the session" }]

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
  /-- Deliver these bytes to the program, in the input frames `Wire.inputFrames` cuts, which no
  reply answers. -/
  | deliver (bytes : List UInt8)
  /-- Deliver standard input's bytes as they arrive, in the same frames. -/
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
a capture of a saved session, the phases it runs them in and what it shows, and what an attach
does with the session's daemon. linger's is `Linger.App.client`. -/
structure Client.Policy (V : Type) where
  /-- How long `wait` and `kill` look at a name another process holds while no daemon answers on
  it (`Wait.heldNameMs`). -/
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

/-- A wrong client: one whose `wait` answers that it could not find out, whatever a look heard. -/
@[expose]
def Client.waitFails {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with wait := fun _ _ _ _ => .answer .unknown }

/-- A wrong client: one that looks at a held name only for `drainMs`, an ending daemon's drain,
and not for its program's stop too. -/
@[expose]
def Client.drainOnly {V : Type} (K : Client.Policy V) (drainMs : Nat) : Client.Policy V :=
  { K with heldNameMs := drainMs }

/-- A wrong client: one whose `kill` follows the rule before linger's (`Kill.byLock`), with its own
patience. -/
@[expose]
def Client.byLock {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kill := Kill.byLock K.heldNameMs }

/-- A wrong client: one whose attach resumes a saved session, or shows it when read-only, whatever
its end record says, so that an ended session's record is never told or discarded. -/
@[expose]
def Client.alwaysResumes {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with visit := fun readOnly _ => if readOnly then [.show] else [.resume] }

/-- A wrong client: one that runs every step of a plan in one hold of the name's locks. -/
@[expose]
def Client.heldThrough {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with phases := fun steps => [.locked steps] }

/-- A wrong client: one whose capture writes what it rendered before it lets the locks go. -/
@[expose]
def Client.writesInside {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .write, .release] }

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

end Linger.App

namespace Linger.App.Serve

open ExactJSON (Value ToValue FromValue toValue)

/-- The value of a base64 digit, in RFC 4648's alphabet: `A`–`Z`, `a`–`z`, `0`–`9`, `+` and `/`. -/
@[expose]
def Base64.digit (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else
    if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else
      if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
      else if c = '+' then some 62 else if c = '/' then some 63 else none

/-- The bytes padded base64 text encodes (RFC 4648, section 4): three bytes for each four digits,
and two or one for a last group padded with one or two `=`; none for any other text. -/
@[expose]
def Base64.decode : List Char → Option (List UInt8)
  | [] => some []
  | [a, b, '=', '='] => do
    let w ← digit a
    let x ← digit b
    pure [UInt8.ofNat (w * 4 + x / 16)]
  | [a, b, c, '='] => do
    let w ← digit a
    let x ← digit b
    let y ← digit c
    pure [UInt8.ofNat (w * 4 + x / 16), UInt8.ofNat (x % 16 * 16 + y / 4)]
  | a :: b :: c :: d :: rest => do
    let w ← digit a
    let x ← digit b
    let y ← digit c
    let z ← digit d
    let tail ← decode rest
    pure
        (UInt8.ofNat (w * 4 + x / 16) ::
          UInt8.ofNat (x % 16 * 16 + y / 4) :: UInt8.ofNat (y % 4 * 64 + z) :: tail)
  | _ => none

/-- The name an answer goes by, beside its code: its constructor's. -/
@[expose]
def answerName : Os.Answer → String
  | .done => "done"
  | .notDone => "notDone"
  | .usage => "usage"
  | .timedOut => "timedOut"
  | .failed => "failed"
  | .cannotRun => "cannotRun"
  | .notFound => "notFound"
  | .cancelled => "cancelled"
  | .stopped _ => "stopped"
  | .saved _ => "saved"
  | .program _ => "program"

/-- The shape of what a method answers, one of the four leanvim states its peers in (2026-11-22),
each what a reader can rely on whatever else a peer sends; the fourth, a life, is what methods
name: a session (`Life`). -/
inductive Shape where
  /-- An ask: one request, answered once, by its id. -/
  | ask
  /-- A table: a subscription, named by the id of the request that opened it, whose updates
  replace the record at a key, so that only the latest counts and a reader that sees only the
  last update loses nothing (`View.apply`). -/
  | table
  /-- A log: a subscription whose updates append, of which a reader keeps a bounded tail and a
  count of what it dropped (`Log`). -/
  | log
  deriving Repr, DecidableEq

/-- A life: a start, then an ending, after which asks of it fail and subscriptions to it close. A
session is one: `session/start`, or `session/resume` of a saved one, starts it, and
`session/wait` answers how it ended; after that `session/send`, `session/resize` and
`session/detach` refuse it, and the sessions table keeps its record, which says how it ended,
until `session/kill` discards it and its key goes. -/
inductive Life (ε : Type) where
  /-- Started, and not ended. -/
  | live
  /-- Ended, this way. -/
  | ended (ending : ε)

/-- The methods `serve` answers as operations, each with the operation whose request it is, the
word of that operation's command and its shape: every one is an ask but `sessions/subscribe`, a
table of the sessions' records, keyed by name, the watches of a session's terminal, which
attach to it read-only as `attach --read-only` does: `session/screen`, a table of its screen's
lines, keyed by number, with its cursor and title, and `session/history`, a log of the lines that
leave the top of its screen, and `session/attach`, which attaches to it as `attach` does, a log of
the bytes its daemon sends an attach client, and `session/table`, which attaches to it as `attach`
does with no command, a table of its screen as serve-table 1's frames (`Table.Frame`). -/
@[expose]
def methods : List (String × Commands.Op × String × Shape) :=
  [("sessions/list", .list, "ls", .ask), ("sessions/subscribe", .list, "ls", .table),
    ("session/screen", .attach, "attach", .table), ("session/history", .attach, "attach", .log),
    ("session/attach", .attach, "attach", .log), ("session/table", .attach, "attach", .table),
    ("session/start", .start, "start", .ask), ("session/resume", .resume, "resume", .ask),
    ("session/send", .send, "send", .ask), ("session/detach", .detach, "detach", .ask),
    ("session/kill", .kill, "kill", .ask), ("session/rename", .rename, "rename", .ask),
    ("session/capture", .capture, "capture", .ask), ("session/resize", .resize, "resize", .ask),
    ("session/wait", .wait, "wait", .ask), ("session/upgrade", .upgrade, "upgrade", .ask)]

/-! ## JSON

Every value `serve` writes or reads is ExactJSON's (`Value`): it reads any JSON text, nested at
most `Listing.depth` deep (`Value.read`), and writes the canonical text (`Value.render`). A
method's params, a result, a session's record and each update are typed values, whose JSON is the
object of their members by increasing key, each of its type, an optional member left out when
absent, as ExactJSON's derived codecs write them; this section states each such object. -/

/-- The member `key` of an object, the first under it, and none of any other value. -/
@[expose]
def member? (key : String) : Value → Option Value
  | .table members => members.toList.lookup key
  | _ => none

/-- Strings as a JSON array. -/
@[expose]
def strings (texts : List String) : Value := .array (texts.map Value.string).toArray

/-- A member `key` that is present with this value, and none when it is absent: an optional member
as JSON writes it. -/
@[expose]
def optional {α : Type} (key : String) (json : α → Value) (o : Option α) : List (String × Value) :=
  (o.map fun a => (key, json a)).toList

/-- The protocol version `serve` speaks, which `linger --version` names as `serve`'s
(`Commands.versionLine`). -/
@[expose]
def protocolVersion : String := "1"

/-- The protocol versions `serve` speaks: its one, `protocolVersion`. -/
@[expose]
def versions : List String := [protocolVersion]

/-- A request's id, as JSON-RPC 2.0 has it (`RPC.RequestId`): a string, a number, an integer or a
decimal of the value the request gave, however it spelled it, or null. A subscription is named by
the id of the request that opened it. -/
abbrev Id : Type := ExactJSON.RPC.RequestId

/-! ## A method's params

Each method `serve` answers is one constructor of `Method`, named by the method, whose named
arguments are its params, so that ExactJSON's codec of `Method` reads a call, `{method: params}`,
as JSON-RPC's `call` reads it: the members of a method's params by name, each of its type, an
optional one left out when absent, and no other member seen. Each method `methods` lists is a
command's request (`Call`), with its own typed params, which the method's are. -/

/-- The params of a method that takes none: `{}`. -/
structure NoParams where
  deriving DecidableEq, Repr

/-- The params of a method that names a session: its name. -/
structure Named where
  /-- The session's name. -/
  name : String
  deriving DecidableEq, Repr

/-- `sessions/list`'s params: the names it lists, every session when none. -/
structure Listed where
  /-- The names, in order. -/
  names? : Option (List String)
  deriving DecidableEq, Repr

/-- `session/attach`'s params: the session, the command a new session under the name runs, the
shell when none, and whether the attach is read-only. -/
structure Attaching where
  /-- The command's words. -/
  command? : Option (List String)
  /-- The session's name. -/
  name : String
  /-- Whether the attach is read-only. -/
  readOnly? : Option Bool
  deriving DecidableEq, Repr

/-- `session/table`'s params: the session, and whether the table's attach is read-only. -/
structure Tabling where
  /-- The session's name. -/
  name : String
  /-- Whether the attach is read-only. -/
  readOnly? : Option Bool
  deriving DecidableEq, Repr

/-- `session/start`'s params: the session's name, its program and the program's arguments. -/
structure Starting where
  /-- The program's arguments. -/
  args? : Option (List String)
  /-- The session's name. -/
  name : String
  /-- The program. -/
  program : String
  deriving DecidableEq, Repr

/-- `session/send`'s params: the bytes in base64, and the session. -/
structure Sending where
  /-- The bytes, in base64. -/
  data : String
  /-- The session's name. -/
  name : String
  deriving DecidableEq, Repr

/-- `session/rename`'s params: the session's name, and its new one. -/
structure Renaming where
  /-- The session's name. -/
  name : String
  /-- Its new name. -/
  new : String
  deriving DecidableEq, Repr

/-- `session/capture`'s params: whether with the history, and the session. -/
structure Capturing where
  /-- Whether the capture holds the history. -/
  history? : Option Bool
  /-- The session's name. -/
  name : String
  deriving DecidableEq, Repr

/-- `session/resize`'s params of a session by name: its columns, its name and its rows. -/
structure Resizing where
  /-- The columns. -/
  cols : Nat
  /-- The session's name. -/
  name : String
  /-- The rows. -/
  rows : Nat
  deriving DecidableEq, Repr

/-- The params that name a subscription: `sessions/unsubscribe`'s, and `session/detach`'s of an
attach. -/
structure Subscription where
  /-- The id of the request that opened the subscription. -/
  subscription : Id
  deriving DecidableEq, Repr

/-- `session/input`'s params: the keys in base64, and the attach they go to. -/
structure Keys where
  /-- The keys, in base64. -/
  data : String
  /-- The attach, by the id of the request that opened it. -/
  subscription : Id
  deriving DecidableEq, Repr

/-- `session/resize`'s params of an attach: its terminal's columns and rows, and the attach. -/
structure Sized where
  /-- The columns. -/
  cols : Nat
  /-- The rows. -/
  rows : Nat
  /-- The attach, by the id of the request that opened it. -/
  subscription : Id
  deriving DecidableEq, Repr

/-- Who a client is: its name, and its version when it gives one. -/
structure Info where
  /-- The name. -/
  name : String
  /-- The version. -/
  version? : Option String
  deriving DecidableEq, Repr

/-- `initialize`'s params: what the client can do, none of which `serve` reads, who it is, whose
name a session it starts records as its starter, and the protocol version it speaks. -/
structure Initialize where
  /-- What the client can do: `{}`. -/
  capabilities? : Option NoParams
  /-- Who the client is. -/
  clientInfo : Info
  /-- The protocol version the client speaks. -/
  protocolVersion : String
  deriving DecidableEq, Repr

/-- The most bytes a client's name takes in UTF-8. -/
@[expose]
def clientNameBytes : Nat := 255

/-- **A name a client of `serve` may give**: clean text, each of its characters one a terminal
prints (`Display.Printable`), so that a record shows it as the client gave it (`records_clean`),
of at most `clientNameBytes` bytes. -/
@[expose]
def ClientName (name : String) : Prop :=
  name.toUTF8.size ≤ clientNameBytes ∧ ∀ c ∈ name.toList, Display.Printable c

/-- Why `initialize` refuses a client's name that is no `ClientName`. -/
@[expose]
def unclean : String :=
  "the client's name must be clean text: no control character, and at most 255 bytes"

/-- `{}`. -/
@[expose]
def NoParams.json (_ : NoParams) : Value := .table #[]

/-- A name as params: `{"name"}`. -/
@[expose]
def Named.json (p : Named) : Value := .table #[("name", .string p.name)]

/-- `sessions/list`'s params as JSON. -/
@[expose]
def Listed.json (p : Listed) : Value := .table (optional "names" strings p.names?).toArray

/-- `session/attach`'s params as JSON. -/
@[expose]
def Attaching.json (p : Attaching) : Value :=
  .table
    (optional "command" strings p.command? ++ [("name", Value.string p.name)] ++
        optional "readOnly" Value.boolean p.readOnly?).toArray

/-- `session/table`'s params as JSON. -/
@[expose]
def Tabling.json (p : Tabling) : Value :=
  .table ([("name", Value.string p.name)] ++ optional "readOnly" Value.boolean p.readOnly?).toArray

/-- `session/start`'s params as JSON. -/
@[expose]
def Starting.json (p : Starting) : Value :=
  .table
    (optional "args" strings p.args? ++
        [("name", Value.string p.name), ("program", Value.string p.program)]).toArray

/-- `session/send`'s params as JSON. -/
@[expose]
def Sending.json (p : Sending) : Value :=
  .table #[("data", .string p.data), ("name", .string p.name)]

/-- `session/rename`'s params as JSON. -/
@[expose]
def Renaming.json (p : Renaming) : Value :=
  .table #[("name", .string p.name), ("new", .string p.new)]

/-- `session/capture`'s params as JSON. -/
@[expose]
def Capturing.json (p : Capturing) : Value :=
  .table (optional "history" Value.boolean p.history? ++ [("name", Value.string p.name)]).toArray

/-- `session/resize`'s params of a session by name as JSON. -/
@[expose]
def Resizing.json (p : Resizing) : Value :=
  .table #[("cols", .integer p.cols), ("name", .string p.name), ("rows", .integer p.rows)]

/-- The params that name a subscription as JSON. -/
@[expose]
def Subscription.json (p : Subscription) : Value := .table #[("subscription", p.subscription.value)]

/-- `session/input`'s params as JSON. -/
@[expose]
def Keys.json (p : Keys) : Value :=
  .table #[("data", .string p.data), ("subscription", p.subscription.value)]

/-- `session/resize`'s params of an attach as JSON. -/
@[expose]
def Sized.json (p : Sized) : Value :=
  .table
    #[("cols", .integer p.cols), ("rows", .integer p.rows), ("subscription", p.subscription.value)]

/-- Who a client is, as JSON. -/
@[expose]
def Info.json (p : Info) : Value :=
  .table ([("name", Value.string p.name)] ++ optional "version" Value.string p.version?).toArray

/-- `initialize`'s params as JSON. -/
@[expose]
def Initialize.json (p : Initialize) : Value :=
  .table
    (optional "capabilities" NoParams.json p.capabilities? ++
        [("clientInfo", p.clientInfo.json),
          ("protocolVersion", Value.string p.protocolVersion)]).toArray

/-- **The methods `serve` answers**, one constructor each, named by the method, whose named
arguments are its params: the handshake, `initialize` and the `initialized` notification, the
methods `methods` lists, `sessions/unsubscribe`, and the requests of an attach's conversation,
`session/input`, and `session/resize` and `session/detach` naming the attach by its subscription,
which with a name in its place are the command line's `resize` and `detach`. -/
inductive Method where
  /-- `initialize`: what the client can do, who it is and the protocol version it speaks. -/
  | initialize (capabilities? : Option NoParams) (clientInfo : Info) (protocolVersion : String)
  /-- `initialized`, the notification that ends the handshake. -/
  | initialized
  /-- `sessions/list`: the names it lists, every session when none. -/
  | «sessions/list» (names? : Option (List String))
  /-- `sessions/subscribe`. -/
  | «sessions/subscribe»
  /-- `sessions/unsubscribe` of the subscription the id of the request that opened it names. -/
  | «sessions/unsubscribe» (subscription : Id)
  /-- `session/screen` of a session. -/
  | «session/screen» (name : String)
  /-- `session/history` of a session. -/
  | «session/history» (name : String)
  /-- `session/attach` of a session: the command a new session under the name runs, the shell when
  none, and whether the attach is read-only. -/
  | «session/attach» (command? : Option (List String)) (name : String) (readOnly? : Option Bool)
  /-- `session/table` of a session, read-only on request. -/
  | «session/table» (name : String) (readOnly? : Option Bool)
  /-- `session/start` of a session: its program's arguments, its name and its program. -/
  | «session/start» (args? : Option (List String)) (name : String) (program : String)
  /-- `session/resume` of a session. -/
  | «session/resume» (name : String)
  /-- `session/send` of bytes in base64 to a session. -/
  | «session/send» (data : String) (name : String)
  /-- `session/input` of keys in base64 to the attach its subscription names. -/
  | «session/input» (data : String) (subscription : Id)
  /-- `session/detach` of a session by name, or of the attach its subscription names. -/
  | «session/detach» (name? : Option String) (subscription? : Option Id)
  /-- `session/kill` of a session. -/
  | «session/kill» (name : String)
  /-- `session/rename` of a session to its new name. -/
  | «session/rename» (name : String) (new : String)
  /-- `session/capture` of a session, with its history or not. -/
  | «session/capture» (history? : Option Bool) (name : String)
  /-- `session/resize` of a session by name, or of the terminal of the attach its subscription
  names, to its columns and rows. -/
  | «session/resize» (cols : Nat) (name? : Option String) (rows : Nat) (subscription? : Option Id)
  /-- `session/wait` of a session. -/
  | «session/wait» (name : String)
  /-- `session/upgrade` of a session. -/
  | «session/upgrade» (name : String)
  deriving DecidableEq, Repr

/-- **A call as JSON**: the object of one member, its method, that holds its params, the object
of its named arguments by increasing key, an optional one left out when absent, as JSON-RPC's
`call` reads a method and its params. -/
@[expose]
def Method.json : Method → Value
  | .initialize capabilities? clientInfo protocolVersion =>
    .table #[("initialize", Initialize.json { capabilities?, clientInfo, protocolVersion })]
  | .initialized => .table #[("initialized", .table #[])]
  | .«sessions/list» names? => .table #[("sessions/list", Listed.json { names? })]
  | .«sessions/subscribe» => .table #[("sessions/subscribe", .table #[])]
  | .«sessions/unsubscribe» subscription =>
    .table #[("sessions/unsubscribe", Subscription.json { subscription })]
  | .«session/screen» name => .table #[("session/screen", Named.json { name })]
  | .«session/history» name => .table #[("session/history", Named.json { name })]
  | .«session/attach» command? name readOnly? =>
    .table #[("session/attach", Attaching.json { command?, name, readOnly? })]
  | .«session/table» name readOnly? => .table #[("session/table", Tabling.json { name, readOnly? })]
  | .«session/start» args? name program =>
    .table #[("session/start", Starting.json { args?, name, program })]
  | .«session/resume» name => .table #[("session/resume", Named.json { name })]
  | .«session/send» data name => .table #[("session/send", Sending.json { data, name })]
  | .«session/input» data subscription =>
    .table #[("session/input", Keys.json { data, subscription })]
  | .«session/detach» name? subscription? =>
    .table
      #[("session/detach",
          .table
            (optional "name" Value.string name? ++
                optional "subscription" ExactJSON.RPC.RequestId.value subscription?).toArray)]
  | .«session/kill» name => .table #[("session/kill", Named.json { name })]
  | .«session/rename» name new => .table #[("session/rename", Renaming.json { name, new })]
  | .«session/capture» history? name =>
    .table #[("session/capture", Capturing.json { history?, name })]
  | .«session/resize» cols name? rows subscription? =>
    .table
      #[("session/resize",
          .table
            ([("cols", Value.integer cols)] ++ optional "name" Value.string name? ++
                [("rows", Value.integer rows)] ++
                optional "subscription" ExactJSON.RPC.RequestId.value subscription?).toArray)]
  | .«session/wait» name => .table #[("session/wait", Named.json { name })]
  | .«session/upgrade» name => .table #[("session/upgrade", Named.json { name })]

/-- A wrong part: a reader of calls that reads `session/detach` of a session by name as
`session/kill` of it, and any other call as `reader` reads it. -/
@[expose, instance_reducible]
def Method.crossed (reader : FromValue Method) : FromValue Method where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«session/detach» (some name) none) => .ok (.«session/kill» name)
    | read => read
  view := reader.view

/-- **A request of a method `methods` lists**: the method, as one constructor each, and its typed
params. -/
inductive Call where
  /-- `sessions/list`. -/
  | list (params : Listed)
  /-- `sessions/subscribe`. -/
  | subscribe (params : NoParams)
  /-- `session/screen`. -/
  | screen (params : Named)
  /-- `session/history`. -/
  | history (params : Named)
  /-- `session/attach`. -/
  | attach (params : Attaching)
  /-- `session/table`. -/
  | table (params : Tabling)
  /-- `session/start`. -/
  | start (params : Starting)
  /-- `session/resume`. -/
  | resume (params : Named)
  /-- `session/send`. -/
  | send (params : Sending)
  /-- `session/detach` of a session by name. -/
  | detach (params : Named)
  /-- `session/kill`. -/
  | kill (params : Named)
  /-- `session/rename`. -/
  | rename (params : Renaming)
  /-- `session/capture`. -/
  | capture (params : Capturing)
  /-- `session/resize` of a session by name. -/
  | resize (params : Resizing)
  /-- `session/wait`. -/
  | wait (params : Named)
  /-- `session/upgrade`. -/
  | upgrade (params : Named)
  deriving DecidableEq, Repr

/-- A call's method. -/
@[expose]
def Call.method : Call → String
  | .list _ => "sessions/list"
  | .subscribe _ => "sessions/subscribe"
  | .screen _ => "session/screen"
  | .history _ => "session/history"
  | .attach _ => "session/attach"
  | .table _ => "session/table"
  | .start _ => "session/start"
  | .resume _ => "session/resume"
  | .send _ => "session/send"
  | .detach _ => "session/detach"
  | .kill _ => "session/kill"
  | .rename _ => "session/rename"
  | .capture _ => "session/capture"
  | .resize _ => "session/resize"
  | .wait _ => "session/wait"
  | .upgrade _ => "session/upgrade"

/-- The words of a call's command line after its command's: its options from its params and its
target last, after `--` where the command reads one, so that a name that starts with `-` stays a
name. `session/send` is `send NAME -`, whose standard input is `input`'s, a watch is
`attach --read-only -- NAME` and an attach `attach -- NAME`, read-only on request, its command after
the name, and a table an attach with no command. -/
@[expose]
def Call.operands : Call → List String
  | .list p => ["--porcelain", "--"] ++ p.names?.getD []
  | .subscribe _ => ["--porcelain"]
  | .screen p | .history p => ["--read-only", "--", p.name]
  | .attach p =>
    (if p.readOnly?.getD false then ["--read-only"] else []) ++ ["--", p.name] ++ p.command?.getD []
  | .table p => (if p.readOnly?.getD false then ["--read-only"] else []) ++ ["--", p.name]
  | .start p => [p.name, p.program] ++ p.args?.getD []
  | .resume p | .detach p | .kill p | .wait p | .upgrade p => [p.name]
  | .send p => [p.name, "-"]
  | .rename p => [p.name, p.new]
  | .capture p => (if p.history?.getD false then ["--history"] else []) ++ ["--", p.name]
  | .resize p => [p.name, toString p.cols, toString p.rows]

/-- **The command line a call is**: its method's command word (`methods`), then its operands. -/
@[expose]
def Call.words (call : Call) : List String :=
  ((methods.lookup call.method).map fun (_, word, _) => word).getD "" :: call.operands

/-- The standard input a call's command line reads: the bytes `session/send`'s `data` encodes in
base64 (`Base64.decode`), none for text that is no base64, and nothing for any other method. -/
@[expose]
def Call.input : Call → Option (List UInt8)
  | .send p => Base64.decode p.data.toList
  | _ => some []

/-- A wrong part: a call that is `session/detach` of a session by name taken as `session/kill` of
that session, and any other call as it is. -/
@[expose]
def Call.crossed : Call → Call
  | .detach params => .kill params
  | call => call

/-- **The command line's request a call is**: each method `methods` lists, as its `Call`, with
its typed params, `session/detach` and `session/resize` when they name a session and no
subscription; none for the handshake, `sessions/unsubscribe` and the requests of an attach's
conversation. -/
@[expose]
def Method.call? : Method → Option Call
  | .«sessions/list» names? => some (.list { names? })
  | .«sessions/subscribe» => some (.subscribe {})
  | .«session/screen» name => some (.screen { name })
  | .«session/history» name => some (.history { name })
  | .«session/attach» command? name readOnly? => some (.attach { command?, name, readOnly? })
  | .«session/table» name readOnly? => some (.table { name, readOnly? })
  | .«session/start» args? name program => some (.start { args?, name, program })
  | .«session/resume» name => some (.resume { name })
  | .«session/send» data name => some (.send { data, name })
  | .«session/detach» (some name) none => some (.detach { name })
  | .«session/kill» name => some (.kill { name })
  | .«session/rename» name new => some (.rename { name, new })
  | .«session/capture» history? name => some (.capture { history?, name })
  | .«session/resize» cols (some name) rows none => some (.resize { cols, name, rows })
  | .«session/wait» name => some (.wait { name })
  | .«session/upgrade» name => some (.upgrade { name })
  | _ => none

/-! ## The sessions table -/

/-- A record of the sessions table: a session's record, as `ls --porcelain` gives it. -/
abbrev Record : Type := Linger.Display.Listing.Record

/-- The key a record is kept under: its session's name. -/
@[expose]
def Record.key (record : Record) : String := Linger.Display.Listing.Record.key record

/-- A record as an update reads it: without the two fields that read the clock, `idle`, which
changes each second a session is quiet, and `lastout`, the wall clock less `idle`, which two
listings of a quiet session may read a second apart, since the two clocks tick apart. -/
@[expose]
def Record.reading (record : Record) : Record := (record.erase "idle").erase "lastout"

/-- **A record as JSON**: an object of its fields by increasing key, each as its kind writes it, as
ExactJSON writes a dictionary (`codec_extTreeMap`). -/
@[expose]
def Record.json (record : Record) : Value :=
  .table (record.toList.map fun (key, field) => (key, toValue field)).toArray

/-- The records of `latest` that `told` holds no record of under their key, or holds otherwise,
read without the clock (`Record.reading`). -/
@[expose]
def changes (told latest : List Record) : List Record :=
  latest.filter fun record =>
    (told.find? (·.key == record.key)).map Record.reading != some record.reading

/-- The keys of `told`'s records that `latest` holds no record under. -/
@[expose]
def removed (told latest : List Record) : List String :=
  (told.map Record.key).filter fun key => !latest.any (·.key == key)

/-- The params of `sessions/changed`: the records that replace those under their keys, the keys
that go, and the subscription it updates, by the id of the request that opened it. -/
structure Changed where
  /-- The records that replace those under their keys. -/
  records : List Record
  /-- The keys that go. -/
  removed : List String
  /-- The subscription, by the id of the request that opened it. -/
  subscription : Id

/-- `sessions/changed`'s params as JSON. -/
@[expose]
def Changed.json (c : Changed) : Value :=
  .table
    #[("records", .array (c.records.map Record.json).toArray), ("removed", strings c.removed),
      ("subscription", c.subscription.value)]

/-- **The params of `sessions/changed`**: the records that replace those under their keys, the
keys that go, and the subscription it updates, the request id that opened it. -/
@[expose]
def update (id : Id) (records : List Record) (gone : List String) : Value :=
  Changed.json { records, removed := gone, subscription := id }

/-- A table as a reader holds it, the record under each key: here the first of `records` under
it. -/
@[expose]
def View.of (records : List Record) (key : String) : Option Record := records.find? (·.key == key)

/-- A table after an update, as a reader applies one: none under a key it removes, and under any
other key its record, or else the one held before. -/
@[expose]
def View.apply (view : String → Option Record) (records : List Record) (gone : List String)
    (key : String) : Option Record :=
  if gone.contains key then none else (records.find? (·.key == key)).or (view key)

/-- A log as a reader keeps one: the last entries appended, at most its cap, and how many before
them it dropped. -/
structure Log (α : Type) where
  /-- The last entries, oldest first. -/
  tail : List α := []
  /-- How many entries before them were dropped. -/
  dropped : Nat := 0

/-- A wrong part: a log that keeps every entry, whatever its cap. -/
@[expose]
def Log.keepAll {α : Type} (_ : Nat) (log : Log α) (entry : α) : Log α :=
  { log with tail := log.tail ++ [entry] }

/-! ## A session's terminal as rows

A client with no terminal of its own follows a session's terminal as rows: the screen as a table
keyed by line number, with the cursor and the window title under keys of their own, and the lines
that leave the top of the screen as a log. A line is its text, exactly as `capture` prints the row,
and the runs of the pens its characters are drawn with, which run on past the text over blanks
drawn with a pen other than the default, so that a reader can draw a coloured bar that ends in
blanks. -/

/-- A run of a line's characters drawn with one pen: how many characters, and the pen. -/
structure Span where
  /-- How many characters the run covers. -/
  length : Nat
  /-- The pen they are drawn with. -/
  pen : Terminal.Vt.Pen
  deriving DecidableEq

/-- A line of a terminal as a reader holds it: its text, in UTF-8, and the runs of the pens its
characters are drawn with, in order. -/
structure Line where
  /-- The text, as `capture` prints the row: its characters, trailing blanks trimmed. -/
  text : List UInt8
  /-- The runs of its characters' pens (`Line.pens`). -/
  spans : List Span
  deriving DecidableEq

/-- The cursor as a reader holds it: its column and row, from 0, and whether it shows. -/
structure Cursor where
  /-- The column, from 0. -/
  x : Nat
  /-- The row, from 0. -/
  y : Nat
  /-- Whether it shows (DECTCEM). -/
  visible : Bool
  deriving DecidableEq

/-- A screen as a reader holds it: its lines, top first, keyed by their number, the cursor and the
window title. -/
structure Screen where
  /-- The lines, top first. -/
  lines : List Line
  /-- The cursor. -/
  cursor : Cursor
  /-- The window title, as clean text. -/
  title : String
  deriving DecidableEq

/-- A cell's characters, each with whether it is a blank and with the cell's pen: the character
it draws and each combining mark after it, and none for the shadow of a wide character, as
`capture` reads them. -/
@[expose]
def cellPens (c : Terminal.Vt.Cell) : List (Bool × Terminal.Vt.Pen) :=
  if c.width = 0 then []
  else (decide (c.base = ' '), c.pen) :: c.marks.map fun m => (decide (m = ' '), c.pen)

/-- **The pens a line's spans cover**: the pens of the row's characters, in order, up to the last
that is not a blank drawn with the default pen. -/
@[expose]
def Line.pens (row : Terminal.Vt.Row) : List Terminal.Vt.Pen :=
  ((row.toList.flatMap cellPens).reverse.dropWhile fun c => c.1 && c.2 == {}).reverse.map (·.2)

/-- The pens of runs, one per character, in order. -/
@[expose]
def Span.expand (spans : List Span) : List Terminal.Vt.Pen :=
  spans.flatMap fun s => List.replicate s.length s.pen

/-- Runs that are maximal: each covers a character, and no two in turn share a pen. -/
@[expose]
def Span.Compact (spans : List Span) : Prop :=
  (∀ s ∈ spans, 0 < s.length) ∧ ∀ pair ∈ spans.zip spans.tail, pair.1.pen ≠ pair.2.pen

/-- An update of a screen table: the lines that changed, each with its number, the numbers of the
lines that went, and the cursor and the title when they changed. -/
structure Screen.Update where
  /-- The lines that changed, each with its number. -/
  lines : List (Nat × Line)
  /-- The numbers of the lines that went. -/
  removed : List Nat
  /-- The cursor, when it changed. -/
  cursor : Option Cursor
  /-- The window title, when it changed. -/
  title : Option String
  deriving DecidableEq

/-- A screen's line under a number as a reader holds it after an update: none where the update
removes it, else the line the update carries under it, else the one held before. -/
@[expose]
def Screen.View.line (told : Screen) (u : Screen.Update) (y : Nat) : Option Line :=
  if y ∈ u.removed then none else (u.lines.lookup y).or told.lines[y]?

/-- **An update that is exact from `told` to `latest`**: it brings a reader holding `told` to
`latest`, under every line number and in its cursor and title, and carries exactly what changed:
each line whose number `told` holds otherwise or not at all, once, the numbers of the lines that
went, once each, and the cursor and the title only when they changed. -/
@[expose]
def Screen.Exact (told latest : Screen) (u : Screen.Update) : Prop :=
  (∀ y, Screen.View.line told u y = latest.lines[y]?) ∧
    u.cursor.getD told.cursor = latest.cursor ∧
    u.title.getD told.title = latest.title ∧
    (∀ y line, (y, line) ∈ u.lines ↔ latest.lines[y]? = some line ∧ told.lines[y]? ≠ some line) ∧
    (u.lines.map (·.1)).Nodup ∧
    (∀ y, y ∈ u.removed ↔ told.lines[y]?.isSome ∧ latest.lines[y]? = none) ∧
    u.removed.Nodup ∧
    u.cursor = (if told.cursor = latest.cursor then none else some latest.cursor) ∧
    u.title = (if told.title = latest.title then none else some latest.title)

/-- A wrong part: an update that carries every line of the latest screen, changed or not, and its
cursor and title. -/
@[expose]
def Screen.everyLine (_ latest : Screen) : Screen.Update :=
  { lines := latest.lines.zipIdx.map fun (line, y) => (y, line), removed := [],
    cursor := some latest.cursor, title := some latest.title }

/-- A wrong part: an update that carries only the first line that changed. -/
@[expose]
def Screen.firstChange (told latest : Screen) : Screen.Update :=
  {
    lines :=
      ((latest.lines.zipIdx.filter fun (line, y) => told.lines[y]? != some line).map
            fun (line, y) => (y, line)).take
        1,
    removed := [], cursor := if told.cursor = latest.cursor then none else some latest.cursor,
    title := if told.title = latest.title then none else some latest.title }

/-- A wrong part: a second renderer of a terminal's screen, of the rows `rows` reads from it, which
writes each cell's character as it is, keeping trailing blanks, and draws no pens. -/
@[expose]
def Screen.untrimmed {V : Type} (rows : V → List Terminal.Vt.Row) (v : V) : Screen :=
  {
    lines :=
      (rows v).map fun row =>
        { text := row.toList.flatMap fun c => String.utf8EncodeChar c.base, spans := [] },
    cursor := { x := 0, y := 0, visible := true }, title := "" }

/-- The size of the log a watch of a session's history keeps between two updates: the last this
many lines that left the screen, and a count of those before them. -/
@[expose]
def historyCap : Nat := 1000

/-- A log as a reader reads it: a gap for each entry dropped, then each entry kept, in order. -/
@[expose]
def Log.reads {α : Type} (log : Log α) : List (Option α) :=
  List.replicate log.dropped none ++ log.tail.map some

/-- **What a reader reads shows exactly the entries**, in order: one place for each, which holds
the entry or a gap where it was dropped. -/
@[expose]
def Log.Masks {α : Type} : List (Option α) → List (Option α) → Prop
  | [], [] => True
  | shown :: rest, entry :: entries => (shown = entry ∨ shown = none) ∧ Log.Masks rest entries
  | _, _ => False

/-! ## A session's screen as serve-table 1's table

serve-table 1, whose text linger holds as `protocol/serve-table-1.txt` and whose SHA-256 is
`Table.digest`'s, serves a screen to a pane as a grid of cells, in frames. A table of a session's
screen is a second encoding of the screen `session/screen` follows and `capture` prints: each row
of the grid is the terminal's row, cell for cell, each cell its width and its scalars, the
character it draws and each mark after it as `capture` prints them, none for the right half of a
wide character, in maximal runs of cells drawn with one pen; and the cursor and the title are the
screen's. A frame cannot say what the protocol has no word for: a pen's blink, which has no
attribute bit, the cursor's shape, the terminal's modes, which keys and mouse reports a program
asked for among them, and the lines that left the screen. -/

namespace Table

/-- A colour as serve-table 1 writes it: the pane's own, a palette index, or red, green and blue. -/
inductive Color where
  /-- The pane's own colour, `null`. -/
  | own
  /-- An entry of the 256-colour palette. -/
  | index (i : UInt8)
  /-- A 24-bit colour, by red, green and blue. -/
  | rgb (r g b : UInt8)
  deriving DecidableEq, Repr

/-- **A terminal's colour as the table writes it**: the default the pane's own, a palette entry its
index, and a 24-bit colour its red, green and blue. -/
@[expose]
def Color.of : Terminal.Vt.Color → Color
  | .default => .own
  | .idx i => .index i
  | .rgb r g b => .rgb r g b

/-- A pen as serve-table 1 writes it: its foreground, its background and its attributes, a bit set.
-/
structure Pen where
  /-- The foreground. -/
  fg : Color
  /-- The background. -/
  bg : Color
  /-- The attributes, a bit set. -/
  attrs : Nat
  deriving DecidableEq, Repr

/-- An attribute's bit, `bit` when it is set and 0 when not. -/
@[expose]
def flag (set : Bool) (bit : Nat) : Nat := if set then bit else 0

/-- **A terminal's pen as the table writes it**: its colours, and its attributes as serve-table 1's
bits, bold 1, dim 2, italic 4, underline 8, reverse 16 and strike 32. Blink has no bit, and the
table drops it. -/
@[expose]
def Pen.of (p : Terminal.Vt.Pen) : Pen :=
  { fg := Color.of p.fg, bg := Color.of p.bg,
    attrs :=
      flag p.bold 1 + flag p.dim 2 + flag p.italic 4 + flag p.underline 8 + flag p.reverse 16 +
        flag p.strike 32 }

/-- A scalar as the table writes it, as `capture` prints it (`Render.textChar`): a C0 control, DEL
or a C1 control becomes U+FFFD, and any other scalar is itself. -/
@[expose]
def scalar (c : Char) : Char :=
  if c.toNat < 0x20 ∨ c.toNat = 0x7F ∨ 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then '\uFFFD' else c

/-- A cell as serve-table 1 writes it: the columns it covers and its scalars, a base and its marks,
none on the right half of a wide character. -/
structure Cell where
  /-- The columns it covers: 1, or 2 on a wide character's left half and 0 on its right half. -/
  width : Nat
  /-- Its scalars: a base and its marks, none on a wide character's right half. -/
  scalars : List Char
  deriving DecidableEq, Repr

/-- **A terminal's cell as the table writes it**: its width, and the character it draws and each
mark after it, as `capture` prints them (`scalar`), none for the right half of a wide character. -/
@[expose]
def Cell.of (c : Terminal.Vt.Cell) : Cell :=
  { width := c.width, scalars := if c.width = 0 then [] else scalar c.base :: c.marks.map scalar }

/-- A run of neighbouring cells drawn with one pen. -/
structure Span where
  /-- The pen. -/
  pen : Pen
  /-- The cells, in order. -/
  cells : List Cell
  deriving DecidableEq, Repr

/-- The cells a row's runs hold, in order. -/
@[expose]
def cellsOf (spans : List Span) : List Cell := spans.flatMap (·.cells)

/-- The pen of each cell a row's runs hold, in order. -/
@[expose]
def pensOf (spans : List Span) : List Pen := spans.flatMap fun s => s.cells.map fun _ => s.pen

/-- The scalars a row's cells hold, in order. -/
@[expose]
def scalarsOf (spans : List Span) : List Char := (cellsOf spans).flatMap (·.scalars)

/-- Runs that are maximal: each holds a cell, and no two in turn share a pen. -/
@[expose]
def Compact (spans : List Span) : Prop :=
  (∀ s ∈ spans, s.cells ≠ []) ∧ ∀ pair ∈ spans.zip spans.tail, pair.1.pen ≠ pair.2.pen

/-- A grid as a pane holds it: its rows and its columns, each row's runs, top first, the cursor and
the title. -/
structure Grid where
  /-- The rows. -/
  rows : Nat
  /-- The columns. -/
  cols : Nat
  /-- Each row's runs, top first. -/
  lines : List (List Span)
  /-- The cursor. -/
  cursor : Cursor
  /-- The title. -/
  title : String
  deriving DecidableEq

/-- A frame, serve-table 1's `screen/changed`: its number, the size of its grid, the rows it
replaces, each under its index, and the cursor and the title. -/
structure Frame where
  /-- Its number: the k-th frame of a table carries k. -/
  version : Nat
  /-- The grid's rows. -/
  rows : Nat
  /-- The grid's columns. -/
  cols : Nat
  /-- The rows it replaces, each under its index. -/
  changed : List (Nat × List Span)
  /-- The cursor. -/
  cursor : Cursor
  /-- The title. -/
  title : String
  deriving DecidableEq

/-- The rows a frame of a size starts from on the grid a pane holds, none before the first frame:
the grid's own when its size is the frame's, and blank rows of the frame's size otherwise. -/
@[expose]
def Grid.base (g : Option Grid) (rows cols : Nat) : List (List Span) :=
  match g with
  | some g => if g.rows = rows ∧ g.cols = cols then g.lines else List.replicate rows []
  | none => List.replicate rows []

/-- **serve-table 1's rule for applying a frame to the grid a pane holds**, none before the first: a
frame whose size differs from the grid's starts from a blank grid of its size, each row it carries
then replaces the row it names, and the cursor and the title are the frame's. -/
@[expose]
def Grid.apply (g : Option Grid) (f : Frame) : Grid :=
  { rows := f.rows, cols := f.cols,
    lines := f.changed.foldl (fun lines r => lines.set r.1 r.2) (Grid.base g f.rows f.cols),
    cursor := f.cursor, title := f.title }

/-- **A frame that is exact from `told` to `latest`**: applied to the grid a pane holds, `told`, it
gives `latest`, and it carries exactly the rows the pane would hold otherwise: each row of
`latest` that the rows the frame starts from hold otherwise or not at all, once. -/
@[expose]
def Exact (told : Option Grid) (latest : Grid) (f : Frame) : Prop :=
  Grid.apply told f = latest ∧
    (∀ i spans,
      (i, spans) ∈ f.changed ↔
        latest.lines[i]? = some spans ∧ (Grid.base told latest.rows latest.cols)[i]? ≠ some spans) ∧
    (f.changed.map (·.1)).Nodup

/-- A cell serve-table 1 admits: one column or two with a base scalar and its marks, or none with no
scalar. -/
@[expose]
def Cell.Admitted (c : Cell) : Prop :=
  c.width = 0 ∧ c.scalars = [] ∨ (c.width = 1 ∨ c.width = 2) ∧ c.scalars ≠ []

/-- **A frame serve-table 1 admits**: its rows and its columns each at most 1000, each row it
carries one of the grid's, and every pen's attributes at most 63 and every cell admitted. A
colour's index and parts are bytes, and a scalar a Unicode scalar value, by their types. -/
@[expose]
def Admits (f : Frame) : Prop :=
  f.rows ≤ 1000 ∧
    f.cols ≤ 1000 ∧
    ∀ r ∈ f.changed, r.1 < f.rows ∧ ∀ s ∈ r.2, s.pen.attrs ≤ 63 ∧ ∀ c ∈ s.cells, Cell.Admitted c

/-- A wrong part: a frame that carries every row of the latest grid, changed or not. -/
@[expose]
def everyRow (version : Nat) (_ : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed := latest.lines.zipIdx.map fun (line, i) => (i, line), cursor := latest.cursor,
    title := latest.title }

/-- A wrong part: a frame that carries only the first row that changed. -/
@[expose]
def firstRow (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      ((latest.lines.zipIdx.filter fun (line, i) =>
                decide ((Grid.base told latest.rows latest.cols)[i]? ≠ some line)).map
            fun (line, i) => (i, line)).take
        1,
    cursor := latest.cursor, title := latest.title }

/-- A wrong part: a frame that carries the rows that differ from the grid's, as though a frame of
another size kept the grid's rows. -/
@[expose]
def keepsRows (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      (latest.lines.zipIdx.filter fun (line, i) =>
            decide (((told.map (·.lines)).getD [])[i]? ≠ some line)).map
        fun (line, i) => (i, line),
    cursor := latest.cursor, title := latest.title }

/-- **One renderer draws a table's grids**, of the terminals `live` admits, whose rows and
columns `rowCount` and `colCount` count and whose rows `getRow` gives, where `utf8s` writes scalars
in UTF-8, `trim` drops trailing blanks and `rowText` is a row as `capture` prints it, for the grids
`render` gives, the runs `row` draws, the screens `screen` gives and the frames `changes` gives:
a live terminal's grid is its rows, each as `row` draws it, with the cursor and the title `screen`
gives; a row's runs hold its cells, cell for cell (`Cell.of`), and give each its pen, are maximal
(`Compact`), and hold scalars that, trimmed and in UTF-8, are the row as `capture` prints it; and
every frame of a live terminal's grid, from any grid a client holds, is one serve-table 1 admits
(`Admits`). -/
@[expose]
def OneRenderer {V : Type} (live : V → Prop) (rowCount colCount : V → Nat)
    (getRow : V → Nat → Terminal.Vt.Row) (utf8s : List Char → List UInt8)
    (trim : List Char → List Char) (rowText : Terminal.Vt.Row → List UInt8) (screen : V → Screen)
    (row : Terminal.Vt.Row → List Span) (render : V → Grid)
    (changes : Nat → Option Grid → Grid → Frame) : Prop :=
  ∀ (v : V) (r : Terminal.Vt.Row) (sent : Nat) (told : Option Grid),
    live v →
      render v =
          { rows := rowCount v, cols := colCount v,
            lines := (List.range (rowCount v)).map fun y => row (getRow v y),
            cursor := (screen v).cursor, title := (screen v).title } ∧
        cellsOf (row r) = r.toList.map Cell.of ∧
        pensOf (row r) = r.toList.map (fun c => Pen.of c.pen) ∧
        Compact (row r) ∧
        utf8s (trim (scalarsOf (row r))) = rowText r ∧ Admits (changes sent told (render v))

/-- A wrong part: runs of a row that drop each cell's marks. -/
@[expose]
def unmarked (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := if c.width = 0 then [] else [scalar c.base] }] }

/-- A wrong part: runs of a row that spell the right half of a wide character with the blank it
holds. -/
@[expose]
def spelledShadow (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := scalar c.base :: c.marks.map scalar }] }

end Table

/-- What a connection holds for a watch, a subscription to a session's terminal: asked for and not
answered yet, a screen's or a history's; open on a screen, which its subscriber was last told and
the latest look found; open on a history, with the lines that left the screen since the last
update, a bounded tail and a count of those it dropped; an attach, read-only or not, asked for and
not answered yet, or open, with how far its connection's frames are read and the bytes that wait
for its subscriber; or a table, read-only or not, asked for and not answered yet, or open, with how
many frames it sent, the grid its subscriber holds and the grid the latest look found. -/
inductive Watch where
  /-- Asked for, of a history or else of a screen, and not answered yet. -/
  | asked (history : Bool)
  /-- Open on a screen: what its subscriber was last told, and what the latest look found. -/
  | screen (told latest : Screen)
  /-- Open on a history: the lines that left since the last update. -/
  | history (pending : Log Line)
  /-- An attach asked for, read-only or not, and not answered yet. -/
  | attaching (readOnly : Bool)
  /-- An attach open, read-only or not: the decoder of its connection's frames, and the bytes that
  wait for its subscriber, in order. -/
  | stream (readOnly : Bool) (decoder : Session.Wire.Decoder) (pending : List UInt8)
  /-- A table asked for, read-only or not, and not answered yet. -/
  | tabling (readOnly : Bool)
  /-- A table open, read-only or not: how many frames it sent, the grid its subscriber holds, none
  before the first frame, and the grid the latest look found. -/
  | table (readOnly : Bool) (version : Nat) (told : Option Table.Grid) (latest : Table.Grid)

/-- The two lowercase hexadecimal digits of a byte. -/
@[expose]
def hexByte (b : UInt8) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- A colour a pen draws with as its JSON holds it: a palette index, or a 24-bit colour as
`#rrggbb`. -/
inductive Hue where
  /-- A palette index. -/
  | index (value : Nat)
  /-- A 24-bit colour, `#rrggbb`. -/
  | rgb (text : String)
  deriving DecidableEq, Repr

/-- A colour as JSON: a palette index as an integer and a 24-bit colour as a string. -/
@[expose]
def Hue.json : Hue → Value
  | .index value => .integer value
  | .rgb text => .string text

/-- **A colour as JSON**: a palette index an integer, a 24-bit colour its `#rrggbb` string. -/
instance : ToValue Hue := ⟨Hue.json⟩

/-- **A colour read from JSON**: a natural integer a palette index and a string a 24-bit
colour. -/
instance : FromValue Hue where
  fromValue?
    | .integer value =>
      if 0 ≤ value then .ok (.index value.toNat) else .error "a palette index below 0"
    | .string text => .ok (.rgb text)
    | _ => .error "a colour that is neither an index nor a string"

/-- A terminal's colour as its pen's JSON holds it: none for the default. -/
@[expose]
def Hue.of : Terminal.Vt.Color → Option Hue
  | .default => none
  | .idx i => some (.index i.toNat)
  | .rgb r g b => some (.rgb ("#" ++ hexByte r ++ hexByte g ++ hexByte b))

/-- A pen as JSON holds it: its colours, `fg` and `bg`, when not the default, and each attribute
it sets. -/
structure Style where
  /-- The background colour. -/
  bg? : Option Hue := none
  /-- Whether it blinks. -/
  blink? : Option Bool := none
  /-- Whether it is bold. -/
  bold? : Option Bool := none
  /-- Whether it is dim. -/
  dim? : Option Bool := none
  /-- The foreground colour. -/
  fg? : Option Hue := none
  /-- Whether it is italic. -/
  italic? : Option Bool := none
  /-- Whether it is reversed. -/
  reverse? : Option Bool := none
  /-- Whether it strikes its text through. -/
  strike? : Option Bool := none
  /-- Whether it underlines. -/
  underline? : Option Bool := none
  deriving DecidableEq, Repr

/-- A pen's style as JSON. -/
@[expose]
def Style.json (p : Style) : Value :=
  .table
    (optional "bg" Hue.json p.bg? ++ optional "blink" Value.boolean p.blink? ++
        optional "bold" Value.boolean p.bold? ++
        optional "dim" Value.boolean p.dim? ++
        optional "fg" Hue.json p.fg? ++
        optional "italic" Value.boolean p.italic? ++
        optional "reverse" Value.boolean p.reverse? ++
        optional "strike" Value.boolean p.strike? ++
        optional "underline" Value.boolean p.underline?).toArray

/-- An attribute as a style holds it: `true` when set, and left out otherwise. -/
@[expose]
def setFlag (set : Bool) : Option Bool := if set then some true else none

/-- **A pen as JSON holds it**, compactly: `fg` and `bg` when they are not the default, and each of
`bold`, `dim`, `italic`, `underline`, `blink`, `reverse` and `strike` that is set, as `true`; the
default pen is `{}`. -/
@[expose]
def Style.of (p : Terminal.Vt.Pen) : Style :=
  { bg? := Hue.of p.bg, blink? := setFlag p.blink, bold? := setFlag p.bold, dim? := setFlag p.dim,
    fg? := Hue.of p.fg, italic? := setFlag p.italic, reverse? := setFlag p.reverse,
    strike? := setFlag p.strike, underline? := setFlag p.underline }

/-- A run as JSON holds it: its length and its pen's style. -/
@[expose]
def Span.wire (s : Span) : Nat × Style := (s.length, Style.of s.pen)

/-- A run as JSON: `[length, style]`. -/
@[expose]
def spanJson (s : Nat × Style) : Value := .array #[.integer s.1, s.2.json]

/-- A line's text as JSON holds it: its UTF-8, `""` for bytes that are not. -/
@[expose]
def Line.textOf (line : Line) : String :=
  (String.fromUTF8? (ByteArray.mk line.text.toArray)).getD ""

/-- A screen's line as JSON holds it: its number, its runs and its text. -/
structure Numbered where
  /-- The line's number, from 0 at the top. -/
  line : Nat
  /-- Its runs, each `[length, style]`. -/
  spans : List (Nat × Style)
  /-- Its text. -/
  text : String
  deriving DecidableEq, Repr

/-- A screen's line as JSON: `{line, spans, text}`. -/
@[expose]
def Numbered.json (r : Numbered) : Value :=
  .table
    #[("line", .integer r.line), ("spans", .array (r.spans.map spanJson).toArray),
      ("text", .string r.text)]

/-- A line under its number as JSON holds it. -/
@[expose]
def Line.row (y : Nat) (line : Line) : Numbered :=
  { line := y, spans := line.spans.map Span.wire, text := line.textOf }

/-- A line that left a screen as JSON holds it: its runs and its text. -/
structure Scrolled where
  /-- Its runs, each `[length, style]`. -/
  spans : List (Nat × Style)
  /-- Its text. -/
  text : String
  deriving DecidableEq, Repr

/-- A line that left a screen as JSON: `{spans, text}`. -/
@[expose]
def Scrolled.json (r : Scrolled) : Value :=
  .table #[("spans", .array (r.spans.map spanJson).toArray), ("text", .string r.text)]

/-- A line that left a screen as JSON holds it. -/
@[expose]
def Line.scrolled (line : Line) : Scrolled :=
  { spans := line.spans.map Span.wire, text := line.textOf }

/-- The cursor as JSON: `{visible, x, y}`. -/
@[expose]
def Cursor.json (c : Cursor) : Value :=
  .table #[("visible", .boolean c.visible), ("x", .integer c.x), ("y", .integer c.y)]

/-- What a result shows beside its answer, each member only when it shows it: a screen's `cursor`,
`rows` and `title`, a capture's bytes in base64, `data`, how a session ended, `ending`, a listing's
`records`, the last lines a request said, `said`, and how many before them it dropped,
`saidDropped`, any other text, `text`, and the sessions an upgrade carried over, `upgraded`. -/
structure Shows where
  /-- A screen's cursor. -/
  cursor? : Option Cursor := none
  /-- A capture's bytes, in base64. -/
  data? : Option String := none
  /-- How a session ended, as `ls` gives it. -/
  ending? : Option Record := none
  /-- A listing's records. -/
  records? : Option (List Record) := none
  /-- A screen's lines, top first. -/
  rows? : Option (List Numbered) := none
  /-- The last lines a request said. -/
  said? : Option (List String) := none
  /-- How many lines before them it dropped. -/
  saidDropped? : Option Nat := none
  /-- Any other text. -/
  text? : Option String := none
  /-- A screen's window title. -/
  title? : Option String := none
  /-- The sessions an upgrade carried over. -/
  upgraded? : Option (List String) := none

/-- What a result shows as its members, by increasing key. -/
@[expose]
def Shows.members (s : Shows) : List (String × Value) :=
  optional "cursor" Cursor.json s.cursor? ++ optional "data" Value.string s.data? ++
    optional "ending" Record.json s.ending? ++
    optional "records" (fun records => .array (records.map Record.json).toArray) s.records? ++
    optional "rows" (fun rows => .array (rows.map Numbered.json).toArray) s.rows? ++
    optional "said" strings s.said? ++
    optional "saidDropped" (fun (n : Nat) => Value.integer n) s.saidDropped? ++
    optional "text" Value.string s.text? ++
    optional "title" Value.string s.title? ++
    optional "upgraded" strings s.upgraded?

/-- **What answers a request**: the answer its command line would exit with, by name and code, and
what it shows. -/
structure Result extends Shows where
  /-- The answer's name (`answerName`). -/
  answer : String
  /-- The answer's code. -/
  code : Nat

/-- **A result as JSON**: `answer` and `code`, then what it shows, by increasing key. -/
@[expose]
def Result.json (r : Result) : Value :=
  .table
    ([("answer", Value.string r.answer), ("code", Value.integer r.code)] ++
        r.toShows.members).toArray

/-- **What the result of `session/screen` shows of a screen**: its `rows`, each line under its
number, top first, its `cursor` and its `title`. -/
@[expose]
def Screen.shows (screen : Screen) : Shows :=
  { cursor? := some screen.cursor,
    rows? := some (screen.lines.zipIdx.map fun (line, y) => line.row y),
    title? := some screen.title }

/-- The params of `session/screen/changed`: how the watch ended, on its last update, the cursor and
the title when they changed, the numbers of the lines that went, the lines that changed, each under
its number, and the subscription it updates, by the id of the request that opened it. -/
structure ScreenChanged where
  /-- How the watch ended, on its last update. -/
  closed? : Option Result := none
  /-- The cursor, when it changed. -/
  cursor? : Option Cursor := none
  /-- The numbers of the lines that went. -/
  removed : List Nat
  /-- The lines that changed, each under its number. -/
  rows : List Numbered
  /-- The subscription, by the id of the request that opened it. -/
  subscription : Id
  /-- The window title, when it changed. -/
  title? : Option String := none

/-- `session/screen/changed`'s params as JSON. -/
@[expose]
def ScreenChanged.json (u : ScreenChanged) : Value :=
  .table
    (optional "closed" Result.json u.closed? ++ optional "cursor" Cursor.json u.cursor? ++
        [("removed", .array (u.removed.map fun (y : Nat) => .integer y).toArray),
          ("rows", .array (u.rows.map Numbered.json).toArray),
          ("subscription", u.subscription.value)] ++
        optional "title" Value.string u.title?).toArray

/-- **The params of `session/screen/changed`**: the subscription it updates, the id of the request
that opened it, the `rows` that changed, each under its number, the numbers of the lines that
went, `removed`, and the `cursor` and the `title` when they changed. -/
@[expose]
def Screen.update (id : Id) (u : Screen.Update) : Value :=
  ScreenChanged.json
    { cursor? := u.cursor, removed := u.removed, rows := u.lines.map fun (y, line) => line.row y,
      subscription := id, title? := u.title }

/-- The params of `session/history/changed`: how the watch ended, on its last update, how many
lines it dropped before those it carries, the lines that left the screen, oldest first, and the
subscription it updates, by the id of the request that opened it. -/
structure HistoryChanged where
  /-- How the watch ended, on its last update. -/
  closed? : Option Result := none
  /-- How many lines it dropped before those it carries. -/
  dropped : Nat
  /-- The lines that left the screen, oldest first. -/
  lines : List Scrolled
  /-- The subscription, by the id of the request that opened it. -/
  subscription : Id

/-- `session/history/changed`'s params as JSON. -/
@[expose]
def HistoryChanged.json (u : HistoryChanged) : Value :=
  .table
    (optional "closed" Result.json u.closed? ++
        [("dropped", .integer u.dropped), ("lines", .array (u.lines.map Scrolled.json).toArray),
          ("subscription", u.subscription.value)]).toArray

/-- **The params of `session/history/changed`**: the subscription it updates, the id of the request
that opened it, the `lines` that left the screen since the last update, oldest first, and how many
before them it `dropped`. -/
@[expose]
def Log.update (id : Id) (log : Log Line) : Value :=
  HistoryChanged.json
    { dropped := log.dropped, lines := log.tail.map Line.scrolled, subscription := id }

/-- The params of `session/output`: how the attach ended, on its last update, the bytes it carries
in base64, and the subscription it updates, by the id of the request that opened the attach. -/
structure Output where
  /-- How the attach ended, on its last update. -/
  closed? : Option Result := none
  /-- The bytes, in base64. -/
  data : String
  /-- The subscription, by the id of the request that opened the attach. -/
  subscription : Id

/-- `session/output`'s params as JSON. -/
@[expose]
def Output.json (u : Output) : Value :=
  .table
    (optional "closed" Result.json u.closed? ++
        [("data", .string u.data), ("subscription", u.subscription.value)]).toArray

/-! ## What `serve` reads and writes as JSON -/

/-- What `serve` reads and writes as JSON: how it reads a method's call, a line and a call's
request and input, the result it gives of what a request found and what it shows, and the records
it gives of a listing's rows, which `ls --porcelain` prints. linger's is `Linger.App.Serve.json`. -/
structure Json where
  /-- How `serve` reads a method's call (`Method.reader`). -/
  reader : FromValue Method
  /-- How `serve` reads a line's JSON text (`readLine`). -/
  readLine : ByteArray → Except ExactJSON.ReadError Value
  /-- How `serve` reads a call's request and its standard input, or why it refuses the call
  (`Call.request?`). -/
  request? : Call → Except String (Api.Request × List UInt8)
  /-- The result `serve` gives of what a request found and what it shows (`result`). -/
  result : Api.Found → Shows → Value
  /-- The records `serve` gives of a listing's rows, which `ls --porcelain` prints (`records`). -/
  records : List (List (String × String)) → List Record

/-- A wrong JSON: one that takes a call that is `session/detach` of a session by name for
`session/kill` of that session (`Call.crossed`). -/
@[expose]
def Json.crossedCalls (J : Json) : Json :=
  { J with request? := fun call => J.request? call.crossed }

/-- A wrong JSON: one whose results say a request did what was asked, `done` with code 0, whatever
it found. -/
@[expose]
def Json.outside (J : Json) : Json :=
  { J with result := fun _ shows => Result.json { toShows := shows, answer := "done", code := 0 } }

/-- A wrong JSON: one whose reader of calls reads `session/detach` of a session by name as
`session/kill` of it (`Method.crossed`). -/
@[expose]
def Json.crossedMethods (J : Json) : Json := { J with reader := Method.crossed J.reader }

/-- A wrong JSON: one that reads a line only in its canonical spelling, nested at most
`Listing.depth` deep (`Value.readCanonical`). -/
@[expose]
def Json.strict (J : Json) : Json :=
  { J with
    readLine := fun bytes => ExactJSON.Value.readCanonical Linger.Display.Listing.depth bytes }

/-- A wrong JSON: one whose records hold a listing's rows as they are, each key and value as the
row holds it rather than as a listing shows it. -/
@[expose]
def Json.raw (J : Json) : Json :=
  { J with records := fun rows => rows.map Linger.Display.Listing.Record.ofRow }

/-! ## Lines as JSON-RPC 2.0

`serve` answers each line as ExactJSON's JSON-RPC answers it (`RPC.respond`), so the envelope is
JSON-RPC's as ExactJSON writes it: a text that is no JSON gets the parse error, -32700, whose data
says where reading stopped and why; a value that is no request object, and an empty batch, an
invalid request, -32600; a call `Method`'s codec does not read, of a method it does not know, a
method not found, -32601, and otherwise invalid params, -32602, whose data says why; a request's
response carries the id it gave, a string, null or a number of its value, as ExactJSON writes that
value (`1.50` as `1.5`); a notification gets none; and a batch gets one array of the responses to
its members, in order. What linger answers is each call's answer: an error of its own, a result at
once, or the result of the request it performs, so the response waits for each request it
performs. -/

/-- A request object, as JSON-RPC writes it: its id, `jsonrpc` `"2.0"`, its method and its params,
its members by increasing key. -/
@[expose]
def request (id : Id) (method : String) (params : Value) : Value :=
  .table
    #[("id", id.value), ("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)]

/-- A notification `serve` sends: `jsonrpc` `"2.0"`, its method and its params, its members by
increasing key. -/
@[expose]
def notification (method : String) (params : Value) : Value :=
  .table #[("jsonrpc", .string "2.0"), ("method", .string method), ("params", params)]

/-- The error of a request before the handshake ends, -32002, the code LSP gives it. -/
@[expose]
def notInitialized : ExactJSON.RPC.Error := { code := -32002, message := "not initialized" }

/-- **The refusal of a control of a read-only attach or table**, -32001, a code JSON-RPC 2.0 leaves
to servers: `session/input` or `session/resize` naming one, and serve-table 1's `ui/input` or
`ui/resize` of a read-only `serve-table`. It types nothing and sizes nothing. -/
@[expose]
def readOnlyRefused : ExactJSON.RPC.Error :=
  { code := -32001, message := "read-only: input refused" }

/-- The error of a control that names no attach or table open: one not answered yet, which has no
connection to the session yet, or none at all. -/
@[expose]
def noSuchSubscription : ExactJSON.RPC.Error := ExactJSON.RPC.invalidParams "no such subscription"

/-- Why `session/resize` of a size the emulator does not keep as it is, past 1 to 1000 columns or
rows, is refused. -/
@[expose]
def sizeRange : String := "cols and rows must each be from 1 to 1000"

/-- JSON-RPC's invalid request, -32600, with why `serve` refuses the request as its data. -/
@[expose]
def refused (why : String) : ExactJSON.RPC.Error :=
  { ExactJSON.RPC.invalidRequest with data? := some (.string why) }

/-- Why `serve` refuses the handshake, or a subscription, sent as no message of its own. -/
@[expose]
def alone : String :=
  "the handshake and each subscription are messages of their own, outside any batch, and a \
    subscription is a request, with an id"

/-- The handler that answers each call with the next of the answers it holds, in turn: given the
answers of a line's calls, in the order `respond` makes them, it answers each with its own. -/
@[expose]
def inTurn (_ : Method) :
    StateM (List (Except ExactJSON.RPC.Error Value)) (Except ExactJSON.RPC.Error Value) :=
  modifyGet fun answers =>
    match answers with
    | answer :: rest => (answer, rest)
    | [] => (.error ExactJSON.RPC.invalidRequest, [])

/-- **The response JSON-RPC gives a line** read as `read`, whose calls `reader` reads, each
answered in turn with the next of `answers` (`inTurn`): ExactJSON's `RPC.respond`, so a text that
is no JSON gets the parse error, a value that is no request object or an empty batch an invalid
request, a call the reader does not read a method not found or invalid params, a request its call's
answer with its id, a notification none, and a batch the array of its members' responses, in
order, none when there are none. -/
@[expose]
def respondIn (reader : FromValue Method) (read : Except ExactJSON.ReadError Value)
    (answers : List (Except ExactJSON.RPC.Error Value)) : Option Value :=
  (@ExactJSON.RPC.respond (StateM (List (Except ExactJSON.RPC.Error Value))) _ Method reader inTurn
        read).run'
    answers

/-- **The calls `respond` makes for a line** read as `read`, its calls read by `reader`, in the
order it makes them: each request object's and each notification's whose method and params the
reader reads, alone or in a batch, in its order. -/
@[expose]
def Calls (reader : FromValue Method) (read : Except ExactJSON.ReadError Value) : List Method :=
  ((@ExactJSON.RPC.respond (StateM (List Method)) _ Method reader
          (fun call => modifyGet fun calls => (.ok .null, call :: calls)) read).run
      []).2.reverse

/-- The results among the response objects of a response: its own, or each of a batch's. -/
@[expose]
def results : Value → List Value
  | .array items => items.toList.filterMap (member? "result")
  | response => (member? "result" response).toList

/-- Where a connection stands in its handshake: before `initialize`, answered with the version it
chose and waiting for `initialized`, or ready. -/
inductive Phase where
  /-- No `initialize` answered yet. -/
  | fresh
  /-- `initialize` answered with this version; `initialized` not heard yet. -/
  | negotiated (version : String)
  /-- `initialized` heard: the connection speaks this version. -/
  | ready (version : String)
  deriving Repr, DecidableEq

/-- What a performed request answers: the call with this ticket of a line that waits for its
calls' answers, or the subscription with this id, whose request it answers. -/
inductive Asker where
  /-- The call with this ticket. -/
  | call (ticket : Nat)
  /-- The subscription with this id. -/
  | stream (id : Id)
  deriving DecidableEq, Repr

/-- What a connection hears. -/
inductive Event where
  /-- A line from the client, as `serve` read it: the JSON value its text holds, or why it holds
  none. -/
  | received (read : Except ExactJSON.ReadError Value)
  /-- A request performed for what `asker` names answered: what it found, and what it shows, which
  its result tells (`result`). -/
  | answered (asker : Asker) (found : Api.Found) (shows : Shows)
  /-- The records the listing of the subscription the request with this id opened found, which
  its result tells the subscriber: the table as the subscriber first holds it. -/
  | opened (id : Id) (records : List Record)
  /-- The records a later listing found. -/
  | sampled (records : List Record)
  /-- The writer wrote everything it took, and takes another message. -/
  | writable
  /-- A watch's look at its session's terminal, where the session's daemon confirmed the
  terminal's size: the screen it renders there (`Screen.render`) and the lines that left its top
  since the watch's last look (`Line.of`), as a log keeps them: the last at most `historyCap`, and a
  count of those it dropped before them. The first look answers the request that asked for the
  watch. -/
  | watched (id : Id) (screen : Screen) (left : Log Line)
  /-- A table's look at its session's terminal, where the session's daemon confirmed the terminal's
  size: the grid it renders there (`Table.render`). The first look answers the request that asked
  for the table. -/
  | tabled (id : Id) (grid : Table.Grid)
  /-- The writer wrote everything it took, and takes the update of the watch with this id. -/
  | flush (id : Id)
  /-- The watch with this id ended: its session ended, its connection was lost, or it never
  opened, as `found` says, with what it said, which answers the request that asked for it when it
  never opened. -/
  | unwatched (id : Id) (found : Api.Found) (said : Log String)
  /-- The bytes one read took from the connection of the attach with this id: what its daemon
  sent, as an attach client reads them. -/
  | read (id : Id) (bytes : List UInt8)
  /-- The connection the attach or the table with this id converses over ended, or it never had
  one, a saved screen shown instead, so nothing reaches its session any more; a table's carries
  the last grid its session's program left (`Table.render`), when there is one. -/
  | parted (id : Id) (last : Option Table.Grid)

/-- What a connection does. -/
inductive Effect where
  /-- Write the response to a line, as `RPC.respond` gives it. -/
  | respond (response : Value)
  /-- Write the response to the request that opened the subscription with this id, its result. -/
  | answer (id : Id) (result : Value)
  /-- Write the notification of this method with these params. -/
  | notify (method : String) (params : Value)
  /-- Perform this request, the command line's (`words`) with this standard input (`input`), as
  the command line does but as the client named `client`, whose name a session the request starts
  records as its starter, and answer what `asker` names from its reply. -/
  |
  perform (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
    (client : String)
  /-- Write these messages, in order, on the connection of the attach with this id, as an attach
  client writes its keys and its terminal's size. -/
  | relay (id : Id) (messages : List Session.Wire.Msg)

/-- **The line an effect writes**: a response, the response to a subscription's request, carrying
its id, or a notification; none for a perform or a relay, which write on no line of the client's.
-/
@[expose]
def Effect.line? : Effect → Option Value
  | .respond response => some response
  | .answer id result => some (ExactJSON.RPC.response id (.ok result))
  | .notify method params => some (notification method params)
  | .perform .. | .relay .. => none

/-- The tickets of the requests effects perform for the calls of a line, in order. -/
@[expose]
def tickets (effects : List Effect) : List Nat :=
  effects.filterMap fun
    | .perform (.call ticket) .. => some ticket
    | _ => none

/-- The responses to lines among effects, in order. -/
@[expose]
def responses (effects : List Effect) : List Value :=
  effects.filterMap fun
    | .respond response => some response
    | _ => none

/-- **The responses a connection writes to a line**, of the connection whose transition is `step`,
at `s`, reading the line as `read`, each request it performs for the line's calls answering with
what `results` of its ticket found and shows, in the order `order` gives: those of the step that
reads the line, then those of the steps that hear each of the line's performs answer, one at a
time, in that order. -/
@[expose]
def Responses {σ : Type} (step : σ → Event → σ × List Effect) (s : σ)
    (read : Except ExactJSON.ReadError Value) (results : Nat → Api.Found × Shows)
    (order : List Nat) : List Value :=
  (order.foldl
      (fun (acc : σ × List Value) ticket =>
        ((step acc.1 (.answered (.call ticket) (results ticket).1 (results ticket).2)).1,
          acc.2 ++
            responses
              (step acc.1 (.answered (.call ticket) (results ticket).1 (results ticket).2)).2))
      ((step s (.received read)).1, responses (step s (.received read)).2)).2

/-- **The state a connection reaches**: the state it holds after hearing `evs`, in order, from its
first state `init`, given its transition `step`. -/
@[expose]
def reach {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (evs : List Event) : σ :=
  evs.foldl (fun s ev => (step s ev).1) init

/-- **The states a connection holds**: `p` holds of every state it reaches from its first state
`init` (`reach`), whatever it hears, given its transition `step`. `serve` starts in `init` and steps
each event it hears in turn, so every state it holds is one of these. -/
@[expose, reducible]
def Reached {σ : Type} (init : σ) (step : σ → Event → σ × List Effect) (p : σ → Prop) : Prop :=
  ∀ evs, p (reach init step evs)

/-- **`serve`'s connection, a machine**: its states, its first state, how a state reads as where its
handshake stands, the subscription open, the records its subscriber was last told, the latest a
listing found, the watches it holds and the name its client gave, and its transition. linger's is
`Linger.App.Serve.impl`. -/
structure Machine where
  /-- The connection's states (`State`). -/
  State : Type
  /-- A connection before any message (`State.init`). -/
  init : State
  /-- Where a connection stands in its handshake (`State.phase`). -/
  phase : State → Phase
  /-- The open subscription, by the id of the request that opened it (`State.subscription`). -/
  subscription : State → Option Id
  /-- The records the subscriber was last told (`State.told`). -/
  told : State → Option (List Record)
  /-- The records the latest listing found (`State.latest`). -/
  latest : State → Option (List Record)
  /-- What the connection holds for the watch with an id (`State.watching`). -/
  watching : State → Id → Option Watch
  /-- The name the client gave in `initialize`, as which the connection performs each request
  (`State.client`). -/
  client : State → String
  /-- How a connection steps on an event (`step`). -/
  step : State → Event → State × List Effect

/-- What `serve` can do, as `initialize`'s result says: the methods it answers and the
notifications it may send. -/
structure Abilities where
  /-- The methods it answers. -/
  methods : List String
  /-- The notifications it may send. -/
  notifications : List String
  deriving DecidableEq, Repr

/-- What `serve` can do as JSON. -/
@[expose]
def Abilities.json (a : Abilities) : Value :=
  .table #[("methods", strings a.methods), ("notifications", strings a.notifications)]

/-- Who the server is: its name, its version and its build, the step of linger's history its
binary was built at. -/
structure Server where
  /-- The build. -/
  build : Nat
  /-- The name. -/
  name : String
  /-- The version. -/
  version : String
  deriving DecidableEq, Repr

/-- Who the server is, as JSON: `{build, name, version}`, the build an integer. -/
@[expose]
def Server.json (p : Server) : Value :=
  .table #[("build", .integer p.build), ("name", .string p.name), ("version", .string p.version)]

/-- `initialize`'s result: what `serve` can do, the protocol version chosen, and who the server is.
-/
structure Welcome where
  /-- What `serve` can do. -/
  capabilities : Abilities
  /-- The protocol version chosen. -/
  protocolVersion : String
  /-- Who the server is. -/
  serverInfo : Server
  deriving DecidableEq, Repr

/-- `initialize`'s result as JSON. -/
@[expose]
def Welcome.json (w : Welcome) : Value :=
  .table
    #[("capabilities", w.capabilities.json), ("protocolVersion", .string w.protocolVersion),
      ("serverInfo", w.serverInfo.json)]

/-- What `initialize`'s result says: the protocol version chosen, the server, `linger` at its
version and its build, and its capabilities, the methods it answers and the notifications it may
send. -/
@[expose]
def Welcome.of (version linger : String) (build : Nat) : Welcome :=
  { capabilities :=
      { methods := "initialize" :: methods.map (·.1) ++ ["sessions/unsubscribe", "session/input"]
        notifications :=
          ["sessions/changed", "session/screen/changed", "session/history/changed",
            "session/output", "session/table/changed"] }
    protocolVersion := version, serverInfo := { build, name := "linger", version := linger } }

/-- **The result of `initialize`**: the protocol version chosen, the server, `linger` at its
version and its build, and its capabilities, the methods it answers and the notifications it may
send. -/
@[expose]
def welcome (version linger : String) (build : Nat) : Value :=
  (Welcome.of version linger build).json

/-- What a connection may write before it is ready: a response whose results are each the result
of `initialize`, and whose other answers are errors. -/
@[expose]
def Effect.Negotiating : Effect → Prop
  | .respond response =>
    ∀ result ∈ results response, ∃ version linger build, result = welcome version linger build
  | _ => False

/-- Whether an effect answers the request with this id: a response to it, or performing a request
for a line's call, whose reply the line's response gives, or for the subscription the id names. -/
@[expose]
def Effect.Answers (id : Id) : Effect → Prop
  | .respond response => ∃ answer, response = ExactJSON.RPC.response id answer
  | .perform (.call _) .. => True
  | .perform (.stream opened) .. => opened = id
  | .answer .. | .notify .. | .relay .. => False

/-- A wrong part: a connection that answers every request object at once with an empty result,
whatever its handshake says, and otherwise steps as `step` does. -/
@[expose]
def eager {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, _, _) => (s, [.respond (ExactJSON.RPC.response id (.ok .null))])
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that performs every request as the command line, `cli`, whatever
name its client gave, and otherwise steps as `step` does. -/
@[expose]
def asCli {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.map fun
      | .perform asker method request input _ => .perform asker method request input "cli"
      | e => e)

/-- A wrong part: a connection that sends an update each time the writer is free, whether or not
a subscription is open or anything changed, and otherwise steps as `step` does. -/
@[expose]
def chatty {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => ((step s .writable).1, [.notify "sessions/changed" (.table #[])])
  | ev => step s ev

/-- A wrong part: a connection that queues each listing's records as an update when it comes,
whether or not the writer is free, and otherwise steps as `step` does. -/
@[expose]
def queued {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .sampled records =>
    ((step s (.sampled records)).1,
      (step s (.sampled records)).2 ++
        [.notify "sessions/changed"
            (.table #[("records", .array (records.map Record.json).toArray)])])
  | ev => step s ev

/-- A wrong part: a connection that answers a line that is no JSON text with JSON-RPC's parse
error without its data, where reading stopped and why, and otherwise steps as `step` does. -/
@[expose]
def dataless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.error e) =>
    (s,
      [.respond
          (ExactJSON.RPC.response .null
            (.error { ExactJSON.RPC.parseError e with data? := none }))])
  | ev => step s ev

/-- A wrong part: a connection that answers each value of a batch as a line of its own, and
otherwise steps as `step` does. -/
@[expose]
def oneByOne {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok (.array items)) =>
    items.toList.foldl
      (fun (acc : σ × List Effect) item =>
        ((step acc.1 (.received (.ok item))).1, acc.2 ++ (step acc.1 (.received (.ok item))).2))
      (s, [])
  | ev => step s ev

/-- **A connection negotiates before it acts, and notifies only subscriptions open**, of the
connection whose calls `reader` reads, whose first state is `init`, whose states read as `phase`,
`subscription` and `watching` and whose transition is `step`, at `s` hearing `ev`: it starts before
its handshake; until it is ready it writes nothing but responses whose only results are
`initialize`'s, and performs nothing; it is ready only once the client sent `initialized`, a
notification of its own, after `initialize` was answered; `initialize`'s result goes only to
`initialize`, a request of its own, with the version the client asked for, one it speaks; it
answers or performs every request of its own; each notification names a subscription open, of its
kind; it relays messages only to an attach or a table open and writable, so that a read-only one
types nothing; the sessions table opens only by its
`sessions/subscribe`, a request of its own, which opens it in a ready connection, and a watch only
by its request of its own; and `sessions/unsubscribe` closes the subscription it names. -/
@[expose]
def Negotiated {σ : Type} (reader : FromValue Method) (init : σ) (phase : σ → Phase)
    (subscription : σ → Option Id) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : Prop :=
  phase init = .fresh ∧
    ((∀ version, phase s ≠ .ready version) → ∀ e ∈ (step s ev).2, e.Negotiating) ∧
    (∀ version,
      phase (step s ev).1 = .ready version →
        phase s = .ready version ∨
          phase s = .negotiated version ∧
            ∃ v params,
              ev = .received (.ok v) ∧
                ExactJSON.RPC.request? v = some (none, "initialized", params)) ∧
    (∀ id version linger build,
      Effect.respond (ExactJSON.RPC.response id (.ok (welcome version linger build))) ∈
          (step s ev).2 →
        version ∈ versions ∧
          ∃ v params capabilities clientInfo,
            ev = .received (.ok v) ∧
              ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
              reader.fromValue? (.table #[("initialize", params)]) =
                .ok (.initialize capabilities clientInfo version)) ∧
    (∀ v id method params,
      ev = .received (.ok v) →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        ∃ e ∈ (step s ev).2, e.Answers id) ∧
    (∀ e ∈ (step s ev).2,
      ∀ method params,
        e = .notify method params →
          ∃ id,
            member? "subscription" params = some id.value ∧
              (method = "sessions/changed" ∧ subscription s = some id ∨
                method = "session/screen/changed" ∧
                  (∃ told latest, watching s id = some (.screen told latest)) ∨
                method = "session/history/changed" ∧
                  (∃ pending, watching s id = some (.history pending)) ∨
                method = "session/output" ∧
                  ((∃ readOnly, watching s id = some (.attaching readOnly)) ∨
                    ∃ readOnly decoder pending,
                      watching s id = some (.stream readOnly decoder pending)) ∨
                method = "session/table/changed" ∧
                  ∃ readOnly version told latest,
                    watching s id = some (.table readOnly version told latest))) ∧
    (∀ e ∈ (step s ev).2,
      ∀ id messages,
        e = .relay id messages →
          (∃ decoder pending, watching s id = some (.stream false decoder pending)) ∨
            ∃ version told latest, watching s id = some (.table false version told latest)) ∧
    (∀ id,
      subscription (step s ev).1 = some id →
        subscription s = some id ∨
          ∃ v params version,
            phase s = .ready version ∧
              ev = .received (.ok v) ∧
              ExactJSON.RPC.request? v = some (some id, "sessions/subscribe", params)) ∧
    (∀ id version,
      phase s = .ready version →
        ev = .received (.ok (request id "sessions/subscribe" (.table #[]))) →
        subscription (step s ev).1 = some id) ∧
    (∀ id other version,
      phase s = .ready version →
        subscription s = some id →
        ev = .received (.ok (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩))) →
        subscription (step s ev).1 = none) ∧
    (∀ id,
      (watching (step s ev).1 id).isSome →
        (watching s id).isSome ∨
          ∃ v params version,
            phase s = .ready version ∧
              ev = .received (.ok v) ∧
              (ExactJSON.RPC.request? v = some (some id, "session/screen", params) ∨
                ExactJSON.RPC.request? v = some (some id, "session/history", params) ∨
                ExactJSON.RPC.request? v = some (some id, "session/attach", params) ∨
                ExactJSON.RPC.request? v = some (some id, "session/table", params))) ∧
    ∀ id other version,
      phase s = .ready version →
        (watching s id).isSome →
        ev = .received (.ok (request other "sessions/unsubscribe" (Subscription.json ⟨id⟩))) →
        watching (step s ev).1 id = none

/-- **`serve` speaks JSON-RPC 2.0**, given what it reads and writes as JSON, `J`, whose `reader`
reads a method's call, whose `readLine` reads a line and whose `result` gives its results, JSON's
reader of any spelling, nested at most a depth deep, its connection, `M` (`Machine`), its first
state, how its states read as a phase, a subscription and watches, and its transition, linger's
version and the command line `C`, whose build is this binary's: it reads methods lawfully
(`ExactJSON.LawfulValue`); it reads a line's JSON text in any spelling, nested at most
`Listing.depth` deep; and at every state it holds (`Reached`), a line that holds no call it reads
gets the response JSON-RPC gives it (`respondIn`) and changes nothing; a line that opens no
subscription gets, once the requests it performs answered, one at a time in any order, the response
JSON-RPC gives it with an answer for each of its calls, the results of those requests among them, in
order; it negotiates before it acts and notifies only subscriptions open (`Negotiated`); and before
its handshake, `initialize`, a request of its own with a version it speaks and a clean client name,
gets the welcome that names that version, linger's version and this build. -/
@[expose, reducible]
def IsJsonRpc (J : Json) (valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value)
    (M : Machine) (versionNumber : String) (C : Cli) : Prop :=
  @ExactJSON.LawfulValue Method ⟨Method.json⟩ J.reader ∧
    J.readLine = valueRead Linger.Display.Listing.depth ∧
    Reached M.init M.step
      (fun s =>
        ∀ read,
          Calls J.reader read = [] →
            M.step s (.received read) =
              (s, (respondIn J.reader read []).toList.map Effect.respond)) ∧
    Reached M.init M.step
      (fun s =>
        ∀ read (results : Nat → Api.Found × Shows) (order : List Nat),
          (∀ id method request input client,
              Effect.perform (.stream id) method request input client ∉
                (M.step s (.received read)).2) →
            order.Perm (tickets (M.step s (.received read)).2) →
            ∃ answers : List (Except ExactJSON.RPC.Error Value),
              answers.length = (Calls J.reader read).length ∧
                ((tickets (M.step s (.received read)).2).map fun ticket =>
                      (.ok (J.result (results ticket).1 (results ticket).2) :
                        Except ExactJSON.RPC.Error Value)).Sublist
                  answers ∧
                Responses M.step s read results order = (respondIn J.reader read answers).toList) ∧
    Reached M.init M.step
      (fun s => ∀ ev, Negotiated J.reader M.init M.phase M.subscription M.watching M.step s ev) ∧
    Reached M.init M.step
      (fun s =>
        ∀ id (asked : Initialize),
          M.phase s = .fresh →
            asked.protocolVersion ∈ versions →
            ClientName asked.clientInfo.name →
            (M.step s (.received (.ok (request id "initialize" asked.json)))).2 =
              [.respond
                  (ExactJSON.RPC.response id
                    (.ok (welcome asked.protocolVersion versionNumber C.build)))])

/-- **A screen's table is exact**, of the connection whose states read as `watching`, whose
transition is `step`, whose results are `result` and whose updates are `changes`, at `s` for the
watch `id`: a screen's first look answers its request with the whole screen, which its subscriber
then holds; a later look sends nothing and replaces the latest screen, keeping what the subscriber
was told; a free writer sends exactly the changes, when the latest screen differs from what the
subscriber was told, and has then told it; and the changes from `told` to `latest` are exact
(`Screen.Exact`). -/
@[expose]
def ScreenTable {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (changes : Screen → Screen → Screen.Update) (s : σ)
    (id : Id) (told latest screen : Screen) (left : Log Line) : Prop :=
  (watching s id = some (.asked false) →
      (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen screen screen)) ∧
    (watching s id = some (.screen told latest) →
      (step s (.watched id screen left)).2 = [] ∧
        watching (step s (.watched id screen left)).1 id = some (.screen told screen) ∧
        (step s (.flush id)).2 =
          (if told = latest then []
          else [.notify "session/screen/changed" (Screen.update id (changes told latest))]) ∧
        watching (step s (.flush id)).1 id = some (.screen latest latest)) ∧
    Screen.Exact told latest (changes told latest)

/-- A wrong part: a connection that forgets how many lines a watch's look dropped, and otherwise
steps as `step` does. -/
@[expose]
def uncounted {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .watched id screen left => step s (.watched id screen { left with dropped := 0 })
  | ev => step s ev

/-- **A history's log counts what it drops**, of the connection whose states read as `watching`,
whose transition is `step` and whose results are `result`, at `s` for the watch `id`: a history's
first look answers its request, and it and each later look, which sends nothing, leave a log whose
reading masks what the log read before, then what the look's log of the lines that left reads
(`Log.Masks`), so every line dropped on the way is a counted gap; and a free writer sends the log
when it holds a line or a drop, and then holds none. -/
@[expose]
def HistoryLog {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (s : σ) (id : Id) (pending : Log Line) (screen : Screen)
    (left : Log Line) : Prop :=
  (watching s id = some (.asked true) →
      (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
        ∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads left.reads) ∧
    (watching s id = some (.history pending) →
      (step s (.watched id screen left)).2 = [] ∧
        (∃ kept,
          watching (step s (.watched id screen left)).1 id = some (.history kept) ∧
            Log.Masks kept.reads (pending.reads ++ left.reads)) ∧
        (step s (.flush id)).2 =
          (if pending.tail = [] ∧ pending.dropped = 0 then []
          else [.notify "session/history/changed" (Log.update id pending)]) ∧
        watching (step s (.flush id)).1 id = some (.history {}))

/-! ## A session's screen as serve-table 1's frames

A client that draws grids follows a session's screen as serve-table 1's table: `session/table`
attaches to it as `attach` does with no command, writable unless asked to be read-only, and each
update of the table, `session/table/changed`, is a frame, its params serve-table 1's with the
subscription it updates, by the id of the request that opened it, and, on its last, `closed`, how
the table ended. The k-th frame carries k. A reader that does not read gets the latest frame when it
reads, never a backlog: the writer sends a frame only when it is free. `session/input` and
`session/resize` naming a writable table by its subscription carry its keys and its size to the
session's daemon, as an attach client's terminal does; a read-only table, as a read-only attach,
refuses them (`readOnlyRefused`). -/

namespace Table

/-- A colour as JSON: `null` for the pane's own, an index, or `[R, G, B]`. -/
@[expose]
def Color.json : Color → Value
  | .own => .null
  | .index i => .integer i.toNat
  | .rgb r g b => .array #[.integer r.toNat, .integer g.toNat, .integer b.toNat]

/-- A pen as JSON: `[FG, BG, ATTRS]`. -/
@[expose]
def Pen.json (p : Pen) : Value := .array #[p.fg.json, p.bg.json, .integer p.attrs]

/-- A cell as JSON: `[WIDTH, SCALAR, ...]`. -/
@[expose]
def Cell.json (c : Cell) : Value :=
  .array (Value.integer c.width :: c.scalars.map fun ch => Value.integer ch.toNat).toArray

/-- A run as JSON: `[PEN, [CELL, ...]]`. -/
@[expose]
def Span.json (s : Span) : Value := .array #[s.pen.json, .array (s.cells.map Cell.json).toArray]

/-- A row a frame carries as JSON: `[INDEX, [SPAN, ...]]`. -/
@[expose]
def rowJson (row : Nat × List Span) : Value :=
  .array #[.integer row.1, .array (row.2.map Span.json).toArray]

/-- A frame's members before `subscription`, by increasing key: the cursor, `[Y, X, SHOWN]`, the
rows it carries and its size, `[ROWS, COLS]`. -/
@[expose]
def Frame.head (f : Frame) : List (String × Value) :=
  [("cursor", .array #[.integer f.cursor.y, .integer f.cursor.x, .boolean f.cursor.visible]),
    ("rows", .array (f.changed.map rowJson).toArray),
    ("size", .array #[.integer f.rows, .integer f.cols])]

/-- A frame's members after `subscription`: the title, its scalars, and the frame's number. -/
@[expose]
def Frame.tail (f : Frame) : List (String × Value) :=
  [("title", .array (f.title.toList.map fun ch => Value.integer ch.toNat).toArray),
    ("version", .integer f.version)]

/-- **A frame as JSON**: serve-table 1's `screen/changed` params, by increasing key. -/
@[expose]
def Frame.json (f : Frame) : Value := .table (f.head ++ f.tail).toArray

/-- **The params of `session/table/changed`**: the frame's members, the subscription it updates, by
the id of the request that opened it, and, on its last update, how the table ended. -/
@[expose]
def update (id : Id) (f : Frame) (closed : Option Result) : Value :=
  .table
    (optional "closed" Result.json closed ++ f.head ++ [("subscription", id.value)] ++
        f.tail).toArray

end Table

/-- **A table follows its screen exactly, in numbered frames**, of the connection whose states read
as `watching`, whose transition is `step`, whose results are `result` and whose frames are
`changes`, where `answerOf` gives the answer of what a table found and `code` an answer's code, at
`s`, for every table `id`, read-only or not: a table's first look answers its request, and its
subscriber holds no grid yet; a later look sends nothing and replaces the latest grid, keeping what
the subscriber holds; a free writer sends, when the latest grid is not what the subscriber holds,
the next frame, numbered one past the last, after which the subscriber holds the latest grid; when
its connection to the session ends, its parting, the table is read-only from then on, and the last
grid the session's program left, when the parting carries it, is its latest look, which answers
the request of one not yet opened, so that its end is a frame of that grid; when the table ends,
one not yet opened answers its request with what it found, and an open one sends the next frame as
its last update, whose `closed` gives the answer and the code of what it found, and the connection
holds it no more; and the frame `changes` gives is numbered as asked and exact from what the
subscriber holds to the latest grid (`Table.Exact`), each grid with as many rows as it says, so
that a subscriber that applies every frame it was sent by serve-table 1's rule
(`Table.Grid.apply`), from no grid, holds the latest grid sent. -/
@[expose]
def TableFollows {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (answerOf : Api.Found → Os.Answer)
    (code : Os.Answer → UInt32) (changes : Nat → Option Table.Grid → Table.Grid → Table.Frame)
    (s : σ) : Prop :=
  ∀ (id : Id) (readOnly : Bool) (version : Nat) (told : Option Table.Grid)
    (latest grid : Table.Grid) (found : Api.Found) (said : Log String),
    (watching s id = some (.tabling readOnly) →
        (step s (.tabled id grid)).2 = [.answer id (result .done {})] ∧
          watching (step s (.tabled id grid)).1 id = some (.table readOnly 0 none grid) ∧
          (step s (.parted id (some grid))).2 = [.answer id (result .done {})] ∧
          watching (step s (.parted id (some grid))).1 id = some (.table true 0 none grid) ∧
          (step s (.parted id none)).2 = [] ∧
          watching (step s (.parted id none)).1 id = some (.tabling true) ∧
          (∃ shows, (step s (.unwatched id found said)).2 = [.answer id (result found shows)]) ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.table readOnly version told latest) →
        (step s (.tabled id grid)).2 = [] ∧
          watching (step s (.tabled id grid)).1 id = some (.table readOnly version told grid) ∧
          (step s (.parted id (some grid))).2 = [] ∧
          watching (step s (.parted id (some grid))).1 id = some (.table true version told grid) ∧
          (step s (.parted id none)).2 = [] ∧
          watching (step s (.parted id none)).1 id = some (.table true version told latest) ∧
          (step s (.flush id)).2 =
            (if told = some latest then []
            else
              [.notify "session/table/changed"
                  (Table.update id (changes (version + 1) told latest) none)]) ∧
          watching (step s (.flush id)).1 id =
            (if told = some latest then some (.table readOnly version told latest)
            else some (.table readOnly (version + 1) (some latest) latest)) ∧
          (∃ closed : Result,
            (step s (.unwatched id found said)).2 =
                [.notify "session/table/changed"
                    (Table.update id (changes (version + 1) told latest) (some closed))] ∧
              closed.answer = answerName (answerOf found) ∧
              closed.code = (code (answerOf found)).toNat) ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (changes (version + 1) told latest).version = version + 1 ∧
      (latest.lines.length = latest.rows →
        (∀ g, told = some g → g.lines.length = g.rows) →
        Table.Exact told latest (changes (version + 1) told latest))

/-- A wrong part: a step that parts a table as if its session's program left no grid, whatever its
parting carries, and otherwise steps as `step` does. -/
@[expose]
def Table.gridless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id _ => step s (.parted id none)
  | ev => step s ev

/-- `session/input` of the keys `data` encodes in base64, for the attach or the table `key` names,
as the request `n`, alone on its line. -/
@[expose]
def typing (n key : Id) (data : String) : Event :=
  .received (.ok (request n "session/input" (Keys.json { data, subscription := key })))

/-- `session/resize` of the attach or the table `key` names to `cols` columns and `rows` rows, as
the request `n`, alone on its line. -/
@[expose]
def sizing (n key : Id) (cols rows : Nat) : Event :=
  .received (.ok (request n "session/resize" (Sized.json { cols, rows, subscription := key })))

/-- A size `session/resize` takes, one the emulator keeps as it is: from 1 to 1000 columns and
rows, as serve-table 1 bounds a screen's. -/
@[expose]
def Sizable (cols rows : Nat) : Prop := 1 ≤ cols ∧ cols ≤ 1000 ∧ 1 ≤ rows ∧ rows ≤ 1000

/-- Whether a watch converses with its session's daemon, an attach's stream or a table once its
request is answered, and then whether it is read-only; none for any other watch, one not answered
yet included. -/
@[expose]
def Watch.converses : Watch → Option Bool
  | .stream readOnly _ _ => some readOnly
  | .table readOnly _ _ _ => some readOnly
  | _ => none

/-- **A control's answer means what happened**, of the connection whose states read as `watching`,
whose transition is `step` and whose results are `result`, at `s`, for every attach or table
`key` names and every request `n`: `session/input` of base64 that decodes to `bytes`, and
`session/resize` of a size from 1 to 1000 each way, are answered `done` exactly when the attach or
the table converses writable (`Watch.converses`), and then only after the connection it converses
over is handed their messages, the keys exactly, in input frames, and the size; a read-only one
refuses them (`readOnlyRefused`), and one that does not converse, not answered yet or none, refuses
them as naming no subscription (`noSuchSubscription`), each handing its connection nothing; a size
past 1 to 1000 is refused as no size `serve` takes (`sizeRange`); and once the connection it
converses over parted, it converses read-only, so nothing is answered `done` that cannot reach
its session. -/
@[expose]
def ControlsReach {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (s : σ) : Prop :=
  ∀ (key n : Id) (data : String) (bytes : List UInt8) (cols rows : Nat),
    (Base64.decode data.toList = some bytes →
        ((watching s key).bind Watch.converses = some false →
            ∃ chunks : List (List UInt8),
              (step s (typing n key data)).2 =
                  [.relay key (chunks.map Session.Wire.Msg.input),
                    .respond (ExactJSON.RPC.response n (.ok (result .done {})))] ∧
                chunks.flatten = bytes) ∧
          ((watching s key).bind Watch.converses = some true →
            (step s (typing n key data)).2 =
              [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))]) ∧
          ((watching s key).bind Watch.converses = none →
            (step s (typing n key data)).2 =
              [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))])) ∧
      (Sizable cols rows →
        ((watching s key).bind Watch.converses = some false →
            (step s (sizing n key cols rows)).2 =
              [.relay key [.resize cols.toUInt32 rows.toUInt32],
                .respond (ExactJSON.RPC.response n (.ok (result .done {})))]) ∧
          ((watching s key).bind Watch.converses = some true →
            (step s (sizing n key cols rows)).2 =
              [.respond (ExactJSON.RPC.response n (.error readOnlyRefused))]) ∧
          ((watching s key).bind Watch.converses = none →
            (step s (sizing n key cols rows)).2 =
              [.respond (ExactJSON.RPC.response n (.error noSuchSubscription))])) ∧
      (¬Sizable cols rows →
        (step s (sizing n key cols rows)).2 =
          [.respond (ExactJSON.RPC.response n (.error (ExactJSON.RPC.invalidParams sizeRange)))]) ∧
      ((watching s key).bind Watch.converses ≠ none →
        (step s (.parted key none)).2 = [] ∧
          (watching (step s (.parted key none)).1 key).bind Watch.converses = some true)

/-- A wrong part: a step that hands no attach's or table's connection anything, and otherwise
steps as `step` does. -/
@[expose]
def unrelayed {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect := ((step s ev).1,
    (step s ev).2.filter fun
      | .relay .. => false
      | _ => true)

/-- A wrong part: a step that hands the connection of the attach or the table a `session/input`
names its keys whatever the attach or the table, a read-only one included, and otherwise steps as
`step` does. -/
@[expose]
def typesAlways {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (_, "session/input", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of?,
        member? "data" params with
      | some key, some (.string data) =>
        match Base64.decode data.toList with
        | some bytes =>
          ((step s (.received (.ok v))).1,
            .relay key [.input bytes] :: (step s (.received (.ok v))).2)
        | none => step s (.received (.ok v))
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-! ## A session's terminal as bytes

A client that is a terminal follows a session as an attach client does: `session/attach` attaches
to it writable, as `attach` does, and each update of its stream, `session/output`, carries in base64
bytes its daemon sent the attach, its repaint, then its output as it comes, in order, every one,
with nothing else. `session/input`, `session/resize` and `session/detach`, each naming the attach
by its subscription, carry its keys, its terminal's size and its leaving to the daemon, as an
attach client's terminal does. A reader that does not read is cut off as an attach client is:
`serve` reads the attach's connection no further while what waits for its subscriber passes a
bound, so the daemon, which owes a client no more than its cap, cuts the connection, and the
stream's last update says so. -/

/-- **An update of an attach's stream carries `bytes`**: its params name the subscription `id`, and
their `data` is text that decodes as base64 (`Base64.decode`) to exactly those bytes. -/
@[expose]
def Carries (id : Id) (bytes : List UInt8) (params : Value) : Prop :=
  member? "subscription" params = some id.value ∧
    ∃ text, member? "data" params = some (.string text) ∧ Base64.decode text.toList = some bytes

/-- **What one read of an attach's connection does**, for the attach `id`, read-only or not, whose
connection's frames `dec` has read so far and whose subscriber `pending` waits for, when it took
`bytes`, of which `feed` decodes messages as an attach client decodes them: when the connection's
framing breaks, where an attach client writes nothing of the read and loses its connection, it
sends one last update, which carries what waited and `closed`, and holds the attach no more; when
one of the messages ends the attach (`Wire.Msg.ends`), it sends one last update, which carries
what waited and the bytes an attach client writes of the messages (`Wire.shown`), and `closed`,
and holds the attach no more; otherwise it sends nothing and holds the attach open, read-only as it
was, its decoder past them and those bytes waiting after what waited. -/
@[expose]
def Streamed (readOnly : Bool)
    (feed : Session.Wire.Decoder → List UInt8 → Session.Wire.Decoder × List Session.Wire.Msg)
    (id : Id) (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (sent : List Effect)
    (after : Option Watch) : Prop :=
  if (feed dec bytes).1.errored then
    after = none ∧
      ∃ params,
        sent = [.notify "session/output" params] ∧
          Carries id pending params ∧ (member? "closed" params).isSome
  else
    if (feed dec bytes).2.any Session.Wire.Msg.ends then
      after = none ∧
        ∃ params,
          sent = [.notify "session/output" params] ∧
            Carries id (pending ++ Session.Wire.shown (feed dec bytes).2) params ∧
            (member? "closed" params).isSome
    else
      sent = [] ∧
        after =
          some
            (.stream readOnly (feed dec bytes).1 (pending ++ Session.Wire.shown (feed dec bytes).2))

/-- **An attach's stream is exact, for every session an attach reaches**, of the connection whose
states read as `watching`, whose transition is `step` and whose results are `result`, at `s` for
the attach `id`, where `feed` decodes what a daemon sends as an attach client decodes it, `paint`
frames a screen an attach shows, `answerOf` gives the answer of what an attach found and `code` an
answer's code. A live session's reads are its daemon's, a saved one's those of the daemon that
resumes it, as `attach` resumes it (`Recovery.visit`), and a remote one's the frames its host's
stream is relayed as (`Remote.Relays`); an ended one shows its final screen as one read, and then
ends, having found how its program ended. The first read of the attach's connection answers its
request, and every read is `Streamed`, so its subscriber gets the bytes an attach client writes of
what the daemon sent, the repaint and the output after it, in order, every one and nothing else; a
shown screen's read answers the request and leaves exactly the screen's bytes waiting; a free
writer sends what waits, as one update without `closed`, when anything waits, and then nothing
waits; and when the attach ends, having found `found`, one not yet opened answers its request with
what it found, and an open one sends one last update, which carries what waits and `closed`, whose
answer and code are those of what it found, and the connection holds it no more. -/
@[expose]
def AttachStream {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (result : Api.Found → Shows → Value) (answerOf : Api.Found → Os.Answer)
    (code : Os.Answer → UInt32) (paint : List UInt8 → List UInt8)
    (feed : Session.Wire.Decoder → List UInt8 → Session.Wire.Decoder × List Session.Wire.Msg)
    (s : σ) (id : Id) (dec : Session.Wire.Decoder) (pending bytes screen : List UInt8)
    (found : Api.Found) (said : Log String) : Prop :=
  ∀ readOnly,
    (watching s id = some (.attaching readOnly) →
        (∃ rest,
            (step s (.read id bytes)).2 = .answer id (result .done {}) :: rest ∧
              Streamed readOnly feed id {} [] bytes rest
                (watching (step s (.read id bytes)).1 id)) ∧
          (step s (.read id (paint screen))).2 = [.answer id (result .done {})] ∧
          watching (step s (.read id (paint screen))).1 id = some (.stream readOnly {} screen) ∧
          (∃ shows, (step s (.unwatched id found said)).2 = [.answer id (result found shows)]) ∧
          watching (step s (.unwatched id found said)).1 id = none) ∧
      (watching s id = some (.stream readOnly dec pending) →
        Streamed readOnly feed id dec pending bytes (step s (.read id bytes)).2
            (watching (step s (.read id bytes)).1 id) ∧
          (pending = [] → (step s (.flush id)).2 = []) ∧
          (pending ≠ [] →
            ∃ params,
              (step s (.flush id)).2 = [.notify "session/output" params] ∧
                Carries id pending params ∧ member? "closed" params = none) ∧
          watching (step s (.flush id)).1 id = some (.stream readOnly dec []) ∧
          (∃ (params : Value) (closed : Result),
            (step s (.unwatched id found said)).2 = [.notify "session/output" params] ∧
              Carries id pending params ∧
              member? "closed" params = some closed.json ∧
              closed.answer = answerName (answerOf found) ∧
              closed.code = (code (answerOf found)).toNat) ∧
          watching (step s (.unwatched id found said)).1 id = none)

/-- A wrong part: a shown screen read as its bytes, unframed, which an attach client's decoder
reads as frames. -/
@[expose]
def unframed (screen : List UInt8) : List UInt8 := screen

/-- A wrong part: the answer `done`, whatever an attach found. -/
@[expose]
def doneAnyway (_ : Api.Found) : Os.Answer := .done

/-- A wrong part: a connection whose attach drops what its first read took, the bytes that open
the daemon's repaint, and otherwise steps as `step` does. -/
@[expose]
def unpainted {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .read id bytes =>
    match watching s id with
    | some (.attaching _) => step s (.read id [])
    | _ => step s (.read id bytes)
  | ev => step s ev

/-! ## Wrong connections

Each kill of a headline over `serve`'s connection changes its transition to a wrong part above. -/

/-- A wrong connection: one that answers every request object at once with an empty result
(`eager`). -/
@[expose]
def Machine.eager (M : Machine) : Machine := { M with step := Serve.eager M.step }

/-- A wrong connection: one that performs every request as the command line (`asCli`). -/
@[expose]
def Machine.asCli (M : Machine) : Machine := { M with step := Serve.asCli M.step }

/-- A wrong connection: one that sends an update each time the writer is free (`chatty`). -/
@[expose]
def Machine.chatty (M : Machine) : Machine := { M with step := Serve.chatty M.step }

/-- A wrong connection: one that queues each listing's records as an update when it comes
(`queued`). -/
@[expose]
def Machine.queued (M : Machine) : Machine := { M with step := Serve.queued M.step }

/-- A wrong connection: one that answers a line that is no JSON text with JSON-RPC's parse error
without its data (`dataless`). -/
@[expose]
def Machine.dataless (M : Machine) : Machine := { M with step := Serve.dataless M.step }

/-- A wrong connection: one that answers each value of a batch as a line of its own
(`oneByOne`). -/
@[expose]
def Machine.oneByOne (M : Machine) : Machine := { M with step := Serve.oneByOne M.step }

/-- A wrong connection: one that forgets how many lines a watch's look dropped (`uncounted`). -/
@[expose]
def Machine.uncounted (M : Machine) : Machine := { M with step := Serve.uncounted M.step }

/-- A wrong connection: one that parts a table as if its session's program left no grid
(`Table.gridless`). -/
@[expose]
def Machine.gridless (M : Machine) : Machine := { M with step := Table.gridless M.step }

/-- A wrong connection: one that hands no attach's or table's connection anything
(`unrelayed`). -/
@[expose]
def Machine.unrelayed (M : Machine) : Machine := { M with step := Serve.unrelayed M.step }

/-- A wrong connection: one that hands an attach's or a table's connection the keys a
`session/input` names, a read-only one's included (`typesAlways`). -/
@[expose]
def Machine.typesAlways (M : Machine) : Machine := { M with step := Serve.typesAlways M.step }

/-- A wrong connection: one whose attach drops what its first read took (`unpainted`). -/
@[expose]
def Machine.unpainted (M : Machine) : Machine :=
  { M with step := Serve.unpainted M.watching M.step }

/-! ## Remote hosts through `serve`

A command reaches a remote session as any client reaches linger: it runs `serve` on the session's
host, through the host's transport, shakes hands with it, and calls the method of the request the
host performs there (`Remote.asked`), so a remote session is a session, the host's linger doing what
the command line does there, and the command finds what the host answered (`Remote.Answered`), and
says what the host said as its host's. A host whose `serve` does not shake hands, as a linger from
before `serve` answers a command line it does not take, with a usage answer (`Remote.Usage`), is
refused, saying so, and `ls -r`, which calls `sessions/list` of each host, lists it as a host that
does not answer, saying why. A remote attach is an attach client's conversation with the host's
`session/attach`: linger relays each update of its stream to the client as the frames of the bytes
it carries (`Remote.Relays`), and each key the client types as one `session/input`. -/

/-- **The request a host performs for one of a request's targets**, the session `name` there, with
the standard input the command line has, `input`: the same request, its target `name` alone, a
listing's as records (`--porcelain`), and `send`'s input as the bytes it delivers, which
`session/send` carries; none for a request no method performs on one session, `ls` of every
session, its counts or a save, `serve`, and `serve-table`, whose table reaches a host's session
through the host's `session/table`, and for one no command line is: a read-only attach with
a command, a size `resize` does not take and a `wait` of a name that starts with `-`. -/
@[expose]
def Remote.asked (request : Api.Request) (name : String) (input : List UInt8) :
    Option (Api.Request × List UInt8) :=
  match request with
  | .attach readOnly _ command =>
    if readOnly = true ∧ command ≠ [] then none else some (.attach readOnly name command, [])
  | .list (.named _ _) => some (.list (.named true [name]), [])
  | .list _ => none
  | .start _ program args => some (.start name program args, [])
  | .resume _ => some (.resume name, [])
  | .send _ (.text words) => some (.send name .stdin, (String.intercalate " " words).toUTF8.toList)
  | .send _ .stdin => some (.send name .stdin, input)
  | .detach _ => some (.detach name, [])
  | .kill _ => some (.kill name, [])
  | .rename _ new => some (.rename name new, [])
  | .capture history _ => some (.capture history name, [])
  | .resize _ cols rows =>
    if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
      some (.resize name cols rows, [])
    else none
  | .wait _ => if name.startsWith "-" = true then none else some (.wait [name], [])
  | .upgrade _ => some (.upgrade [name], [])
  | .serve | .serveTable .. => none

/-- The member `key` of the first message among `messages` whose `id` is the integer `n`, and that
has one. -/
@[expose]
def Remote.answerOf (messages : List Value) (n : Int) (key : String) : Option Value :=
  (messages.find? fun message =>
        (member? "id" message).bind ExactJSON.RPC.RequestId.of? == some (.integer n) &&
          (member? key message).isSome).bind
    (member? key)

/-- **A host's `serve` shook hands**: it answered `initialize`, request 1, with its result, exactly
a `Welcome` of a version this linger speaks. -/
@[expose]
def Remote.Shook (messages : List Value) : Prop :=
  ∃ welcome : Welcome,
    Remote.answerOf messages 1 "result" = some welcome.json ∧ welcome.protocolVersion ∈ versions

/-- **What a host answered the call**, request 2, of the answers whose codes `code` gives: its
result, exactly a `Result` whose `answer` and `code` are the answer's name and code, and which shows
`shows`; or, where no result answered it and an error did, as a method a `serve` does not answer or
params it does not take get, the usage answer, showing nothing. -/
@[expose]
def Remote.Answered (code : Os.Answer → UInt32) (messages : List Value) (answer : Os.Answer)
    (shows : Shows) : Prop :=
  (∃ result : Result,
      Remote.answerOf messages 2 "result" = some result.json ∧
        result.answer = answerName answer ∧
        result.code = (code answer).toNat ∧ result.toShows = shows) ∨
    Remote.answerOf messages 2 "result" = none ∧
      (Remote.answerOf messages 2 "error").isSome ∧ answer = .usage ∧ shows = {}

/-- **The records a host's `sessions/list` returned**: it answered the call `done`, showing these
records. -/
@[expose]
def Remote.Lists (code : Os.Answer → UInt32) (messages : List Value) (records : List Record) :
    Prop := ∃ shows, Remote.Answered code messages .done shows ∧ shows.records? = some records

/-- **A host refused `serve` with a usage answer**: it did not shake hands, and its command exited
with the usage answer's status, 2, as the command line of a linger from before `serve` answers a
word it does not take, or its `serve` answered `initialize` with an error, as one that speaks no
version this linger does. -/
@[expose]
def Remote.Usage (messages : List Value) (status : UInt32) : Prop :=
  ¬Remote.Shook messages ∧ (status = 2 ∨ (Remote.answerOf messages 1 "error").isSome)

/-- What a host's `serve` told linger of its call. -/
inductive Remote.Heard where
  /-- It shook hands, and answered the call with this answer, showing this. -/
  | answered (answer : Os.Answer) (shows : Shows)
  /-- It refused `serve` with a usage answer: a linger without `serve`, which linger refuses. -/
  | refused
  /-- It answered nothing linger reads. -/
  | silent

/-- **A remote request is its host's, and its answer the host's, attributed**, of the call linger
makes for a request at the session `name` with the standard input `input`, `call`, how a host's
`serve` reads a method and its params as a call, `reader`, the request it performs of a command
line's call, `perform`, how linger reads what a host's `serve` wrote and its command's exit status,
`heard`, the answers' codes, `code`, what a command finds of a host's answer and what its result
shows, `found`, the answer of what a command finds, `answerOf`, the lines a command says of what the
host `host` said, `said`, and how a name or a line is made clean text, `clean`: the host reads the
call as exactly the request it performs for that session (`Remote.asked`), the request of the
command line's call (`Method.call?`) it reads, none when there is none; linger reads an answer
exactly when the host shook hands and answered the call with it, and a refusal exactly when the host
refused `serve` with a usage answer; what the command finds answers exactly as the host answered;
and the command says each line the host said, in order, as the host's: its name, then the line. -/
@[expose]
def Remote.Exact (call : Api.Request → String → List UInt8 → Option (String × Value))
    (reader : FromValue Method) (perform : Call → Except String (Api.Request × List UInt8))
    (heard : List Value → UInt32 → Remote.Heard) (code : Os.Answer → UInt32)
    (found : Os.Answer → Shows → Api.Found) (answerOf : Api.Found → Os.Answer)
    (said : String → Shows → List String) (clean : String → String) (request : Api.Request)
    (name : String) (input : List UInt8) (messages : List Value) (status : UInt32)
    (answer : Os.Answer) (shows : Shows) (host : String) : Prop :=
  (call request name input).bind
        (fun called =>
          ((reader.fromValue? (.table #[called])).toOption.bind Method.call?).bind fun read =>
            (perform read).toOption) =
      Remote.asked request name input ∧
    (heard messages status = .answered answer shows ↔
      Remote.Shook messages ∧ Remote.Answered code messages answer shows) ∧
    (heard messages status = .refused ↔ Remote.Usage messages status) ∧
    answerOf (found answer shows) = answer ∧
    said host shows = (shows.said?.getD []).map fun text => clean host ++ ": " ++ clean text

/-- **A remote host's rows are exactly what its `sessions/list` returns, named `name@host`**, of
how `heard` reads what a host's `serve` wrote and its command's exit status, how `rows` makes a
host's rows of the records it listed, which names `accept` takes and the answers' codes, `code`:
linger reads records of a host's answer exactly when the host shook hands and its `sessions/list`
returned them (`Remote.Lists`), and the host's rows are its records whose names `accept` takes, in
order, each named `name@host`. -/
@[expose]
def Remote.Rows (heard : List Value → UInt32 → Remote.Heard)
    (rows : String → List Record → List Record) (accept : String → Option String)
    (code : Os.Answer → UInt32) (host : String) (messages : List Value) (status : UInt32)
    (records : List Record) : Prop :=
  ((∃ shows, heard messages status = .answered .done shows ∧ shows.records? = some records) ↔
      Remote.Shook messages ∧ Remote.Lists code messages records) ∧
    (rows host records).map Record.key =
      (records.filter fun record => accept record.key == some record.key).map fun record =>
        record.key ++ "@" ++ host

/-- A wrong part: a reading that takes request 2's result as `done`, listing no records, when its
`answer` says so, whatever request 1 got, and reads any other answer as silent. -/
@[expose]
def Remote.unshaken (messages : List Value) (_ : UInt32) : Remote.Heard :=
  match (Remote.answerOf messages 2 "result").bind (member? "answer") with
  | some (.string "done") => .answered .done { records? := some [] }
  | _ => .silent

/-! ## What linger does as a remote host's client -/

/-- What linger does as the client of a remote host's `serve`: how it writes a remote call, reads
what the host wrote and its command's exit status, finds and says what the host answered and
makes the host's rows of the records it listed, and how it relays the host's attach and writes the
keys typed into it. linger's is `Linger.App.Serve.remote`. -/
structure RemoteClient where
  /-- The method and params of the call that asks a host a request, of the session it names and
  the input it carries, or none when the request takes no remote call (`Remote.call`). -/
  call : Api.Request → String → List UInt8 → Option (String × Value)
  /-- How linger reads what a host's `serve` wrote and its command's exit status
  (`Remote.heard`). -/
  heard : List Value → UInt32 → Remote.Heard
  /-- What a command finds of a host's answer and what it shows (`Remote.found`). -/
  found : Os.Answer → Shows → Api.Found
  /-- The lines a command says of what a host said, each led by the host's name
  (`Remote.said`). -/
  said : String → Shows → List String
  /-- A host's rows, made of the records its `sessions/list` returned (`Remote.rows`). -/
  rows : String → List Record → List Record
  /-- What linger relays to its attach client of a line a host's `serve` writes for an attach
  (`Remote.relay`). -/
  relay : Id → Value → List Session.Wire.Msg
  /-- The params of the `session/input` linger writes of keys typed into an attach
  (`Remote.keys`). -/
  keys : Id → List UInt8 → Value

/-- A wrong remote client: one that reads request 2's result as `done`, listing no records, when its
`answer` says so, whatever request 1 got (`Remote.unshaken`). -/
@[expose]
def RemoteClient.unshaken (R : RemoteClient) : RemoteClient := { R with heard := Remote.unshaken }

/-- A wrong remote client: one whose call of a `detach` asks the host to `kill` the session it
names. -/
@[expose]
def RemoteClient.crossed (R : RemoteClient) : RemoteClient :=
  { R with
    call := fun request name input =>
      R.call (if request.op = .detach then .kill name else request) name input }

/-- **A call names one request and gets one answer**, of what `serve` reads and writes as JSON,
`J`, whose `request?` reads a call's request and input, whose `result` is the result `serve` gives
of what a request found and what it shows and whose `reader` reads methods, the command line `C`,
whose `parse` reads its words, whose `answer` gives the answer of what a request finds and whose
`code` gives the answers' codes, a connection, `M` (`Machine`), its start, `M.init`, phase,
`M.phase`, client, `M.client`, and step, `M.step`, what linger does as a remote host's client, `R`
(`RemoteClient`), whose `call` writes a remote call, whose `heard` reads what a host's `serve` wrote
and its command's exit status, whose `found` gives what a command finds of a host's answer, whose
`said` the lines a command says of what a host said and whose `rows` makes a host's rows of the
records it listed, and linger's targets, `T`, whose `scrub` makes a name or a line clean text, whose
`accept` says which names a command takes and whose `argv` gives the words a transport runs: a call
reads as the request its words parse as, with its input, exactly when it carries that input, and its
method names the request's operation; a result says the answer's name and code and what the request
shows (`Result.json`); at every state a connection holds (`Reached`), it performs each request as
its client, whose name only an `initialize` in a fresh connection that takes its clean name changes,
and an `initialize` with a name that is not clean is refused with invalid params and changes
nothing; a remote call is exact (`Remote.Exact`) and a host's rows are what its `sessions/list`
returns (`Remote.Rows`); and a transport runs `linger serve` after its command. -/
@[expose, reducible]
def OneRequest (J : Json) (C : Cli) (M : Machine) (R : RemoteClient) (T : Linger.Target.Targets) :
    Prop :=
  (∀ (c : Call) (request : Api.Request) (bytes : List UInt8),
      J.request? c = .ok (request, bytes) ↔ C.parse c.words = some request ∧ c.input = some bytes) ∧
    (∀ (c : Call) (request : Api.Request) (bytes : List UInt8),
      J.request? c = .ok (request, bytes) → (methods.lookup c.method).map (·.1) = some request.op) ∧
    (∀ (f : Api.Found) (shows : Shows),
      J.result f shows =
        Result.json
          { toShows := shows, answer := answerName (C.answer f),
            code := (C.code (C.answer f)).toNat }) ∧
    Reached M.init M.step
      (fun s =>
        ∀ ev,
          (∀ (asker : Asker) (method : String) (request : Api.Request) (input : List UInt8)
              (who : String),
              Effect.perform asker method request input who ∈ (M.step s ev).2 → who = M.client s) ∧
            (M.client (M.step s ev).1 = M.client s ∨
              ∃ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams) (clientInfo
                : Info) (version : String),
                M.phase s = .fresh ∧
                  ev = .received (.ok v) ∧
                  ExactJSON.RPC.request? v = some (some id, "initialize", params) ∧
                  J.reader.fromValue? (.table #[("initialize", params)]) =
                    .ok (.initialize capabilities clientInfo version) ∧
                  ClientName clientInfo.name ∧ M.client (M.step s ev).1 = clientInfo.name) ∧
            ∀ (v : Value) (id : Id) (params : Value) (capabilities : Option NoParams)
              (clientInfo : Info) (version : String),
              M.phase s = .fresh →
                ev = .received (.ok v) →
                ExactJSON.RPC.request? v = some (some id, "initialize", params) →
                J.reader.fromValue? (.table #[("initialize", params)]) =
                  .ok (.initialize capabilities clientInfo version) →
                ¬ClientName clientInfo.name →
                M.step s ev =
                  (s,
                    [.respond
                        (ExactJSON.RPC.response id
                          (.error (ExactJSON.RPC.invalidParams unclean)))])) ∧
    (∀ (request : Api.Request) (name : String) (input : List UInt8) (messages : List Value)
      (status : UInt32) (replied : Os.Answer) (shows : Shows) (host : String),
      Remote.Exact R.call J.reader J.request? R.heard C.code R.found C.answer R.said T.scrub request
        name input messages status replied shows host) ∧
    (∀ (host : String) (messages : List Value) (status : UInt32) (records : List Record),
      Remote.Rows R.heard R.rows T.accept C.code host messages status records) ∧
    ∀ t : Linger.Target.Remote.Transport, T.argv t = t.command ++ ["linger", "serve"]

/-- The notification that carries an update of an attach's stream, `session/output`, with these
params. -/
@[expose]
def Remote.output (params : Value) : Value :=
  .table #[("jsonrpc", .string "2.0"), ("method", .string "session/output"), ("params", params)]

/-- **A remote attach shows exactly the bytes the host's `session/attach` sends, and sends it exactly
the keys typed**, of what linger relays to its attach client of each line a host's `serve` writes
for the attach `id`, `relay`, and the params of the `session/input` linger writes for keys,
`keys`: of a stream of updates, each with the bytes it carries (`Carries`), none but the last
`closed`, the messages linger relays each fit a frame, and an attach client writes of them exactly
those bytes, in order (`Wire.shown`); an update that carries `closed` is relayed with a message that
ends the attach (`Wire.Msg.ends`) when it names the attach; and the keys an attach client types
reach the host as one `session/input` that carries exactly them. -/
@[expose]
def Remote.Relays (relay : Id → Value → List Session.Wire.Msg) (keys : Id → List UInt8 → Value)
    (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8) : Prop :=
  ((∀ update ∈ stream, Carries id update.2 update.1) →
      (∀ update ∈ stream.dropLast, member? "closed" update.1 = none) →
      (∀ m ∈ stream.flatMap (fun update => relay id (Remote.output update.1)), m.Fits) ∧
        Session.Wire.shown (stream.flatMap fun update => relay id (Remote.output update.1)) =
          (stream.map (·.2)).flatten) ∧
    (∀ params,
      member? "subscription" params = some id.value →
        (member? "closed" params).isSome → ∃ m ∈ relay id (Remote.output params), m.ends = true) ∧
    Carries id typed (keys id typed)

/-- A wrong part: a relay that writes an update's `data` as the text it is, a byte a character,
its base64 undecoded, and ends the attach on `closed`. -/
@[expose]
def Remote.undecoded (_ : Id) (message : Value) : List Session.Wire.Msg :=
  match (member? "params" message).bind (member? "data") with
  | some (.string text) =>
    [.output (text.toList.map fun c => c.toNat.toUInt8)] ++
      (if ((member? "params" message).bind (member? "closed")).isSome then [.err []] else [])
  | _ => []

/-- A wrong remote client: one that relays an update's `data` as the text it is, a byte a
character, its base64 undecoded (`Remote.undecoded`). -/
@[expose]
def RemoteClient.undecoded (R : RemoteClient) : RemoteClient := { R with relay := Remote.undecoded }

/-! ## serve-table 1 on standard input and output

`linger serve-table NAME` is a table's projection on standard input and output, serve-table 1's
peer: its first line is the hello, and it opens `session/table` of the session on `serve`'s machine,
as a client of its own, and writes each update of the table as serve-table 1's frame,
`screen/changed`, numbered as the table numbers it. The pane's controls, `ui/input` and
`ui/resize`, are read as `serve` reads its own calls (`Peer.Control`, `Peer.refusal`): a
writable peer hands `serve` each as the table's `session/input`, carrying exactly the bytes of its
text's UTF-8, or the table's `session/resize`, and answers it by its id once `serve` answered it,
with the number of the last frame written when `serve` took it and with `serve`'s error when it
refused it, so that a success answer means its control reached the session. A read-only peer
refuses both (`readOnlyRefused`) and hands `serve` nothing. Any other line of the pane's gets
JSON-RPC 2.0's own error, and a notification nothing: each line gets at most one answer. Once
its table ended, the peer writes nothing more. -/

namespace Table

/-- serve-table 1's digest: `sha256:` and the SHA-256 of its text, which linger holds as
`protocol/serve-table-1.txt`. -/
@[expose]
def digest : String := "sha256:fb0f9677a1f87d5e0116c71ce0de0e223a78b49b7dc703a747bdaa04b88ec8ca"

/-- **serve-table 1's hello**, the peer's first line: the protocol, its version and its digest. -/
@[expose]
def hello : Value :=
  notification "serve/hello"
    (.table
      #[("digest", .string digest), ("protocol", .string "serve-table"), ("version", .integer 1)])

/-- What the peer hears: a line of the pane's, as read, or a message `serve`'s machine wrote. -/
inductive Peer.Event where
  /-- A line of the pane's: the JSON value its text holds, or why it holds none. -/
  | pane (read : Except ExactJSON.ReadError Value)
  /-- A message `serve`'s machine wrote. -/
  | serve (message : Value)

/-- What the peer does: write a line to the pane, or hand `serve`'s machine a line, as its client
would write it. -/
inductive Peer.Effect where
  /-- Write this line to the pane. -/
  | write (line : Value)
  /-- Hand `serve`'s machine this line. -/
  | ask (line : Value)

/-- The lines effects write to the pane, in order. -/
@[expose]
def Peer.writes (effects : List Peer.Effect) : List Value :=
  effects.filterMap fun
    | .write line => some line
    | .ask _ => none

/-- The lines effects hand `serve`'s machine, in order. -/
@[expose]
def Peer.asks (effects : List Peer.Effect) : List Value :=
  effects.filterMap fun
    | .ask line => some line
    | .write _ => none

/-- The id of the request with which the peer opens its table, which names the table's
subscription. -/
@[expose]
def Peer.table : Id := .integer 1

/-- **A control of the pane's**, serve-table 1's requests, each a call of the method it names with
its params by name, as `serve`'s calls are (`Method`): `ui/input`, the text whose UTF-8 is the
keys, and `ui/resize`, the screen's new columns and rows. -/
inductive Peer.Control where
  /-- `ui/input`: the text whose UTF-8 is the keys. -/
  | «ui/input» (bytes : String)
  /-- `ui/resize`: the screen's new columns and rows. -/
  | «ui/resize» (cols rows : Nat)
  deriving DecidableEq, Repr

/-- **A control as JSON**: the object of one member, its method, that holds its params, by
increasing key, as `serve`'s calls are written (`Method.json`). -/
@[expose]
def Peer.Control.json : Peer.Control → Value
  | .«ui/input» bytes => .table #[("ui/input", .table #[("bytes", .string bytes)])]
  | .«ui/resize» cols rows =>
    .table #[("ui/resize", .table #[("cols", .integer cols), ("rows", .integer rows)])]

/-- **How a request whose control `reader` does not read is refused**, by JSON-RPC's rule, as
`serve` refuses a call it does not read (`RPC.call`): a method the reader sees nothing of is not
found (-32601), and otherwise its params are invalid (-32602), saying why; none when the reader
reads the control. -/
@[expose]
def Peer.refusal (reader : FromValue Peer.Control) (method : String) (params : Value) :
    Option ExactJSON.RPC.Error :=
  match
    @ExactJSON.RPC.call _root_.Id _ Peer.Control reader (fun _ => pure (.ok .null)) method
      params with
  | .error e => some e
  | .ok _ => none

/-- **A control's answer**: the number of the last frame written. -/
@[expose]
def Peer.answer (version : Nat) : Value := .table #[("version", .integer version)]

/-- **A table's projection is serve-table 1's peer**, of the peer whose start for a session's name,
read-only or not, is `start`, whose states read as `readOnly`, `version` and `ended`, which reads
the pane's controls as `reader` reads them and whose transition is `step`: its first effect writes
the hello, it asks `serve` for the session's table, read-only as asked, and it starts having
written no frame, its table not ended; it stays read-only or not; it reads controls as `serve` reads
its calls, by a lawful codec of `Peer.Control.json`; once its table ended, it does nothing more,
and its table ends with the table's last update, with an answer of the table's request that is no
`done`, and with a refusal of it; each line of the pane's gets at most one answer; before the
end, a line that is no JSON text gets JSON-RPC's parse error and one that is no request object its
invalid request, each with id null, a notification nothing, and a request whose control the reader
does not read the error `serve` gives such a call (`Peer.refusal`), by its id; a read-only peer
refuses each control, by its id, and does nothing else; a writable peer answers no control at once
but hands `serve` the table's `session/input`, carrying exactly the bytes of the text's UTF-8, or
the table's `session/resize` of the size, as `serve` reads a size, and answers the control by its
id as `serve` answers that request, its error when `serve` refused it and else the number of the
last frame written; what a message of `serve`'s writes is a frame or an answer; and before the end,
each update of its table is written as its frame, whose number it then holds. -/
@[expose]
def Peer.Projects {σ : Type} (start : String → Bool → σ × List Peer.Effect) (readOnly : σ → Bool)
    (version : σ → Nat) (ended : σ → Bool) (reader : FromValue Peer.Control)
    (step : σ → Peer.Event → σ × List Peer.Effect) : Prop :=
  (∀ name ro,
      (start name ro).2.head? = some (.write hello) ∧
        request Peer.table "session/table" (Tabling.json { name, readOnly? := some ro }) ∈
          Peer.asks (start name ro).2 ∧
        readOnly (start name ro).1 = ro ∧
        version (start name ro).1 = 0 ∧ ended (start name ro).1 = false) ∧
    (∀ s ev, readOnly (step s ev).1 = readOnly s) ∧
    @ExactJSON.LawfulValue Peer.Control ⟨Peer.Control.json⟩ reader ∧
    (∀ s ev, ended s = true → (step s ev).2 = [] ∧ ended (step s ev).1 = true) ∧
    (∀ s f closed,
      ended
          (step s
              (.serve
                (notification "session/table/changed" (update Peer.table f (some closed))))).1 =
        true) ∧
    (∀ s r,
      member? "answer" r ≠ some (.string "done") →
        ended (step s (.serve (ExactJSON.RPC.response Peer.table (.ok r)))).1 = true) ∧
    (∀ s e, ended (step s (.serve (ExactJSON.RPC.response Peer.table (.error e)))).1 = true) ∧
    (∀ s read, (Peer.writes (step s (.pane read)).2).length ≤ 1) ∧
    (∀ s why,
      ended s = false →
        (step s (.pane (.error why))).2 =
          [.write (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError why)))]) ∧
    (∀ s v,
      ended s = false →
        ExactJSON.RPC.request? v = none →
        (step s (.pane (.ok v))).2 =
          [.write (ExactJSON.RPC.response .null (.error ExactJSON.RPC.invalidRequest))]) ∧
    (∀ s v method params,
      ExactJSON.RPC.request? v = some (none, method, params) → (step s (.pane (.ok v))).2 = []) ∧
    (∀ s v id method params e,
      ended s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        Peer.refusal reader method params = some e →
        (step s (.pane (.ok v))).2 = [.write (ExactJSON.RPC.response id (.error e))]) ∧
    (∀ s v id method params c,
      ended s = false →
        readOnly s = true →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.table #[(method, params)]) = .ok c →
        (step s (.pane (.ok v))).2 =
          [.write (ExactJSON.RPC.response id (.error readOnlyRefused))]) ∧
    (∀ s v id method params text t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.table #[(method, params)]) = .ok (.«ui/input» text) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k data,
            Peer.asks t.2 =
                [request k "session/input" (Keys.json { data, subscription := Peer.table })] ∧
              Base64.decode data.toList = some text.toUTF8.toList ∧
              ∀ r,
                (step t.1 (.serve (ExactJSON.RPC.response k r))).2 =
                  [.write (ExactJSON.RPC.response id (r.map fun _ => Peer.answer (version t.1)))]) ∧
    (∀ s v id method params cols rows t,
      ended s = false →
        readOnly s = false →
        ExactJSON.RPC.request? v = some (some id, method, params) →
        reader.fromValue? (.table #[(method, params)]) = .ok (.«ui/resize» cols rows) →
        t = step s (.pane (.ok v)) →
        Peer.writes t.2 = [] ∧
          ∃ k,
            Peer.asks t.2 =
                [request k "session/resize"
                    (Sized.json { cols, rows, subscription := Peer.table })] ∧
              ∀ r,
                (step t.1 (.serve (ExactJSON.RPC.response k r))).2 =
                  [.write (ExactJSON.RPC.response id (r.map fun _ => Peer.answer (version t.1)))]) ∧
    (∀ s message,
      ∀ line ∈ Peer.writes (step s (.serve message)).2,
        (∃ params, line = notification "screen/changed" params) ∨
          ∃ id r, line = ExactJSON.RPC.response id r) ∧
    ∀ s f closed,
      ended s = false →
        Peer.writes
              (step s
                  (.serve (notification "session/table/changed" (update Peer.table f closed)))).2 =
            [notification "screen/changed" f.json] ∧
          version
              (step s
                  (.serve (notification "session/table/changed" (update Peer.table f closed)))).1 =
            f.version

/-- A wrong part: a start that writes a frame, of an empty grid, before the hello, and otherwise
starts as `start` does. -/
@[expose]
def Peer.framesFirst {σ : Type} (start : String → Bool → σ × List Peer.Effect) (name : String)
    (ro : Bool) : σ × List Peer.Effect :=
  ((start name ro).1,
    .write
        (notification "screen/changed"
          (Frame.json
            { version := 1, rows := 0, cols := 0, changed := [],
              cursor := { x := 0, y := 0, visible := true }, title := "" })) ::
      (start name ro).2)

/-- A wrong part: a peer that hands `serve` each `ui/input` request's params as a `session/input`,
read-only or not, and otherwise steps as `step` does. -/
@[expose]
def Peer.typist {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (_, "ui/input", params) =>
      ((step s (.pane (.ok v))).1,
        .ask (request (.integer 0) "session/input" params) :: (step s (.pane (.ok v))).2)
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that answers each `ui/input` request at once, by its id, as frame 0, before
`serve` answers what it hands it, and otherwise steps as `step` does. -/
@[expose]
def Peer.eager {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "ui/input", _) =>
      ((step s (.pane (.ok v))).1,
        .write (ExactJSON.RPC.response id (.ok (Peer.answer 0))) :: (step s (.pane (.ok v))).2)
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that answers each line of the pane's that is no JSON text with JSON-RPC's
parse error, whether or not its table ended, and otherwise steps as `step` does. -/
@[expose]
def Peer.lateParser {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.error why) =>
    ((step s (.pane (.error why))).1,
      [.write (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError why)))])
  | ev => step s ev

/-! ## serve-table 1's peer -/

/-- serve-table 1's peer, a table's projection: its states, the state it starts in and what it
does first for a session's name and whether it is read-only, whether a state is read-only, the
number of the last frame it wrote and whether its table ended, how it reads the pane's controls,
and its transition. linger's is `Linger.App.Serve.peer`. -/
structure Peer.Machine where
  /-- The peer's states (`Peer.State`). -/
  State : Type
  /-- The state a peer starts in and what it does first, for a session's name and whether it is
  read-only (`Peer.start`). -/
  start : String → Bool → State × List Peer.Effect
  /-- Whether a peer is read-only (`Peer.State.readOnly`). -/
  readOnly : State → Bool
  /-- The number of the last frame a peer wrote, 0 before the first (`Peer.State.version`). -/
  version : State → Nat
  /-- Whether a peer's table ended (`Peer.State.ended`). -/
  ended : State → Bool
  /-- How a peer reads the pane's controls (`Peer.Control.reader`). -/
  reader : FromValue Peer.Control
  /-- How a peer steps on a message of `serve`'s or a line of the pane's (`Peer.step`). -/
  step : State → Peer.Event → State × List Peer.Effect

/-- A wrong peer: one that writes a frame, of an empty grid, before the hello
(`Peer.framesFirst`). -/
@[expose]
def Peer.Machine.framesFirst (P : Peer.Machine) : Peer.Machine :=
  { P with start := Peer.framesFirst P.start }

/-- A wrong peer: one that hands `serve` each `ui/input` request's params as a `session/input`,
read-only or not (`Peer.typist`). -/
@[expose]
def Peer.Machine.typist (P : Peer.Machine) : Peer.Machine := { P with step := Peer.typist P.step }

/-- A wrong peer: one that answers each `ui/input` request at once, as frame 0, before `serve`
answers what it hands it (`Peer.eager`). -/
@[expose]
def Peer.Machine.eager (P : Peer.Machine) : Peer.Machine := { P with step := Peer.eager P.step }

/-- A wrong peer: one that answers each line of the pane's that is no JSON text with JSON-RPC's
parse error, whether or not its table ended (`Peer.lateParser`). -/
@[expose]
def Peer.Machine.lateParser (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.lateParser P.step }

end Table

/-! ## What serve shows of a screen -/

/-- What `serve` shows of a terminal of type `V` and of what a request says: the screen it renders
and the line it gives of each row, the updates it sends of a screen, the log it keeps, the frames
of a screen an attach shows, and a table's runs, grids and frames. linger's is
`Linger.App.Serve.screen`. -/
structure Screener (V : Type) where
  /-- The screen `serve` renders of a terminal (`Screen.render`). -/
  render : V → Screen
  /-- The line `serve` gives of a row (`Line.of`). -/
  line : Terminal.Vt.Row → Line
  /-- The update `serve` sends of a screen it told and the latest one (`Screen.changes`). -/
  changes : Screen → Screen → Screen.Update
  /-- The log `serve` keeps of entries, at most its cap of them (`Log.push`). -/
  push : {α : Type} → Nat → Log α → α → Log α
  /-- The frames of a screen an attach shows (`paint`). -/
  paint : List UInt8 → List UInt8
  /-- The runs `serve` draws of a row of a table (`Table.row`). -/
  runs : Terminal.Vt.Row → List Table.Span
  /-- The grid of a terminal's table (`Table.render`). -/
  grid : V → Table.Grid
  /-- The frame `serve` sends of a table's version, the grid it told and the latest one
  (`Table.changes`). -/
  frames : Nat → Option Table.Grid → Table.Grid → Table.Frame

/-- A wrong screener: one with a second renderer of a terminal's screen, of the rows `rows` reads
from it, which writes each cell's character as it is, keeping trailing blanks, and draws no pens
(`Screen.untrimmed`). -/
@[expose]
def Screener.untrimmed {V : Type} (Sc : Screener V) (rows : V → List Terminal.Vt.Row) :
    Screener V := { Sc with render := Screen.untrimmed rows }

/-- A wrong screener: one whose updates carry every line of the latest screen, changed or not
(`Screen.everyLine`). -/
@[expose]
def Screener.everyLine {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.everyLine }

/-- A wrong screener: one whose updates carry only the first line that changed
(`Screen.firstChange`). -/
@[expose]
def Screener.firstChange {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.firstChange }

/-- A wrong screener: one whose logs keep every entry, whatever their cap (`Log.keepAll`). -/
@[expose]
def Screener.keepAll {V : Type} (Sc : Screener V) : Screener V := { Sc with push := Log.keepAll }

/-- A wrong screener: one that shows a screen as its bytes, unframed (`unframed`). -/
@[expose]
def Screener.unframed {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with paint := Serve.unframed }

/-- A wrong screener: one whose runs of a row drop each cell's marks (`Table.unmarked`). -/
@[expose]
def Screener.unmarked {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.unmarked }

/-- A wrong screener: one whose runs of a row spell the right half of a wide character with the
blank it holds (`Table.spelledShadow`). -/
@[expose]
def Screener.spelledShadow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.spelledShadow }

/-- A wrong screener: one whose frames carry every row of the latest grid, changed or not
(`Table.everyRow`). -/
@[expose]
def Screener.everyRow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.everyRow }

/-- A wrong screener: one whose frames carry only the first row that changed (`Table.firstRow`). -/
@[expose]
def Screener.firstRow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.firstRow }

/-- A wrong screener: one whose frames carry the rows that differ from the grid's, as though a
frame of another size kept the grid's rows (`Table.keepsRows`). -/
@[expose]
def Screener.keepsRows {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.keepsRows }

/-- **Subscriptions are exact**, of what `serve` shows of a terminal, `Sc` (`Screener`), whose
`render` gives the screens of the terminals `live` admits, as `capture` prints them
(`screenText`), whose rows `rowCount` counts and `getRow` gives, whose cursor `cursorPos` places
and their modes (`getModes`) show or hide, and whose title is `windowTitle`, which `textChar` makes
clean, with the lines its `line` gives of rows as `capture` prints them (`rowText`); of the
connection `M` (`Machine`), which starts in `M.init`, whose states read as `M.phase`,
`M.subscription`, the records it last told its subscriber, `M.told`, the latest records, `M.latest`,
and `M.watching`, whose transition is `M.step` and whose results are what `serve` gives as JSON,
`J.result` (`Serve.Json`), where the command line `C` gives the answer of what an attach found and
an answer's code, `Sc.paint` frames a screen an attach shows, `feed` decodes what a daemon sends as
an attach client decodes it and `Sc.changes` gives a screen's updates; of the logs `Sc.push` keeps;
of what linger, as a remote host's client, `R` (`RemoteClient`), relays of a host's attach
(`R.relay`) and the params it writes for keys (`R.keys`); of a table's grids, which `Sc.grid` gives
of terminals whose columns `colCount` counts, of the runs `Sc.runs` draws of a row, where `utf8s`
writes scalars in UTF-8 and `trim` drops trailing blanks, and of the frames `Sc.frames` gives; and
of serve-table 1's peer, `P` (`Table.Peer.Machine`), whose start for a session's name is `P.start`,
whose states read as `P.readOnly`, `P.version` and `P.ended`, which reads the pane's controls as
`P.reader` reads them and whose transition is `P.step`. A live terminal's screen is a line per row,
each with the row's text as `capture` prints it and compact spans that expand to its pens, then its
cursor and its clean title, so that its lines' text is what `capture` prints, and one renderer draws
its table's grids (`Table.OneRenderer`). At every state a connection holds (`Reached`) once its
handshake made it ready, a history's log counts what it drops (`HistoryLog`), an attach's stream is
exact (`AttachStream`), a screen's table is exact (`ScreenTable`), a table follows its screen
exactly, in numbered frames (`TableFollows`), and a control's answer means what happened
(`ControlsReach`); and of its subscription's sessions table, a free writer sends exactly the records
that changed and the keys that went, when any did, after which it has told the latest records, so
that what it sends brings what the subscriber reads to the latest records, their keys distinct,
while the table's opening sends nothing, having told its records and holding them as the latest, and
a listing sends nothing and holds its records as the latest: a subscriber that stops reading costs
no queue. A remote attach is relayed exactly (`Remote.Relays`); a table's projection is serve-table
1's peer (`Table.Peer.Projects`); and a log keeps its last entries, at most its cap, and counts the
ones before them that it dropped. -/
@[expose]
def SubscriptionsExact {V : Type} (live : V → Prop) (screenText : V → List UInt8)
    (rowCount : V → Nat) (getRow : V → Nat → Terminal.Vt.Row) (cursorPos : V → Nat × Nat)
    (getModes : V → Terminal.Vt.Modes) (windowTitle : V → String) (textChar : Char → Char)
    (rowText : Terminal.Vt.Row → List UInt8) (M : Machine) (J : Json) (C : Cli) (Sc : Screener V)
    (feed : Session.Wire.Decoder → List UInt8 → Session.Wire.Decoder × List Session.Wire.Msg)
    (R : RemoteClient) (colCount : V → Nat) (utf8s : List Char → List UInt8)
    (trim : List Char → List Char) (P : Table.Peer.Machine) : Prop :=
  (∀ (v : V) (row : Terminal.Vt.Row),
      live v →
        ((Sc.render v).lines.map fun line => line.text ++ [0x0A]).flatten = screenText v ∧
          (Sc.render v).lines = (List.range (rowCount v)).map (fun y => Sc.line (getRow v y)) ∧
          (Sc.line row).text = rowText row ∧
          Span.expand (Sc.line row).spans = Line.pens row ∧
          Span.Compact (Sc.line row).spans ∧
          (Sc.render v).cursor =
            { x := (cursorPos v).1, y := (cursorPos v).2, visible := (getModes v).cursorVisible } ∧
          (Sc.render v).title = (windowTitle v).map textChar) ∧
    Table.OneRenderer live rowCount colCount getRow utf8s trim rowText Sc.render Sc.runs Sc.grid
      Sc.frames ∧
    Reached M.init M.step
      (fun s =>
        ∀ version,
          M.phase s = .ready version →
            (∀ id pending screen left,
                HistoryLog M.watching M.step J.result s id pending screen left) ∧
              (∀ id dec pending bytes screen found said,
                AttachStream M.watching M.step J.result C.answer C.code Sc.paint feed s id dec
                  pending bytes screen found said) ∧
              (∀ id was now screen left,
                ScreenTable M.watching M.step J.result Sc.changes s id was now screen left) ∧
              TableFollows M.watching M.step J.result C.answer C.code Sc.frames s ∧
              ControlsReach M.watching M.step J.result s ∧
              ∀ id was now,
                M.subscription s = some id →
                  M.told s = some was →
                  M.latest s = some now →
                  (M.step s .writable).2 =
                      (if changes was now = [] ∧ removed was now = [] then []
                      else
                        [.notify "sessions/changed"
                            (update id (changes was now) (removed was now))]) ∧
                    M.subscription (M.step s .writable).1 = some id ∧
                    M.told (M.step s .writable).1 = some now ∧
                    M.latest (M.step s .writable).1 = some now ∧
                    ((now.map Record.key).Nodup →
                      ∀ params,
                        Effect.notify "sessions/changed" params ∈ (M.step s .writable).2 →
                          ∃ records gone,
                            params = update id records gone ∧
                              ∀ key,
                                (View.apply (View.of was) records gone key).map Record.reading =
                                  (View.of now key).map Record.reading) ∧
                    ∀ rows,
                      (M.step s (.opened id rows)).2 = [] ∧
                        M.told (M.step s (.opened id rows)).1 = some rows ∧
                        M.latest (M.step s (.opened id rows)).1 = some rows ∧
                        (M.step s (.sampled rows)).2 = [] ∧
                        M.subscription (M.step s (.sampled rows)).1 = some id ∧
                        M.told (M.step s (.sampled rows)).1 = some was ∧
                        M.latest (M.step s (.sampled rows)).1 = some rows) ∧
    (∀ id stream typed, Remote.Relays R.relay R.keys id stream typed) ∧
    Table.Peer.Projects P.start P.readOnly P.version P.ended P.reader P.step ∧
    ∀ {α : Type} (cap : Nat) (entries : List α),
      (entries.foldl (Sc.push cap) {}).tail = entries.drop (entries.length - cap) ∧
        (entries.foldl (Sc.push cap) {}).dropped = entries.length - cap ∧
        (entries.foldl (Sc.push cap) {}).tail.length + (entries.foldl (Sc.push cap) {}).dropped =
          entries.length

end Linger.App.Serve

namespace Linger.App

/-! ## What a resume restores -/

/-- **A saved checkpoint resumes to its screen and the fields it may keep**, given linger's client
(`K`), whose `recover` decides what a command does with the bytes at a name's checkpoint path and
whose `shows` what a capture shows of the files it read, how linger writes a checkpoint and reads it
(`store`), the terminal's operations and the states its decoder's door admits (`decodable`), how a
session boots, the terminal a resume boots from of what loads (`bootVt`), the terminal and the
record fields a session holds, and linger's import (`I`), whose checkpoint of a tmux pane an adopted
pane resumes: a checkpoint saved of a terminal a session can hold resumes, through the terminal
`bootVt` chooses of what loads, to that terminal with its parser state forgotten and to the record
fields it may keep, whatever metadata the resume gives it; a command resumes the checkpoint at the
name's path whenever one loads there, refuses bytes that do not load as not done, and with no file
starts a new session when it may and answers that there is none when it may not; an adopted tmux
pane resumes in its directory, its record naming its command, its saved command and whether its
screen was saved; and a capture of a name no live session holds shows the terminal of its checkpoint
whenever one loads, and with no checkpoint the terminal of the final screen its program left, a file
there that does not load showing that it is damaged, never passed over for the other, and a name
with neither showing that no session holds it. -/
@[expose, reducible]
def ResumeRestores {V S : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop)
    (boot : V → List (String × String) → List (String × String) → S) (bootVt : Option V → V)
    (terminal : S → V) (fieldList : S → List (String × String)) (I : Import.Importer V) : Prop :=
  (∀ (c : Session.Checkpoint.Ckpt V),
      Terminal.Vt.Live init feed resize quiesce decodable c.vt →
        ∀ (metaKv : List (String × String)),
          terminal
                (boot (bootVt ((store.load (store.save c)).map (·.vt)))
                  (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
              quiesce c.vt ∧
            fieldList
                (boot (bootVt ((store.load (store.save c)).map (·.vt)))
                  (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
              (c.fields.filter (Session.recordField ·.1)).take Session.maxFields) ∧
    (∀ (create : Bool) (file : Option ByteArray),
      K.recover create file =
        (file.map fun bytes =>
              ((store.load bytes).map Recovery.resume).getD (.refuse .notDone)).getD
          (if create then .fresh else .refuse .notFound)) ∧
    (∀ (pane : Import.Resurrect.Pane) (contents : Option String),
      (I.checkpoint pane contents).cwd = pane.dir ∧
        (I.checkpoint pane contents).fields.lookup "tmux.command" = some pane.details.command ∧
        (I.checkpoint pane contents).fields.lookup "tmux.saved-command" =
          some pane.details.savedCommand ∧
        (I.checkpoint pane contents).fields.lookup "tmux.capture" =
          some (if contents.isSome then "saved" else "none")) ∧
    ∀ (saved final : Option ByteArray),
      K.shows saved final =
        (saved.map fun bytes =>
              ((store.load bytes).map fun c => Capture.Shown.screen c.vt).getD
                (.damaged .checkpoint)).getD
          ((final.map fun bytes =>
                ((store.load bytes).map fun c => Capture.Shown.screen c.vt).getD
                  (.damaged .finalScreen)).getD
            .missing)

/-! ## What a crash costs -/

/-- **A crash costs its session back to its last save**, given linger's client (`K`), whose
`recover` decides what a command does with the bytes at a name's checkpoint path, how linger writes
a checkpoint (`store`), the
terminal's operations and the states its decoder's door admits (`decodable`), how a session steps
and boots, the terminal and the record fields it holds and when it asks to be woken
(`nextTick`), where `afterCrash` is what a crash leaves at a checkpoint's path, as
`Session.Disk.Durable` speaks of it: resuming after a crash while linger replaced a checkpoint of a
terminal a session can hold with another gives back the new one, or, when the crash came before
its flushes returned, the old one, each with its parser state forgotten, never a fresh session;
and a booted session's change to its terminal or its record that no save after it holds is saved
by every tick from a due time on, at most `ckptIntervalMs` after the time the events before the
change tell (`Session.clock`), and the session asks to be woken by then. -/
@[expose, reducible]
def CrashCostsLastSave {V S P : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop)
    (step : S → Session.Event → S × List (Session.Effect P))
    (boot : V → List (String × String) → List (String × String) → S) (terminal : S → V)
    (fieldList : S → List (String × String)) (nextTick : S → Option Nat)
    (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray) : Prop :=
  (∀ (create synced : Bool) (old new : Session.Checkpoint.Ckpt V),
      Terminal.Vt.Live init feed resize quiesce decodable old.vt →
        Terminal.Vt.Live init feed resize quiesce decodable new.vt →
        ∃ c,
          K.recover create (afterCrash (some (store.save old)) (store.save new) synced) =
              .resume c ∧
            (c = { new with vt := quiesce new.vt } ∨
              synced = false ∧ c = { old with vt := quiesce old.vt })) ∧
    ∀ (vt : V) (fields metaKv : List (String × String)) (pre post : List Session.Event)
      (ev : Session.Event),
      terminal (step (Session.trace step (boot vt fields metaKv) pre).1 ev).1 ≠
            terminal (Session.trace step (boot vt fields metaKv) pre).1 ∨
          fieldList (step (Session.trace step (boot vt fields metaKv) pre).1 ev).1 ≠
            fieldList (Session.trace step (boot vt fields metaKv) pre).1 →
        Session.Effect.checkpoint ∉
          (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1 (ev :: post)).2 →
        ∃ due,
          due ≤ Session.clock pre + Session.ckptIntervalMs ∧
            (∃ wake,
              nextTick
                    (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
                        (ev :: post)).1 =
                  some wake ∧
                wake ≤ due) ∧
            ∀ now,
              due ≤ now →
                Session.Effect.checkpoint ∈
                  (step
                      (Session.trace step (Session.trace step (boot vt fields metaKv) pre).1
                          (ev :: post)).1
                      (.tick now)).2

/-! ## What linger says of an ending -/

/-- **What linger says of an ending is what happened**, given how linger writes a name's end record
and reads the file at its path (`store`), linger's import (`I`), whose dismissal of a saved pane
leaves its name an end record (`I.dismissal`), linger's client (`K`): how `wait` decides after a
look and how long it lets a name stay held with no daemon answering (`K.heldNameMs`), how `kill`
decides after a look and what a visit does with the bytes at a name's record path; the session's
process (`P`), which tells how long a daemon drains its connections as its session ends and the
signals its ending sends; and the fields `info` and `ls` show of a program's outcome
(`outcomeFields`) and of an ending (`endingFields`), where `afterSave` is what a reader finds once linger saved a record, as
`Session.Record.Kept` speaks of it: a dismissal's record reads back as one, and a wait that reads it
answers that no session has the name; a wait answers an ending it hears or reads as that ending,
fails exactly on an ending linger did not see or on a name held with no daemon answering for
`K.heldNameMs`, looks again on a held name while it may, and never fails while the whole stop
sequence could still be ending; a kill answers done exactly when the session it asked gave the name
up, not done or failed only once `K.heldNameMs` passed since its request was taken, looks again until then, and
answers nothing else while the stop sequence could still be ending; a visit shows, tells and
discards an ended session's record, and resumes, or shows when read-only, a saved or running
session, or a name with no record; and the fields of a program's ending are its outcome's, distinct
endings showing distinct fields. -/
@[expose, reducible]
def AnswersTrue {V W : Type} (store : Session.Checkpoint.Store V) (I : Import.Importer W)
    (K : Client.Policy V) (P : Session.Process)
    (outcomeFields : Session.Outcome → List (String × String))
    (endingFields : Session.Ending → List (String × String))
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  (∀ (deadline heldSince : Option Nat) (now : Nat),
      store.readRecord (afterSave (store.writeRecord I.dismissal)) = some .dismissed ∧
        Wait.Next.told
            (K.wait deadline heldSince now
              (.recorded (store.readRecord (afterSave (store.writeRecord I.dismissal))))) =
          some .notFound) ∧
    (∀ (readOnly : Bool) (o : Session.Outcome) (n : UInt8) (seen : Option Session.Seen),
      K.visit readOnly (afterSave (store.writeRecord (.ended o))) = [.show, .tell o, .discard] ∧
        K.visit readOnly (afterSave (store.writeRecord (.saved n))) =
          (if readOnly then [.show] else [.resume]) ∧
        K.visit readOnly (afterSave (store.writeRecord (.running seen))) =
          (if readOnly then [.show] else [.resume]) ∧
        K.visit readOnly none = (if readOnly then [.show] else [.resume])) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (e : Session.Ending),
      K.wait deadline heldSince now (.ended e) = .answer (.ended e) ∧
        K.wait deadline heldSince now (.recorded (some e)) = .answer (.ended e)) ∧
    (∀ (deadline heldSince : Option Nat) (now : Nat) (heard : Wait.Heard),
      (Wait.Next.told (K.wait deadline heldSince now heard) = some .failed ↔
          heard = .ended (.program .unknown) ∨
            heard = .recorded (some (.program .unknown)) ∨
            heard = .held ∧ ∃ since, heldSince = some since ∧ since + K.heldNameMs ≤ now) ∧
        (heard = .held →
          (∀ due, deadline = some due → now < due) →
          (∀ since, heldSince = some since → now < since + K.heldNameMs) →
          K.wait deadline heldSince now heard = .again (some (heldSince.getD now))) ∧
        (heard = .held →
          ∀ since,
            heldSince = some since →
              now < since + (P.drainTimeoutMs + (P.ending.map (·.wait)).sum) →
              Wait.Next.told (K.wait deadline heldSince now heard) ≠ some .failed)) ∧
    (∀ (taken now : Nat) (heard : Kill.Heard),
      (Kill.Next.told (K.kill taken now heard) = some .done ↔ heard = .free ∨ heard = .newer) ∧
        (Kill.Next.told (K.kill taken now heard) = some .notDone ↔
          heard = .asked ∧ taken + K.heldNameMs ≤ now) ∧
        (Kill.Next.told (K.kill taken now heard) = some .failed ↔
          heard = .held ∧ taken + K.heldNameMs ≤ now) ∧
        (Kill.Next.told (K.kill taken now heard) = none ↔
          (heard = .asked ∨ heard = .held) ∧ now < taken + K.heldNameMs) ∧
        (now < taken + (P.drainTimeoutMs + (P.ending.map (·.wait)).sum) →
          Kill.Next.told (K.kill taken now heard) = some .done ∨
            Kill.Next.told (K.kill taken now heard) = none)) ∧
    (∀ o, endingFields (.program o) = outcomeFields o) ∧
    ∀ e₁ e₂, endingFields e₁ = endingFields e₂ → e₁ = e₂

/-! ## Names and sessions -/

/-- **Names and sessions are one to one** (`names_one_to_one`), given how the operating system
places a name (`placed`, which the world claim `Os.Place.NoReplace` constrains), a names directory
(`Session.Names.Directory`), which tells how a name leads to an ID through the names table
(`resolve`) and an ID to its name (`nameOf`), how a start claims a name and a rename moves one,
`rename`'s plan, the call that places an entry, and a name's entry file and the name it holds, and
linger's targets (`Target.Targets`): how a name is checked and accepted, the one target grammar, how
a command's target is read from its words and how a list of hosts is checked: in a table linger
keeps (`Session.Names.Wf`), two names that lead to one ID are one, and a name leads to an ID exactly
when the ID shows as that name; with no entries every name leads to its check; a rename of a name to
a free one keeps the table one linger keeps, leads the new name to the session's ID and the old one
elsewhere, and leaves every other name; a start's claim of an unnamed name for a fresh ID unused in
the table does too, the name then leading to the ID; a name an ID shows as is its entry's, or the ID
itself, checked; a rename plans as `Session.Names.Rename.planOf` says; of two placements of a name,
once the first places a file the name holds it and the second fails; a name is accepted exactly as
itself, clean text or a key, a usable name reads back from a command's target words and from its
entry file, and clean text with spaces and symbols is a name; a name checks exactly as itself, when
it is a key; a list of hosts checks exactly as itself, when no host repeats and each is clean; and a
target is valid exactly by the one target grammar (`Target.Remote.validOf`). -/
@[expose, reducible]
def NamesOneToOne
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (N : Session.Names.Directory) (T : Target.Targets) : Prop :=
  (∀ t,
      Session.Names.Wf t →
        ∀ a b id,
          (N.resolve t a = some id → N.resolve t b = some id → a = b) ∧
            (N.resolve t a = some id ↔ N.nameOf t id = some a)) ∧
    (∀ a, N.resolve [] a = T.check a) ∧
    (∀ t,
      Session.Names.Wf t →
        ∀ old new id,
          N.resolve t old = some id →
            t.lookup new = none →
            old ≠ new →
            Session.Names.Wf (N.rename t old new id) ∧
              N.resolve (N.rename t old new id) new = some id ∧
              N.resolve (N.rename t old new id) old ≠ some id ∧
              ∀ n, n ≠ old → n ≠ new → N.resolve (N.rename t old new id) n = N.resolve t n) ∧
    (∀ t,
      Session.Names.Wf t →
        ∀ name id,
          N.resolve t name = none →
            Session.Names.Fresh id →
            id ∉ t.map (·.2) →
            Session.Names.Wf (N.claim t name id) ∧
              N.resolve (N.claim t name id) name = some id ∧
              ∀ n, n ≠ name → N.resolve (N.claim t name id) n = N.resolve t n) ∧
    (∀ t id name, N.nameOf t id = some name → (name, id) ∈ t ∨ T.check id = some name) ∧
    (∀ valid oldHeld older newHeld,
      N.renamePlan valid oldHeld older newHeld =
        Session.Names.Rename.planOf valid oldHeld older newHeld) ∧
    (∀ first second names src src' dst file after,
      names src = some file →
        (N.call first).run placed names src dst = some after →
        after dst = some file ∧ (N.call second).run placed after src' dst = none) ∧
    (∀ s name,
      (T.accept s = some name ↔ name = s ∧ Target.Name.Accepted s) ∧
        (Target.Name.Usable name →
          T.targetArgs ["--", name] = some (name, []) ∧
            N.entryName (N.entryFile name) = some name)) ∧
    T.accept "build · ✓ tests" = some "build · ✓ tests" ∧
    (∀ s result, T.check s = some result ↔ result = s ∧ Target.Name.Valid s) ∧
    (∀ hosts result,
      T.checkHosts hosts = .ok result ↔
        result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Target.Remote.hostClean x = true) ∧
    ∀ target, T.targetValid target = Target.Remote.validOf T.accept target

/-! ## Who owns a session -/

/-- **A session has at most one owner** (`one_owner`), given which lock attempts the operating
system grants, a names directory (`Session.Names.Directory`), which tells how a process decides to
enter a session's lease from the locks it holds and what it leaves of the lock files as it lets a
name's locks go, the session's process (`P`), which tells how `start` plans a name and what its
start comes to, how a daemon decides to run a request's program and what the command that asked
answers, and linger's import (`I`), which tells
which panes of a tmux-resurrect save it offers, what an attach or a resume of a saved pane writes
and the checkpoint it gives a pane: at every state the leases reach no two processes have entered
leases that share a resource; `start` plans as `Session.Start.planOf` says and comes to what
`Session.Start.expected` says, so a program starts only under a name no session holds; a command
says the program started exactly when it runs, at every state a request reaches; an import offers
exactly the panes no record holds, in their order, and writes a pane's checkpoint only when no
record holds its name; and a release keeps every other name's locks and each of the name's that a
record still holds (`Session.Locks.releaseOf`). -/
@[expose, reducible]
def OneOwner {V : Type} (grant : Session.Claim.State → Nat → Nat → Bool)
    (N : Session.Names.Directory) (P : Session.Process) (I : Import.Importer V) : Prop :=
  (∀ s,
      Session.Claim.Reachable grant N.enters s →
        ∀ (a b resource : Nat) (left right : Session.Claim.Lease),
          s.active a = some left →
            s.active b = some right → left.Uses resource → right.Uses resource → a = b) ∧
    (∀ live saved, P.plan live saved = Session.Start.planOf live saved) ∧
    (∀ live saved fails, P.result live saved fails = Session.Start.expected live saved fails) ∧
    (∀ r,
      Session.Start.Reachable P.runs P.answer r →
        (r.answer = some .started → r.runs = true) ∧
          (r.answer = some .notStarted → r.runs = false)) ∧
    (∀ records panes, I.listed records panes = panes.filter fun pane => !records.holds pane.name) ∧
    (∀ records pane contents,
      I.adopt records pane contents =
        if records.holds pane.name then none else some (I.checkpoint pane contents)) ∧
    ∀ records name, N.release records name = Session.Locks.releaseOf records name

/-! ## What linger bounds -/

/-- **What linger bounds**, given how a session boots, loads a handoff and steps, its observations,
the session's process (`Q`), which tells how its daemon polls and decides its off-loop writes,
linger's client (`K`), whose `capture` and `phases` say how a capture of a saved session runs, and
linger's import (`I`), which captures a tmux pane: every state a daemon runs keeps the session's
bounds (`Session.Bounds`); the daemon's off-loop writes coalesce (`Session.Offloop.Coalesces`); a
capture holds the name's locks only to read (`Capture.LocksToRead`); the daemon's poll waits until
its earliest deadline (`Session.Poll.timeoutOf`); and a pane's capture is at most
`2 * I.captureLimit` bytes, a newline becoming two. -/
@[expose, reducible]
def Bounded {V S H P : Type} (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × H)) (step : S → Session.Event → S × List (Session.Effect P))
    (client? : S → Nat → Option Session.Client) (roster : S → List Session.Client)
    (fields : S → List (String × String)) (nextTick : S → Option Nat) (Q : Session.Process)
    (K : Client.Policy V) (I : Import.Importer V) : Prop :=
  Session.Bounds boot load step client? roster fields nextTick ∧
    Session.Offloop.Coalesces Q.ask Q.done ∧
    Capture.LocksToRead K.phases K.capture ∧
    (∀ now deadlines, Q.pollTimeout now deadlines = Session.Poll.timeoutOf now deadlines) ∧
    ∀ contents, (I.captureBytes contents).length ≤ 2 * I.captureLimit

/-! ## Where a session's fields come from -/

/-- **A session's fields come from their owners** (`fields_from_owners`), given the fields of the
command line `C`, how a session boots, loads a handoff and steps, the fields it holds of its own,
those `info` reports and the metadata it holds, what it keeps of what its program owns and what it
sees of its program, its terminal, scanner, roster and connections by id, the wire's decoder, the
terminal's mediation and window title, what the operating system reports of a terminal's foreground
and echo, with what the process sees and what the program set, and what a notification socket reads
of the datagrams sent to it: the table lists each key once and every key a human row reads, marks a
field human exactly when a human row prints it, and gives each field the user owns the one command
of its operation, which writes no other field; a boot holds the start's own fields, filtered and
capped, and the record of every state a boot's trace reaches begins with its metadata, past which
its entries under the record's own keys are the session's own fields. At every state a daemon runs,
the progress the session sees, whether it sees a command run and whether it asks are what its
program owns; no event changes its own fields; what its program owns changes only by the program's
own signals: output, as the terminal's mediation hears it after the screen and scanner the state
holds, the daemon's reading of the world, a notification, or a read that holds a look, which clears
what was told, as a lone look from a connection not yet attached does; it sees unseen lines once
output adds lines to its history while nobody is attached, a lone look clears them, and no other
event raises them; and the record of a reading of the world holds the foreground and the echo the
operating system reported of the terminal, as the process sees them and as the program set it. The
readiness and status every state a boot's trace reaches holds are those its program sent, read
whole; and two boots with the same metadata, which names no field of the program's, whose programs
own the same, report the same program fields. A boot holds the start's metadata, and at every state
a daemon runs the record begins with the metadata the state holds, which no event changes. -/
@[expose, reducible]
def FieldsFromOwners {V S H P : Type} (C : Cli)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × H)) (step : S → Session.Event → S × List (Session.Effect P))
    (fieldList infoFields metaKv : S → List (String × String)) (owned : S → Session.Owned)
    (seen : S → Session.Seen) (terminal : S → V) (scanner : S → Terminal.Mediation.Scan)
    (roster : S → List Session.Client) (client? : S → Nat → Option Session.Client)
    (feed : Session.Wire.Decoder → List UInt8 → Session.Wire.Decoder × List Session.Wire.Msg)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (windowTitle : V → String) (reportedFg seenFg : UInt32 → Option Session.Foreground)
    (reportedEcho setEcho : UInt32 → Option Bool)
    (received : Nat → List (List UInt8) → List (List UInt8)) : Prop :=
  (C.fields.map (·.key)).Nodup ∧
    (∀ key ∈ Display.Listing.sources, key ∈ C.fields.map (·.key)) ∧
    (∀ f ∈ C.fields, (f.kind = .human ↔ f.key ∈ Display.Listing.shown)) ∧
    (∀ f ∈ C.fields,
      ∀ op,
        f.owner = .user op → op ∈ Commands.Op.all ∧ ∀ g ∈ C.fields, g.owner = .user op → g = f) ∧
    (∀ (vt : V) (fields metadata : List (String × String)),
      fieldList (boot vt fields metadata) =
        (fields.filter (Session.recordField ·.1)).take Session.maxFields) ∧
    (∀ (vt : V) (fields metadata : List (String × String)) (evs : List Session.Event),
      ∃ rest,
        infoFields (Session.trace step (boot vt fields metadata) evs).1 = metadata ++ rest ∧
          rest.filter (Session.recordField ·.1) =
            (fieldList (Session.trace step (boot vt fields metadata) evs).1).filter
              (Session.recordField ·.1)) ∧
    (∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.reach boot load step o pre = some s →
        (seen s).progress = (owned s).progress ∧
          (seen s).running = (owned s).commands.running.isSome ∧
          (seen s).asks = (owned s).asks ∧
          (∀ (master : UInt32) (ob : Session.Observation) (fg : Session.Foreground),
            ob.foreground = reportedFg master →
              reportedFg master = some fg →
              ∃ process,
                seenFg master = some process ∧
                  ("fg", String.intercalate " " process.argv) ∈
                    infoFields (step s (.observed ob)).1 ∧
                  ("fgpid", toString process.pid) ∈ infoFields (step s (.observed ob)).1 ∧
                  ("fgdir", process.dir) ∈ infoFields (step s (.observed ob)).1) ∧
          (∀ (master : UInt32) (ob : Session.Observation) (on : Bool),
            ob.echo = reportedEcho master →
              reportedEcho master = some on →
              setEcho master = some on ∧
                ("echo", toString on) ∈ infoFields (step s (.observed ob)).1) ∧
          ∀ ev,
            fieldList (step s ev).1 = fieldList s ∧
              (∀ chunk,
                ev = .ptyOut chunk →
                  owned (step s ev).1 =
                    (owned s).hear (windowTitle (mediate (terminal s) (scanner s) chunk).vt)
                      (mediate (terminal s) (scanner s) chunk).asks
                      (mediate (terminal s) (scanner s) chunk).notice
                      (mediate (terminal s) (scanner s) chunk).progress
                      (mediate (terminal s) (scanner s) chunk).marks (Session.seenBy (roster s))) ∧
              (∀ ob, ev = .observed ob → owned (step s ev).1 = (owned s).observe ob) ∧
              (∀ d, ev = .notified d → owned (step s ev).1 = (owned s).notify d) ∧
              (∀ id chunk,
                ev = .bytes id chunk →
                  owned (step s ev).1 = owned s ∨
                    owned (step s ev).1 = (owned s).look ∧
                      ∃ c, client? s id = some c ∧ ∃ m ∈ (feed c.decoder chunk).2, m.Looks) ∧
              (∀ (id : Nat) (chunk : List UInt8) (c : Session.Client) (dec : Session.Wire.Decoder)
                (m : Session.Wire.Msg),
                ev = .bytes id chunk →
                  client? s id = some c →
                  c.attached = false →
                  feed c.decoder chunk = (dec, [m]) →
                  dec.errored = false → m.Looks → owned (step s ev).1 = (owned s).look) ∧
              ((∀ chunk, ev ≠ .ptyOut chunk) →
                (∀ ob, ev ≠ .observed ob) →
                (∀ id chunk, ev ≠ .bytes id chunk) →
                (∀ d, ev ≠ .notified d) → owned (step s ev).1 = owned s) ∧
              (∀ chunk,
                ev = .ptyOut chunk →
                  (seen (step s ev).1).unseen =
                    (!Session.seenBy (roster s) &&
                      ((seen s).unseen || (mediate (terminal s) (scanner s) chunk).lines))) ∧
              (∀ (id : Nat) (chunk : List UInt8) (c : Session.Client) (dec : Session.Wire.Decoder)
                (m : Session.Wire.Msg),
                ev = .bytes id chunk →
                  client? s id = some c →
                  c.attached = false →
                  feed c.decoder chunk = (dec, [m]) →
                  dec.errored = false → m.Looks → (seen (step s ev).1).unseen = false) ∧
              ((∀ chunk, ev ≠ .ptyOut chunk) →
                (seen (step s ev).1).unseen = true → (seen s).unseen = true)) ∧
    (∀ (vt : V) (fields metadata : List (String × String)) (evs : List Session.Event)
      (sent : List (List UInt8)),
      (∀ d ∈ sent, d.length ≤ Session.Notify.cap) →
        Session.Notify.heard evs = received Session.Notify.cap sent →
        (owned (Session.trace step (boot vt fields metadata) evs).1).ready =
            Session.Notify.ready sent ∧
          (owned (Session.trace step (boot vt fields metadata) evs).1).status =
            Session.Notify.status sent) ∧
    (∀ (vt vt' : V) (fields fields' metadata : List (String × String))
      (evs evs' : List Session.Event),
      (∀ kv ∈ metadata, Fields.owns C.fields .program kv.1 = false) →
        owned (Session.trace step (boot vt fields metadata) evs).1 =
          owned (Session.trace step (boot vt' fields' metadata) evs').1 →
        (infoFields (Session.trace step (boot vt fields metadata) evs).1).filter
            (fun kv => Fields.owns C.fields .program kv.1) =
          (infoFields (Session.trace step (boot vt' fields' metadata) evs').1).filter fun kv =>
            Fields.owns C.fields .program kv.1) ∧
    (∀ (vt : V) (fields metadata : List (String × String)),
      metaKv (boot vt fields metadata) = metadata) ∧
    ∀ (o : Session.Origin V) (pre : List Session.Event) (s : S),
      Session.reach boot load step o pre = some s →
        (∃ rest, infoFields s = metaKv s ++ rest) ∧ ∀ ev, metaKv (step s ev).1 = metaKv s

/-! ## What a status declares -/

/-- **A status is what its legend declares** (`status_declared`), given statuses
(`Display.Statuses`), which classify a row's status from what it observes and hold the marks and
icons of its two columns, the legend, the summary and the words porcelain gives each attention and
state and reads back, and listings (`Display.Listings`), whose `rowStatus` reads a row's status: a
status is the classification the legend's predicates state
(`Display.Status.Is`), so its attention depends only on asks and unseen lines and its state only
on the lifecycle; each attention has one mark and each state one icon, no mark is an icon, and no
attention marks a blank; each state's and each attention's word reads back as it; the legend
gives each glyph one line, which begins with it, under its column's heading; the summary counts
the asks and the unread with their marks; a saved session reads as its ending, and a remote row
through its peer's words, as saved once the peer says its program ended; and a daemon that does
not answer, a live socket that sent nothing, reads `?` with no attention. -/
@[expose, reducible]
def StatusDeclared (S : Display.Statuses) (L : Display.Listings) : Prop :=
  (∀ (o : Display.Status.Obs) (st : Display.Status.Status),
      S.classify o = st ↔ Display.Status.Is st o) ∧
    (∀ a b, S.mark a = S.mark b ↔ a = b) ∧
    (∀ x y, S.icon x = S.icon y ↔ x = y) ∧
    (∀ a x, S.mark a ≠ S.icon x) ∧
    S.mark .none = ' ' ∧
    (∀ x, S.ofName (S.name x) = x) ∧
    (∀ a, S.ofAttentionName (S.attentionName a) = a) ∧
    (∃ marks states,
      S.legend = "Attention" :: marks ++ "State" :: states ∧
        (∀ a : Display.Status.Attention,
          a ≠ .none → (marks.map fun line => line.toList.head?).count (some (S.mark a)) = 1) ∧
        (∀ line ∈ marks,
          ∃ a : Display.Status.Attention, a ≠ .none ∧ line.toList.head? = some (S.mark a)) ∧
        (∀ x, (states.map fun line => line.toList.head?).count (some (S.icon x)) = 1) ∧
        ∀ line ∈ states, ∃ x, line.toList.head? = some (S.icon x)) ∧
    (∀ attentions : List Display.Status.Attention,
      S.summary attentions =
        String.intercalate " "
          ((if attentions.count .asked = 0 then []
            else [(toString (attentions.count .asked)).push (S.mark .asked)]) ++
            (if attentions.count .unread = 0 then []
            else [(toString (attentions.count .unread)).push (S.mark .unread)]))) ∧
    (∀ (status : Nat) (st : Display.Status.Status),
      Display.Status.Is (L.rowStatus (.ended status))
          { daemonUp := false, exit := some status, unseen := true } ∧
        (∃ o : Display.Status.Obs,
          o.known = true ∧
            o.daemonUp = false ∧
            Display.Status.Is
              (L.rowStatus (.remote false (S.attentionName st.attention) (S.name st.state))) o) ∧
        (st.state = .exitedOk ∨ st.state = .exitedBad →
          L.rowStatus (.remote false (S.attentionName st.attention) (S.name st.state)) = st)) ∧
    L.rowStatus (.live []) = ⟨.none, .unknown⟩

end Linger.App

namespace Linger.App

/-! ## What the command line means -/

/-- A wrong command line: one that sends every command line to the session CLI, `attach` alone
too, so that no command line opens the selector. -/
@[expose]
def Cli.noSelector (C : Cli) : Cli := { C with route := fun args => .session args }

/-- A wrong command line: one on which `detach` takes `kill`'s transition
(`Api.Request.crossed`). -/
@[expose]
def Cli.crossed (C : Cli) : Cli := { C with plan := Api.Request.crossed }

/-- A wrong command line: one that answers that its time ran out, whatever a command found. -/
@[expose]
def Cli.timesOut (C : Cli) : Cli := { C with answer := fun _ => .timedOut }

/-- A wrong command line: one that writes what a command says bare, with no `linger: ` and no
line of its own. -/
@[expose]
def Cli.bare (C : Cli) : Cli := { C with render := fun said => said.text ++ "\n" }

/-- A wrong command line: one whose words name the commands of `Commands.aliased`, a command's
spellings each its own row. -/
@[expose]
def Cli.aliased (C : Cli) : Cli :=
  { C with lookup := fun word => Commands.aliased.find? fun command => command.word == word }

/-- A wrong command line: one whose version line, for linger's version `versionNumber`, writes its
build by hand, 241. -/
@[expose]
def Cli.hardcoded (C : Cli) (versionNumber : String) : Cli :=
  { C with
    versionLine :=
      "linger " ++ versionNumber ++ " build " ++ toString (241 : Nat) ++ " serve " ++
        Serve.protocolVersion }

/-- A wrong command line: one that answers `done`, whatever a command found
(`Serve.doneAnyway`). -/
@[expose]
def Cli.doneAnyway (C : Cli) : Cli := { C with answer := Serve.doneAnyway }

/-- A wrong command line: one whose record's fields are `Fields.namedTwice`, the name and the
description both the user's and both what the user calls the session. -/
@[expose]
def Cli.namedTwice (C : Cli) : Cli := { C with fields := Fields.namedTwice }

/-- A wrong command line: one whose every answer exits 0. -/
@[expose]
def Cli.zero (C : Cli) : Cli := { C with code := fun _ => 0 }

/-- A wrong command line: one whose answers' codes are those linger gave before a status said
which signal it stood for (`Os.Answer.lumped`). -/
@[expose]
def Cli.lumped (C : Cli) : Cli := { C with code := Os.Answer.lumped }

/-- **The command line means one thing**, of the command line `C` and linger's version: every
command line goes where `Entry.Route.of` says; the request of a command line that reaches the
session CLI is its first word's operation; a request takes its operation's transition
(`Api.Request.act`); a command answers what is true of what it found (`Api.Found.answer`); what a
command says is `linger: ` and the text on a line of its own, which starts a line on a terminal it
has just handed back; each operation has one word, and no other word names it; the table lists
each operation once, in order; help lists each command's line, in table order; each word of the
table names its own command, and its line begins with it and a space; and the version line names
linger's version, this build and the protocol version `serve` speaks. -/
@[expose, reducible]
def CliOneMeaning (C : Cli) (versionNumber : String) : Prop :=
  C.route = Entry.Route.of ∧
    (∀ args argv request,
      Entry.Route.of args = .session argv →
        C.parse argv = some request → (C.lookup (argv.headD "")).map (·.op) = some request.op) ∧
    C.plan = Api.Request.act ∧
    C.answer = Api.Found.answer ∧
    (∀ said : Api.Said,
      C.render said = (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n") ∧
    (∀ op : Commands.Op,
      ∃ word,
        (C.lookup word).map (·.op) = some op ∧
          ∀ other, (C.lookup other).map (·.op) = some op → other = word) ∧
    C.table.map (·.op) = Commands.Op.all ∧
    C.helpLines = C.table.map C.helpLine ∧
    (∀ command ∈ C.table,
      C.lookup command.word = some command ∧
        ∃ rest, C.helpLine command = command.word ++ " " ++ rest) ∧
    C.versionLine =
      "linger " ++ versionNumber ++ " build " ++ toString C.build ++ " serve " ++
        Serve.protocolVersion

end Linger.App

namespace Linger.App.Signals

/-- The status a program that could not start gives, as a shell or `env -C` reports it: 125 when
its directory cannot be entered, 127 when no program of its name is found, and 126 when the
program cannot be run. -/
@[expose]
def startStatus : Session.Spawn.Failure → UInt8
  | .directory _ => 125
  | .notFound _ => 127
  | .notRunnable _ => 126

/-- Every exit status and every environment variable linger reads means what its standard says:
each answer's code on the command line `C` (`Os.Answer.standard`), the status of a program that
could not start in the session's process `P` (`startStatus`), and in the environment policy `E`, NO_COLOR and TERM
(`Os.Env.colorOf`), SHELL (`Os.Env.shellPolicy`), LINGER_NO_DETACH_KEY (`Os.Env.detachPolicy`),
and HOME, for the remote hosts file (`Os.Env.remotesOf`) and for where a resume runs
(`Os.Env.resumeOf`). -/
@[expose, reducible]
def Standard (C : Cli) (P : Session.Process) (E : Os.Env.Policy) : Prop :=
  C.code = Os.Answer.standard ∧
    P.failureStatus = startStatus ∧
    E.withColor = Os.Env.colorOf ∧
    E.shellOf = Os.Env.shellPolicy ∧
    E.detachEnabled = Os.Env.detachPolicy ∧
    E.remotesFile = Os.Env.remotesOf ∧ E.resumeDir = Os.Env.resumeOf

end Linger.App.Signals

namespace Linger.App

/-! ## What linger writes to a terminal -/

/-- **Everything linger writes to a terminal is clean text** (`Display.Clean`), given listings
(`Display.Listings`), which lay out a row, print rows and write a notification, and what `serve`
reads and writes as JSON (`Serve.Json`), whose records `serve` and `ls --porcelain` give; how a
session boots, loads a handoff and steps, and what its
`info` replies say; a chooser (`Selector.Machine`), which steps on a key, enters with its first
listing, lists its rows again, paints them and takes the terminal and gives it back with its two
sequences; and how the terminal toolkit writes a title, a title's update, a screen's text, its
history and the sequence that leaves it: a row's text is printable (`Display.Printable`), and a
listing and a notification are clean; each key and field of a record is printable, so of the
characters JSON escapes it holds only the line and paragraph separators; at every state a daemon
runs, its `info` reply is the UTF-8 of tabs, newlines and printable characters; at every state a
chooser holds (`Selector.Picker.Reached`), each frame and each of its rows is clean, and so is an
update to clean rows; and so are the chooser's two sequences, titles and their updates, a screen's
text, its history and the leave sequence. -/
@[expose, reducible]
def WritesClean {V S W F : Type} (L : Display.Listings) (J : Serve.Json)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × W)) (step : S → Session.Event → S × List F)
    (infoText : S → List UInt8) (Sel : Selector.Machine) (titleAnsi : String → List UInt8)
    (titleUpdate : V → String → List UInt8) (screenText history : V → List UInt8)
    (leaveAnsi : List UInt8) : Prop :=
  (∀ width layout info, ∀ c ∈ L.rowText width layout info, Display.Printable c) ∧
    (∀ withColor width rows, Display.Clean (L.terminalListing withColor width rows)) ∧
    (∀ rows record (key : String) (field : Display.Listing.Field),
      record ∈ J.records rows →
        record[key]? = some field → ∀ c ∈ key.toList ++ field.render.toList, Display.Printable c) ∧
    (∀ name notice, Display.Clean (L.notification name notice)) ∧
    (∀ (o : Session.Origin V) pre s,
      Session.reach boot load step o pre = some s →
        ∃ cs : List Char,
          infoText s = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs, c = '\t' ∨ c = '\n' ∨ Display.Printable c) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ snapshot statusOf loaded withColor savedTmux remoteAge cols rows,
          Display.Clean
              (Sel.frame s snapshot statusOf loaded withColor savedTmux remoteAge cols rows) ∧
            ∀
              row ∈
                Sel.frameRows s snapshot statusOf loaded withColor savedTmux remoteAge cols rows,
              Display.Clean row) ∧
    (∀ before after, (∀ row ∈ after, Display.Clean row) → Display.Clean (Sel.update before after)) ∧
    Display.Clean Sel.enterAnsi ∧
    Display.Clean Sel.exitAnsi ∧
    (∀ title, Display.Clean (titleAnsi title)) ∧
    (∀ v title, Display.Clean (titleUpdate v title)) ∧
    (∀ v, Display.Clean (screenText v)) ∧ (∀ v, Display.Clean (history v)) ∧ Display.Clean leaveAnsi

/-! ## What an upgrade carries over -/

/-- **An attach hands a daemon over exactly when it may**, as `plan` decides it of an attach's
mode, the attaching binary's build `b` and the daemon's `info` answer: it plans the handover
exactly when it is writable and the daemon can hand its session to this binary and is of an older
build; and after a writable attach of a daemon that can hand over, the daemon is of this build or
a later one, or the attach planned the handover and the daemon did not take it, which leaves its
build as it was. -/
@[expose, reducible]
def Handover.Exact (plan : Session.Mode → Nat → List (String × String) → Handover.Plan) : Prop :=
  ∀ (mode : Session.Mode) (b : Nat) (info : List (String × String)) (took : Bool),
    (plan mode b info = .handOver ↔
        mode = .writable ∧
          (Handover.Daemon.ofInfo info).hands = true ∧
          (Handover.Daemon.ofInfo info).older b = true) ∧
      (mode = .writable →
        (Handover.Daemon.ofInfo info).hands = true →
        (∃ n,
            Handover.after (plan mode b info) took (Handover.Daemon.ofInfo info) b = some n ∧
              b ≤ n) ∨
          plan mode b info = .handOver ∧
            took = false ∧
            Handover.after (plan mode b info) took (Handover.Daemon.ofInfo info) b =
              (Handover.Daemon.ofInfo info).build)

/-- **An upgrade carries the session over, and its new image goes on as the old one would**,
given the terminal's operations, the states its decoder's door admits (`decodable`) and whether
its parser holds no partial sequence (`quiet`), how a session boots, loads a handoff, steps and
saves a handoff, what a session shows (its terminal, its record fields, its `info` answer, the
status it has seen, its connections, when it asks to be woken and its scanner), the session's
process (`P`), which tells whether a binary takes a handoff, whether an upgrade proceeds and the
descriptors an upgrade's exec keeps, linger's client (`K`), whose `handover` plans what an attach
does with a daemon, and how an exec treats the descriptors it keeps (`exec`): a daemon saves a handoff exactly when the handoff loses nothing,
the session unended, its terminal quiet, every connection holding whole frames and no input owed
to its program; from a boot whose terminal a live session can hold, or from a handoff, the bytes
it saves load back to the world it saved, and the new image then asks for the effects the old one
would ask for on every later trace of events and shows after it what the old one would show; a
binary takes a handoff exactly when its own load resumes a session from it; an upgrade proceeds
exactly when the binary names the format this version writes and answers that it takes the
handoff; the exec keeps every descriptor the handoff names; and an attach hands a daemon over
exactly when it may (`Handover.Exact`). -/
@[expose, reducible]
def UpgradeContinues {V S F : Type} (init : Nat → Nat → V) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce : V → V) (decodable : V → Prop) (quiet : V → Bool)
    (boot : V → List (String × String) → List (String × String) → S)
    (load : List UInt8 → Option (S × Session.Handoff.World)) (step : S → Session.Event → S × List F)
    (save : S → Session.Handoff.World → Option (List UInt8)) (terminal : S → V)
    (fieldList infoFields : S → List (String × String)) (seen : S → Session.Seen)
    (roster : S → List Session.Client) (nextTick : S → Option Nat)
    (scanner : S → Terminal.Mediation.Scan) (P : Session.Process) (K : Client.Policy V)
    (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat) : Prop :=
  (∀ (o : Session.Origin V) (pre : List Session.Event) (w : Session.Handoff.World),
      (Session.saveAt boot load step save o pre w).isSome =
        ((Session.reach boot load step o pre).any
            (fun s => quiet (terminal s) && Session.Trace.quiescent roster pre s) &&
          w.ptyIn.isEmpty)) ∧
    (∀ (o : Session.Origin V),
      o.holds (Terminal.Vt.Live init feed resize quiesce decodable) →
        ∀ (pre rest : List Session.Event) (w : Session.Handoff.World),
          (Session.saveAt boot load step save o pre w).map (fun b => (load b).map Prod.snd) =
              (Session.saveAt boot load step save o pre w).map (fun _ => some w) ∧
            (Session.saveAt boot load step save o pre w).map
                (fun b => Session.traceAfter boot load step (.handed b) [] rest) =
              (Session.saveAt boot load step save o pre w).map
                (fun _ => Session.traceAfter boot load step o pre rest) ∧
            (Session.saveAt boot load step save o pre w).map
                (fun b =>
                  (Session.reach boot load step (.handed b) rest).map fun s =>
                    (terminal s, fieldList s, infoFields s, seen s, roster s, nextTick s,
                      scanner s)) =
              (Session.saveAt boot load step save o pre w).map
                (fun _ =>
                  (Session.reach boot load step o (pre ++ rest)).map fun s =>
                    (terminal s, fieldList s, infoFields s, seen s, roster s, nextTick s,
                      scanner s))) ∧
    (∀ (bytes : List UInt8), P.takes bytes = (load bytes).isSome) ∧
    (∀ (reported : Option (List Nat)) (taken : Option Bool),
      P.proceeds reported taken = true ↔
        (∃ formats, reported = some formats ∧ Session.Handoff.version ∈ formats) ∧
          taken = some true) ∧
    (∀ (pid : Nat) (w : Session.Handoff.World),
      w.fds.all (exec pid [w.childPid] (P.kept w)).2.2.contains = true) ∧
    Handover.Exact K.handover

/-! ## What each listing shows -/

/-- **Each listing shows exactly its records' fields**, given listings (`Display.Listings`), which
give a row's fields of a session's `info` answer and its socket's name, a row's text, its caption,
its program, its columns and its cells, and `ls --porcelain`'s text; statuses (`Display.Statuses`),
which hold the attention marks, the status icons and the names they read back from, and classify an
observation; the character a listing shows for one it may not print and each character's width; what
`serve` reads and writes as JSON (`Serve.Json`), whose records it gives of a listing's rows, and the
JSON lines that hold them; a chooser (`Selector.Machine`), which reads
that text and shows the fields of a target; linger's targets, whose `targetValid` says which words
are targets; and linger's import (`I`), which tells what a pane's dismissal leaves and the panes a
listing shows: a row's fields name its socket; a row's text reads only the keys a listing shows
(`Display.Listing.sources`), begins with its attention mark, its status icon and its name, and is no
wider than its width, or the four columns before its name and the name; its columns lay out its
text, padded with blanks, each as wide as the layout's span when the name fits its column, the first
two its mark and its icon, each with a blank; a cell reads only its sources
(`Display.Listing.cellSources`); the caption is the title, else the status text, else the
description, and never holds its program's command; `serve`'s records are the rows' fields, each
character as a listing shows it, and porcelain is those records, one JSON line each; the chooser
reads from porcelain the targets of the records and each one's fields, when each record's key is a
target and no two are the same; a pane's dismissal records the pane's end and touches no socket,
checkpoint, entry or notification socket, so that a later listing that keeps that end does not show
the pane; and each attention and state is the status of some observation. -/
@[expose, reducible]
def ListingExact {V : Type} (L : Display.Listings) (S : Display.Statuses) (textChar : Char → Char)
    (charWidth : Char → Nat) (J : Serve.Json) (encodeLines : Array Serve.Record → String)
    (Sel : Selector.Machine) (T : Target.Targets) (I : Import.Importer V) : Prop :=
  (∀ socketName info, (L.rowFields socketName info).lookup "name" = some socketName) ∧
    (∀ width layout info info',
      (∀ key ∈ Display.Listing.sources, info.lookup key = info'.lookup key) →
        L.rowText width layout info = L.rowText width layout info') ∧
    (∀ info : List (String × String),
      ((info.lookup "title").getD "" ≠ "" → L.caption info = (info.lookup "title").getD "") ∧
        ((info.lookup "title").getD "" = "" →
          (info.lookup "status_text").getD "" ≠ "" →
          L.caption info = (info.lookup "status_text").getD "") ∧
        ((info.lookup "title").getD "" = "" →
          (info.lookup "status_text").getD "" = "" →
          L.caption info = (info.lookup "description").getD "") ∧
        (L.program info = "" ∨
          ¬(Display.Listing.command (L.program info)).toList <:+: (L.caption info).toList)) ∧
    (∀ width layout (info : List (String × String)),
      (S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
            ' ' ::
            S.icon (S.ofName ((info.lookup "status").getD "")) ::
            ' ' :: ((info.lookup "name").getD "").toList.map textChar <+:
          L.rowText width layout info) ∧
        ∀ w,
          width = some w →
            ((L.rowText width layout info).map charWidth).sum ≤
              max w (4 + (((info.lookup "name").getD "").toList.map charWidth).sum)) ∧
    (∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (∃ blanks : List Char,
          (∀ c ∈ blanks, c = ' ') ∧
            (L.columns layout info).flatten = L.rowText none layout info ++ blanks) ∧
        ((((info.lookup "name").getD "").toList.map charWidth).sum ≤ layout.nameCol →
          (L.columns layout info).map (fun part => (part.map charWidth).sum) = layout.spans)) ∧
    (∀ i (info info' : List (String × String)),
      (∀ key ∈ Display.Listing.cellSources.getD i [], info.lookup key = info'.lookup key) →
        (L.cells info)[i]? = (L.cells info')[i]?) ∧
    (∀ rows,
      J.records rows =
          rows.map
            (fun row =>
              Display.Listing.Record.ofRow
                (row.map fun field => (field.1.map textChar, field.2.map textChar))) ∧
        L.porcelain rows = encodeLines (J.records rows).toArray) ∧
    (∀ rows,
      (∀ record ∈ J.records rows, T.targetValid (Serve.Record.key record) = true) →
        ((J.records rows).map Serve.Record.key).Nodup →
        ∃ snapshot,
          Sel.parseSnapshot (L.porcelain rows) = .ok snapshot ∧
            snapshot.candidates = (J.records rows).map Serve.Record.key ∧
            ∀ record ∈ J.records rows,
              Sel.row snapshot (Serve.Record.key record) = Display.Listing.Record.fields record) ∧
    (∀ (saved later : Session.Records) (pane : Import.Resurrect.Pane)
      (panes : List Import.Resurrect.Pane),
      (∀ name ∈ (I.dismiss saved pane.name).endings, name ∈ later.endings) →
        (I.dismiss saved pane.name).sockets = saved.sockets ∧
          (I.dismiss saved pane.name).checkpoints = saved.checkpoints ∧
          (I.dismiss saved pane.name).entries = saved.entries ∧
          (I.dismiss saved pane.name).notifies = saved.notifies ∧
          (∀ name,
            name ∈ (I.dismiss saved pane.name).endings ↔ name = pane.name ∨ name ∈ saved.endings) ∧
          pane ∉ I.listed later panes) ∧
    (∀ a s, ∃ o, S.classify o = { attention := a, state := s }) ∧
    ∀ (layout : Display.Listing.Layout) (info : List (String × String)),
      (L.columns layout info).take 2 =
        [[S.mark (S.ofAttentionName ((info.lookup "attention").getD "")), ' '],
          [S.icon (S.ofName ((info.lookup "status").getD "")), ' ']]

/-! ## Views that change only when their meaning does -/

/-- **Each view changes only when its meaning does**, given a chooser (`Selector.Machine`), which
steps, enters with a first listing and lists again, paints frames, their rows and the update between
two of them and says when its listings query remote hosts, the terminals it draws on (`ready`), how
such a terminal takes bytes and shows a row and its size, a session's step and the status it has
seen, and listings (`Display.Listings`), which compose a title, give the alerts of a listing, sort
its rows and order names: at every state a chooser holds, a relisting keeps the order of the rows
still listed and adds the new ones after them, unless it resorts, and keeps the query, taking the
descriptions it is given, and entering keeps the order shown, adds the new rows after it and keeps
the query, with the cursor on the focus when the query is empty and the focus is listed, and on the
first row otherwise; at every two states a chooser holds, the update between their frames brings a
ready terminal from the first frame to the second, leaves each row the two frames share as it was,
and costs no more than a cursor move and the row for each row that changed; a listing queries remote
hosts exactly when every event before it was a key, so before the first listing, or a refresh key
came since the last one; ticks leave the status a session has seen alone, at every state; a title
keeps its end for the attention summary; an alert names none before there is an earlier listing to
compare with, and then each session that came to ask since it, other than one's own, once when the
listing names each session once; a sort keeps the rows, puts those that need attention first, keeps
each row's place when no row's attention changed and every live row stays live, puts no ended row
above a live one of its attention, and orders the rows by attention, then lifecycle, then as they
were listed; and names compare as a strict total order that reads numbers by value. -/
@[expose, reducible]
def ViewsStable {T Row S F : Type} (Sel : Selector.Machine) (ready : T → Prop)
    (feed : T → List UInt8 → T) (getRow : T → Nat → Row) (colCount rowCount : T → Nat)
    (sessionStep : S → Session.Event → S × List F) (seen : S → Session.Seen)
    (L : Display.Listings) : Prop :=
  Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ resort ordered descriptions,
          (Sel.relist s resort ordered descriptions).candidates =
              (if resort then ordered
              else
                s.candidates.filter (fun t => ordered.contains t) ++
                  ordered.filter fun t => !s.candidates.contains t) ∧
            (Sel.relist s resort ordered descriptions).query = s.query ∧
            (Sel.relist s resort ordered descriptions).descriptions = descriptions) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun s =>
        ∀ shown focus ordered descriptions,
          (Sel.enter s shown focus ordered descriptions).candidates =
              shown.filter (fun t => ordered.contains t) ++
                ordered.filter (fun t => !shown.contains t) ∧
            (Sel.enter s shown focus ordered descriptions).query = s.query ∧
            (∀ t,
              focus = some t →
                s.query = "" →
                t ∈ ordered →
                (Sel.enter s shown focus ordered
                        descriptions).candidates[(Sel.enter s shown focus ordered
                        descriptions).cursor]? =
                  some t) ∧
            ((∀ t, focus = some t → s.query = "" → t ∉ ordered) →
              (Sel.enter s shown focus ordered descriptions).cursor = 0)) ∧
    Selector.Picker.Reached Sel.step Sel.enter Sel.relist
      (fun sa =>
        Selector.Picker.Reached Sel.step Sel.enter Sel.relist fun sb =>
          ∀ (na nb : Selector.Picker.Snapshot) (fa fb : String → Display.Status.Status)
            (la ca ta lb cb tb : Bool) (aa ab : Option Nat) (v : T),
            ready v →
              (∀ y < rowCount v,
                  getRow
                      (feed (feed v (Sel.frame sa na fa la ca ta aa (colCount v) (rowCount v)))
                        (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                          (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
                      y =
                    getRow (feed v (Sel.frame sb nb fb lb cb tb ab (colCount v) (rowCount v))) y) ∧
                (∀ y < rowCount v,
                  (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
                      (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? →
                    getRow
                        (feed v
                          (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                            (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
                        y =
                      getRow v y) ∧
                (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                      (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))).length ≤
                  ((List.range
                          (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v)).length).map
                      fun y =>
                      if
                          (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
                            (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? then
                        0
                      else
                        (Display.digits (y + 1)).length + 5 +
                          ((Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]?.getD
                              []).length).sum) ∧
    (∀ events : List Selector.Picker.Event,
      Selector.Picker.due Sel.fetch events = true ↔
        (∀ e ∈ events, e.isKey = true) ∨
          Selector.Picker.Event.key .refresh ∈
            events.reverse.takeWhile Selector.Picker.Event.isKey) ∧
    (∀ (s : S) (times : List Nat),
      seen (Session.trace sessionStep s (times.map Session.Event.tick)).1 = seen s) ∧
    (∀ (session application summary : String) (capacity : Nat),
      L.compose session application summary capacity =
        L.compose session application ""
            (capacity - (if summary.isEmpty then "" else " · " ++ summary).length) ++
          (if summary.isEmpty then "" else " · " ++ summary)) ∧
    (∀ (previous current : List (String × Display.Status.Attention)) (own name : String),
      L.announce none current own = [] ∧
        (name ∈ L.announce (some previous) current own ↔
          name ≠ own ∧
            (name, Display.Status.Attention.asked) ∈ current ∧
            (name, Display.Status.Attention.asked) ∉ previous) ∧
        ((current.map (·.1)).Nodup → (L.announce (some previous) current own).Nodup)) ∧
    (∀ {α : Type} (status : α → Display.Status.Status) (rows : List α),
      (L.sort status rows).Perm rows ∧
        ∃ first rest,
          L.sort status rows = first ++ rest ∧
            (∀ x ∈ first, (status x).attention ≠ .none) ∧
            ∀ x ∈ rest, (status x).attention = .none) ∧
    (∀ {α : Type} (status status' : α → Display.Status.Status) (rows : List α),
      (∀ x ∈ rows,
          status x = status' x ∨
            (status x).attention = (status' x).attention ∧
              ((status x).state = .working ∨
                (status x).state = .paused ∨
                (status x).state = .errored ∨ (status x).state = .idle) ∧
              ((status' x).state = .working ∨
                (status' x).state = .paused ∨
                (status' x).state = .errored ∨ (status' x).state = .idle)) →
        L.sort status rows = L.sort status' rows) ∧
    (∀ {α : Type} (status : α → Display.Status.Status) (rows first rest : List α),
      L.sort status rows = first ++ rest →
        ∀ x ∈ first,
          ((status x).state = .exitedOk ∨
              (status x).state = .exitedBad ∨ (status x).state = .resumable) →
            ∀ y ∈ rest,
              (status y).attention = (status x).attention →
                ¬((status y).state = .errored ∨
                    (status y).state = .working ∨
                    (status y).state = .paused ∨ (status y).state = .idle)) ∧
    (∀ {α : Type} (status : α → Display.Status.Status) (earlier : α → α → Prop) (rows : List α),
      rows.Pairwise earlier →
        (L.sort status rows).Perm rows ∧
          (L.sort status rows).Pairwise fun a b =>
            Display.View.needs (status a).attention < Display.View.needs (status b).attention ∨
              Display.View.needs (status a).attention = Display.View.needs (status b).attention ∧
                (Display.View.lifecycle (status a).state < Display.View.lifecycle (status b).state ∨
                  Display.View.lifecycle (status a).state =
                      Display.View.lifecycle (status b).state ∧
                    earlier a b)) ∧
    (∀ a b c : String,
      L.before a a = false ∧
        (L.before a b = true → L.before b c = true → L.before a c = true) ∧
        (a ≠ b → L.before a b = true ∨ L.before b a = true)) ∧
    ∀ (p q : String) (n m : Nat),
      n < m →
        (∀ c, p.toList.getLast? = some c → c.isDigit = false) →
        (∀ c, q.toList.head? = some c → c.isDigit = false) →
        L.before (p ++ toString n ++ q) (p ++ toString m ++ q) = true

end Linger.App
