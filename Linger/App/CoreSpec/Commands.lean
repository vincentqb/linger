module

public import Linger.Os.CoreSpec
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Attach

public section

namespace Linger.App.Entry

inductive Route where
  | selector (readOnly : Bool)
  | session (args : List String)
  deriving BEq, Repr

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

inductive Op where
  | attach
  | list
  | start
  | resume
  | send
  | detach
  | kill
  | rename
  | capture
  | resize
  | wait
  | serve
  | serveTable
  deriving Repr, DecidableEq

@[expose]
def Op.all : List Op :=
  [.attach, .list, .start, .resume, .send, .detach, .kill, .rename, .capture, .resize, .wait,
    .serve, .serveTable]

@[expose]
def Op.writes : Op → List String
  | .rename => ["name"]
  | _ => []

inductive Named where
  | first (count : Nat)
  | all
  deriving Repr, DecidableEq

@[expose]
def Named.Fits : Named → List String → List String → Prop
  | .first count, names, _ => names.length = count
  | .all, _, words => words = []

structure Command where
  word : String
  op : Op
  options : List String
  named : Named
  operands : String
  summary : String
  deriving Repr, DecidableEq

@[expose]
def Command.args (command : Command) : String :=
  String.intercalate " "
    (command.options.map (fun option => "[" ++ option ++ "]") ++
      if command.operands = "" then [] else [command.operands])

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
      summary := "Reopen a saved session, its command at the prompt" },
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

@[expose]
def summaryColumn : Nat := 42

@[expose]
def helpLine (command : Command) : String :=
  command.word ++ " " ++
    (command.args.pushn ' '
        (max 2
          (summaryColumn - Terminal.Vt.Ref.columns (command.word ++ " " ++ command.args).toList)) ++
      command.summary)

@[expose]
def usageLine (command : Command) : String :=
  if command.args.isEmpty then s!"usage: linger {command.word}"
  else s!"usage: linger {command.word} {command.args}"

@[expose]
def exitLine (status : UInt32) (meaning : String) : String :=
  (toString status).pushn ' ' (5 - Terminal.Vt.Ref.columns (toString status).toList) ++ meaning

@[expose]
def helpFooter (legend : List String) (counted : List Char) (code : Os.Answer → UInt32) :
    List String :=
  ["", "--help shows this; --version prints the version and state paths", ""] ++
    legend.map (fun line => if line = "Attention" ∨ line = "State" then line else "  " ++ line) ++
    ["Titles and ls --summary count " ++ String.intercalate " " (counted.map String.singleton), "",
      "Exit statuses: the program's own, when the command waits for it to end; 128+N when",
      "signal N stops the command, or the session it attaches to or waits for; otherwise"] ++
    Os.Answer.listed.map fun answer => "  " ++ exitLine (code answer) answer.meaning

-- \cite{posix}
structure Line where
  word : String
  options : List String
  names : List String
  words : List String
  deriving Repr, DecidableEq

@[expose]
def Line.render (line : Line) : List String :=
  line.word ::
    (line.options ++
      ((if line.names.any (·.startsWith "-") then ["--"] else []) ++ (line.names ++ line.words)))

@[expose]
def Line.ended (line : Line) : List String :=
  line.word :: (line.options ++ ("--" :: (line.names ++ line.words)))

end Linger.App.Commands

namespace Linger.App.Fields

inductive Kind where
  | human
  | machine
  deriving DecidableEq, Repr

inductive Owner where
  | user (op : Commands.Op)
  | program
  | linger
  deriving DecidableEq, Repr

structure Field where
  key : String
  kind : Kind
  owner : Owner
  role : String
  deriving DecidableEq, Repr

@[expose]
def owns (table : List Field) (owner : Owner) (key : String) : Bool :=
  table.any fun f => f.key == key && f.owner == owner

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
      role := "the caption an import gave the session" },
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

inductive Recovery (C : Type) where
  | fresh
  | resume (c : C)
  | refuse (answer : Os.Answer)
  deriving Repr, DecidableEq

end Linger.App

namespace Linger.App.Visit

inductive Step where
  | resume
  | show
  | tell (outcome : Linger.Session.Outcome)
  | discard
  deriving Repr, DecidableEq

inductive Viewer where
  | typist
  | agent
  | watcher
  deriving Repr, DecidableEq

end Linger.App.Visit

namespace Linger.App.Recovery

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

@[expose]
def begun (starts : Bool → Bool) : List Bool → Bool → Nat
  | [], _ => 0
  | found :: looks, began =>
    if found && starts began then begun starts looks true + 1 else begun starts looks began

@[expose]
def says (name : String) (unsent : Nat) : String :=
  s!"{unsent} bytes typed for '{name}' were not sent: its daemon did not take them in time"

end Linger.App.Attach

namespace Linger.App.Api

inductive View where
  | summary
  | resurrect
  | every (porcelain remote : Bool)
  | named (porcelain : Bool) (names : List String)
  deriving Repr, DecidableEq

inductive Input where
  | text (text : String)
  | stdin
  deriving Repr, DecidableEq

inductive Request where
  | attach (readOnly : Bool) (target : String) (command : List String)
  | list (view : View)
  | start (target program : String) (args : List String)
  | resume (target : String)
  | send (target : String) (input : Input)
  | detach (target : String)
  | kill (target : String)
  | rename (target new : String)
  | capture (history : Bool) (target : String)
  | resize (target : String) (cols rows : Nat)
  | wait (targets : List String)
  | serve
  | serveTable (readOnly : Bool) (target : String)
  deriving Repr, DecidableEq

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

@[expose]
def Request.argv (request : Request) : List String := request.line.render

@[expose]
def Request.Spelled : Request → Prop
  | .attach readOnly _ command => readOnly = true → command = []
  | .list (.named _ names) => names ≠ []
  | .send _ (.text text) => text ≠ "-"
  | .resize _ cols rows => Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows
  | .wait targets => targets ≠ []
  | _ => True

@[expose]
def Request.targets : Request → List String
  | .attach _ target _ | .start target .. | .resume target | .send target _ | .detach target |
    .kill target | .rename target _ | .capture _ target | .resize target .. |
    .serveTable _ target => [target]
  | .wait targets => targets
  | .list _ | .serve => []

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

inductive Act where
  | attach (mode : Session.Mode) (command : List String)
  | list (view : View)
  | start (program : String) (args : List String)
  | resume
  | deliver (bytes : List UInt8)
  | pipe
  | ask (request : Session.Wire.Msg)
  | rename (new : String)
  | serve
  | table (mode : Session.Mode)
  deriving Repr, DecidableEq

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

@[expose]
def Act.needsWire : Act → Bool
  | .attach .. | .table _ | .deliver _ | .pipe | .rename _ => true
  | .list _ | .start .. | .resume | .ask _ | .serve => false

inductive Found where
  | done
  | missing
  | refused
  | invalid
  | late
  | untold
  | unknown
  | unstarted (status : UInt8)
  | ended (ending : Session.Ending)
  | heard (answer : Os.Answer)
  | stopped (signal : UInt8)
  deriving Repr, DecidableEq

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
  | .heard answer => answer
  | .stopped signal => .stopped signal

@[expose]
def Found.worse (a b : Found) : Found := if a.answer.standard < b.answer.standard then b else a

structure Said where
  text : String
  fresh : Bool := false
  deriving Repr, DecidableEq

@[expose]
def Said.drawn (c : Char) : Char :=
  if c = '\n' then c else if Target.Name.bidiControl c then '\uFFFD' else Terminal.Render.scrub c

end Linger.App.Api

namespace Linger.App.Commands

@[expose]
def Op.finds : Op → Api.Found → Bool
  | _, .done | _, .refused | _, .invalid | _, .unknown | _, .heard _ => true
  | op, .missing => op != .start && op != .serve
  | op, .late => op != .serve
  | op, .untold => op != .list && op != .capture && op != .wait && op != .serve
  | op, .unstarted _ => op == .attach || op == .start || op == .resume || op == .serveTable
  | op, .ended _ => op == .attach || op == .wait || op == .serveTable
  | op, .stopped _ => op == .attach || op == .list

end Linger.App.Commands

namespace Linger.App.Entry

@[expose]
def internal : List String :=
  ["__handed", "__dirs", "__daemon", "__start", "__resume", "__work", "__handoff-formats"]

inductive Top where
  | help
  | version
  | request (request : Api.Request)
  | usage (command : Option Commands.Command)
  | internal
  deriving Repr, DecidableEq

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

inductive Stream where
  | out
  | err
  deriving Repr, DecidableEq

@[expose]
def Top.told : Top → Option (Stream × Os.Answer)
  | .help | .version => some (.out, .done)
  | .usage _ => some (.err, .usage)
  | .request _ | .internal => none

end Linger.App.Entry

namespace Linger.App

structure Cli where
  route : List String → Entry.Route
  table : List Commands.Command
  lookup : String → Option Commands.Command
  helpLine : Commands.Command → String
  helpLines : List String
  helpFooter : List String
  usageLine : Commands.Command → String
  complaint : Commands.Op → List String → Option String
  versionLine : String
  parse : List String → Option Api.Request
  plan : Api.Request → Api.Act
  answer : Api.Found → Os.Answer
  render : Api.Said → String
  fields : List Fields.Field
  code : Os.Answer → UInt32
  build : Nat
  worse : Api.Found → Api.Found → Api.Found
  ofCode : UInt32 → Os.Answer
  top : List String → Entry.Top
  uncaught : Os.Answer
  noThread : Api.Found

end Linger.App

namespace Linger.App

inductive Kept where
  | save (signal : Option UInt8)
  | unseen (outcome : Linger.Session.Outcome)
  | screen (outcome : Linger.Session.Outcome)
  | ending (outcome : Linger.Session.Outcome)
  | pane
  | nothing (dismissed : Bool)
  deriving Repr, DecidableEq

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

inductive Heard where
  | ended (ending : Linger.Session.Ending)
  | silent
  | refused
  | recorded (answer : Option Linger.Session.Ending)
  | held
  | elsewhere
  deriving Repr, DecidableEq

inductive Next where
  | answer (found : Api.Found)
  | again (heldSince : Option Nat)
  deriving Repr, DecidableEq

@[expose]
def Next.told : Next → Option Os.Answer
  | .answer found => some found.answer
  | .again _ => none

@[expose]
def decide (heldNameMs : Nat) (deadline heldSince : Option Nat) (now : Nat) : Heard → Next
  | .ended ending => .answer (.ended ending)
  | .refused => .answer .refused
  | .recorded none => .answer .missing
  | .recorded (some ending) => .answer (.ended ending)
  | .silent | .elsewhere => if deadline.any (· ≤ now) then .answer .late else .again none
  | .held =>
    let since := heldSince.getD now
    if since + heldNameMs ≤ now then .answer .unknown
    else if deadline.any (· ≤ now) then .answer .late else .again (some since)

end Linger.App.Wait

namespace Linger.App.Connect

@[expose]
def says (name : String) (asked : Bool) : String :=
  if asked then s!"asked session '{name}', which has not answered yet; waiting for it"
  else s!"no answer from session '{name}' yet; waiting for it"

end Linger.App.Connect

namespace Linger.App.Kill

inductive Heard where
  | free
  | asked
  | newer
  | held
  | ended
  deriving Repr, DecidableEq

@[expose]
def hears (e : Session.Ending) : Heard := if e.outlived then .asked else .ended

inductive Next where
  | answer (found : Api.Found)
  | again
  deriving Repr, DecidableEq

@[expose]
def says (name : String) : Heard → Option String
  | .asked =>
    some s!"waiting for session '{name}' to end; `linger kill {name}` again ends it by force"
  | .held => some (Connect.says name false)
  | .newer => some s!"session '{name}' ended; the name now belongs to a newer session"
  | .free | .ended => none

inductive Discard where
  | save
  | screen
  | ending
  | pane
  | nothing
  deriving Repr, DecidableEq

@[expose]
def Discard.found : Discard → Api.Found
  | .nothing => .missing
  | _ => .done

end Linger.App.Kill

namespace Linger.App.Named

inductive Heard where
  | listed (row : List (String × String))
  | recorded (answer : Option Linger.Session.Ending)
  | held
  deriving Repr, DecidableEq

inductive Next where
  | lists (row : List (String × String))
  | answer (found : Api.Found)
  deriving Repr, DecidableEq

end Linger.App.Named

namespace Linger.App.Send

inductive Heard where
  | typed (count : Nat)
  | cut
  | refused (why : String)
  | gone
  deriving Repr, DecidableEq

@[expose]
def says (name : String) (total : Nat) : Heard → List String
  | .typed count =>
    if total ≤ count then []
    else
      if count = 0 then [s!"no session '{name}'"]
      else [s!"session '{name}' ended: its program was given {count} of the {total} bytes sent"]
  | .cut => [s!"lost session '{name}': what was sent may or may not have reached it"]
  | .refused why => [why]
  | .gone => [s!"no session '{name}'"]

end Linger.App.Send

namespace Linger.App.Attach

@[expose]
def found : Session.Attach.End → Api.Found
  | .left | .detached => .done
  | .ended ending => .ended ending
  | .refused _ | .unanswered | .lost => .refused

end Linger.App.Attach

namespace Linger.App.Capture

inductive Step where
  | acquire
  | load
  | render
  | release
  | write
  deriving Repr, DecidableEq

@[expose]
def Step.waitsOutside : Step → Bool
  | .write => true
  | .acquire | .load | .render | .release => false

@[expose]
def work : (plan : List Step) → (held : Bool) → List (Step × Bool)
  | [], _ => []
  | .acquire :: rest, _ => work rest true
  | .release :: rest, _ => work rest false
  | step :: rest, held => (step, held) :: work rest held

inductive Phase where
  | locked (steps : List Step)
  | unlocked (step : Step)
  deriving Repr, DecidableEq

@[expose]
def Phase.work : Phase → List (Step × Bool)
  | .locked steps => steps.map (·, true)
  | .unlocked step => [(step, false)]

@[expose, reducible]
def LocksToRead (phases : List Step → List Phase) (plan : List Step) : Prop :=
  (∀ steps, (phases steps).flatMap Phase.work = work steps false) ∧
    (work plan false).map Prod.fst = [.load, .render, .write] ∧
    (.load, true) ∈ work plan false ∧
    ∀ step, (step, true) ∈ work plan false → step.waitsOutside = false

inductive File where
  | checkpoint
  | finalScreen
  deriving Repr, DecidableEq

inductive Shown (V : Type) where
  | screen (vt : V)
  | missing
  | damaged (file : File)
  | unread (file : File) (why : String)

@[expose]
def File.noun : File → String
  | .checkpoint => "checkpoint"
  | .finalScreen => "final screen"

end Linger.App.Capture

namespace Linger.App.Recovery

@[expose]
def writer (format : Nat) : String :=
  if format < Session.Checkpoint.version then "an older linger" else "a newer linger"

@[expose]
def says (file : Capture.File) (name path : String) : Os.Found ByteArray → String
  | .missing => s!"no session '{name}'"
  | .failed why =>
    s!"session '{name}': its {file.noun} {path} could not be read, so it stays as it is: {why}"
  | .found bytes =>
    match Session.Checkpoint.foreign bytes.data.toList with
    | some format =>
      s!"session '{name}': its {file.noun} {path} was written by {writer format}, in format \
        {format}, which this one does not read, so it stays as it is; use that linger"
    | none =>
      s!"session '{name}': its {file.noun} {path} is damaged and does not decode, so it stays \
        as it is"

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

structure Daemon where
  handoff : Option Nat
  build : Option Nat
  deriving Repr, DecidableEq

@[expose]
def Daemon.ofInfo (fields : List (String × String)) : Daemon :=
  { handoff := (fields.lookup "handoff").bind String.toNat?
    build := (fields.lookup "build").bind String.toNat? }

@[expose]
def Daemon.hands (d : Daemon) : Bool := d.handoff.any (Session.Handoff.formats.contains ·)

@[expose]
def Daemon.older (d : Daemon) (b : Nat) : Bool := d.build.all (· < b)

inductive Plan where
  | handOver
  | keep
  deriving Repr, DecidableEq

@[expose]
def after (p : Plan) (took : Bool) (d : Daemon) (b : Nat) : Option Nat :=
  match p, took with
  | .handOver, true => some b
  | _, _ => d.build

inductive Reach where
  | this
  | handover
  | older
  | newer
  deriving Repr, DecidableEq

@[expose]
def Reach.of (b : Nat) (fields : List (String × String)) : Reach :=
  let handing := (Daemon.ofInfo fields).hands && (Daemon.ofInfo fields).older b
  match (fields.lookup "wire").bind String.toNat? with
  | some level =>
    if level = Session.Wire.protocol then .this
    else if Session.Wire.protocol < level then .newer else if handing then .handover else .older
  | none => if handing then .handover else .older

@[expose]
def Reach.word : Reach → String
  | .this => "this"
  | .handover => "handover"
  | .older => "older"
  | .newer => "newer"

inductive Refusal where
  | older (level : Option Nat)
  | newer (level : Nat)
  deriving Repr, DecidableEq

@[expose]
def Refusal.of (fields : List (String × String)) : Refusal :=
  match (fields.lookup "wire").bind String.toNat? with
  | some level => if Session.Wire.protocol < level then .newer level else .older (some level)
  | none => .older none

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

end Linger.App.Handover

namespace Linger.App

structure Client.Policy (V : Type) where
  heldNameMs : Nat
  wait : Option Nat → Option Nat → Nat → Wait.Heard → Wait.Next
  kill : Kill.Heard → Kill.Next
  killHears : Session.Ending → Kill.Heard
  killSays : String → Kill.Heard → Option String
  named : String → Named.Heard → Named.Next
  kept : Option (List UInt8) → Bool → Bool → Bool → Kept
  discard : Kept → Kill.Discard
  recover : Bool → Os.Found ByteArray → Recovery (Session.Checkpoint.Ckpt V)
  visit : Visit.Viewer → Option (List UInt8) → List Visit.Step
  starts : Bool → Bool
  capture : List Capture.Step
  phases : List Capture.Step → List Capture.Phase
  shows : Os.Found ByteArray → Os.Found ByteArray → Capture.Shown V
  unloaded : Capture.File → String → String → Os.Found ByteArray → String
  unresolved : String → String → Session.Names.Unread → Os.Answer × String
  handover : Api.Act → Nat → List (String × String) → Handover.Plan
  reach : Nat → List (String × String) → Handover.Reach
  refusal : String → List (String × String) → String
  send : Nat → Send.Heard → Api.Found
  sendSays : String → Nat → Send.Heard → List String
  waitingSays : String → Bool → String
  attachFound : Session.Attach.End → Api.Found
  unsentSays : String → Nat → String
  summaryMs : Nat
  startWaitMs : Nat
  socketWaitCapMs : Nat
  takenWaitMs : Nat
  upgradeWaitMs : Nat

end Linger.App
