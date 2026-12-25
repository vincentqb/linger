module

public import Linger.Session.CoreSpec
import Linger.Os.CoreCode.Env

public section

/-! # Linger.Session.Start — what `start` and `resume` do with a name

`start` runs a program in a new session under a name no session holds. It never takes a name
from a live session or from a saved one, and never resumes one (`plan`). `resume` runs a saved
session's program again and never starts a new session (`resumePlan`). The daemon decides
holding the name, and tells the command that started it what it did (`Report`), through a file
that command named. -/

namespace Linger.Session.Start

/-- What one ask of a daemon's `info` tells of the daemon that answers for the name, `none` when it
tells nothing: none answers when no daemon took the connection; one whose session ended told how,
or answered with an ending's fields, a program's `exit` or a saved session's `saved`; one that
answered otherwise, or refused, is live; and a connection lost, or silent through the wait, tells
nothing, since a daemon whose session ended stops answering before it lets the name go, nor does a
socket whose queue of connections was full, whose listener lives, and the claim of the name's locks
decides. -/
def heard : Look → Option Heard
  | .absent => some .nobody
  | .busy | .lost | .silent => none
  | .ending => some .ended
  | .answered fields =>
    some (if (fields.lookup "exit").isSome || (fields.lookup "saved").isSome then .ended else .live)
  | .refused => some .live

/-- What a look at a name's socket comes to when the connect fails, of how it failed: a socket
whose queue of connections was full, whose listener lives, is busy, and one no process listens on,
a path where nothing is and any other failure come to a look no daemon took. -/
def unreached : Os.Connect.Failure → Look
  | .busy => .busy
  | .refused | .missing | .failed => .absent

/-- What `start` does with a name, given what it heard of the daemon that answers for it and
whether a saved session holds it. A live session comes first: its daemon owns the saved state too.
Then one that ended, whose daemon holds the name until its last writes are over. -/
def plan (heard : Heard) (saved : Bool) : Plan :=
  match heard with
  | .live => .running
  | .ended => .ending
  | .nobody => if saved then .saved else .take

/-- What a start of a name comes to, given what it heard of the daemon that answers for it,
whether a saved session holds it and how its program's start went, `none` when it started: a
session that holds the name keeps it, as `plan` says which, so the program runs only under a name
no session holds, and one that could not start there fails for its own reason. The daemon and the
command decide whether to start before the program's start, by the result of one that goes: a held
name is held whatever the start would do. -/
def result (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) : Result :=
  match plan heard saved with
  | .take =>
    match fails with
    | none => .started
    | some why => .failed why
  | holder => .held holder

/-- What `resume` does with a name, given what it heard of the daemon that answers for it and
whether a saved session holds it: it starts only a saved session, never a new one, a live session
coming first and then one that ended, whose daemon holds the name until its last writes are over,
as the start's `plan` orders them (`resumeOf`). -/
def resumePlan (heard : Heard) (saved : Bool) : Resumption :=
  match heard with
  | .live => .running
  | .ended => .ending
  | .nobody => if saved then .resume else .missing

/-- Whether a saved session holds a name, of what a start's look at its checkpoint found: one does
where the look found the file, none does where the system said that no file is there, which ENOENT
alone says, and a look that failed otherwise tells nothing, so that the start starts nothing. -/
def savedOf : Os.Found Unit → Option Bool
  | .missing => some false
  | .found () => some true
  | .failed _ => none

/-- How a daemon places its new session's first checkpoint: by a link, which fails onto a name that
names a file, changing nothing (`Os.Shell.linkNew`), so that the first save never replaces a
checkpoint. -/
def firstSave : Names.Call := .link

/-- What a daemon a command began, for `start`, `resume` or `attach`, tells that command. -/
inductive Report where
  /-- The program runs in the new session. -/
  | started
  /-- A live session holds the name, so nothing started. -/
  | running
  /-- A saved session holds the name, so nothing started: `why` is the whole line the command says,
  which says whether its program ended, as the end record read under the name's locks says. -/
  | saved (why : List UInt8)
  /-- Nothing started: `status` is what the command answers, a refusal, linger's own failure or
  what a shell or `env` reports for a program that could not start, and `why` is the whole line
  the command says. -/
  | failed (status : UInt8) (why : List UInt8)
  /-- No session holds the name, so nothing started: `why` is the whole line the command says. -/
  | missing (why : List UInt8)
  deriving Repr, DecidableEq

/-- The report's bytes; `decode` reads them back (`decode_encode`). -/
def Report.encode : Report → List UInt8
  | .started => [0]
  | .running => [1]
  | .saved why => 2 :: why
  | .failed status why => 3 :: status :: why
  | .missing why => 4 :: why

/-- The report these bytes hold, or `none` for bytes no report has. -/
def Report.decode : List UInt8 → Option Report
  | [0] => some .started
  | [1] => some .running
  | 2 :: why => some (.saved why)
  | 3 :: status :: why => some (.failed status why)
  | 4 :: why => some (.missing why)
  | _ => none

/-- The program a daemon starts, and its arguments: a command's first word and the rest of its
words, verbatim and with no shell between, or without a command the session's shell, alone. -/
def programOf (shell : String) : List String → String × Array String
  | [] => (shell, #[])
  | program :: words => (program, words.toArray)

/-- What a daemon reads of a variable that names a path, SHELL or HOME, of the entries its command
handed it: what linger's environment policy reads of such a variable (`Linger.Os.Env.pathOf`), of
the value the entries give it as `getenv` finds it (`valueOf`), so that one whose bytes are not
UTF-8 is refused, and never read as unset or as another text. -/
def readVar (entries : List (List UInt8)) (name : String) : Os.Env.PathRead :=
  Linger.Os.Env.pathOf (valueOf entries name)

/-- What a session's program starts without, of the process state its daemon would pass on, and
through the daemon the command that asked for the session: every signal goes back to its default
action, none stays blocked, no descriptor stays open past the three of its terminal, and its
opt-out of transparent huge pages is cleared. -/
def reset : Spawn.Reset :=
  { dispositions := true, mask := true, descriptors := true, hugePages := true }

/-- The status `start` returns for a program that could not start, as a shell or `env -C`
reports it: 125 when its directory cannot be entered, 127 when no program of its name is found,
and 126 when the program cannot be run. -/
def failureStatus : Spawn.Failure → UInt8
  | .directory _ => 125
  | .notFound _ => 127
  | .notRunnable _ => 126

/-- What `start` answers when its session's first writes did not reach the disk: a time limit's
answer when the fence's deadline passed before they landed, as `timeout` answers, and linger's own
failure when one of them failed. -/
def unsaved (late : Bool) : Linger.Os.Answer := if late then .timedOut else .failed

/-- What a session's `info` reports of its start for its whole life: its name, its program's
pid, when it started, its command, the directory its program runs in, and, for a resume that runs
it elsewhere than its saved directory, that directory. -/
def metadata (name pid created cmd dir : String) (saved : Option String) : List (String × String) :=
  [("name", name), ("pid", pid), ("created", created), ("cmd", cmd), ("start_dir", dir)] ++
    match saved with
    | some savedDir => if savedDir = dir then [] else [("saved_dir", savedDir)]
    | none => []

/-- The fields of its record a session started new holds from its start: `started_by`, the name
of the client whose request started it, `cli` for the command line and the name a client of
`serve` gave in its `initialize`. Its checkpoint keeps it and a resume restores it, and nothing
after the start changes it (`started_by_kept`). -/
def started (starter : String) : List (String × String) := [("started_by", starter)]

/-- The daemon's decision at its commit point: it goes on to run the program exactly when it took
the request's ticket, and starts nothing when the command that asked took it first. -/
def proceeds (took : Bool) : Bool := took

/-- The daemon's decision before its session's program starts: it starts it whether or not a save
on disk holds the session, the checkpoint a resume loads or, for a new session, none yet. A start
waits for no save: the session's first save follows it, off the daemon's loop, and a session a
crash ends before that save is one no resume finds, which its record tells until a save lands
(`saves_told`). -/
def begins (_saved : Bool) : Bool := true

/-- The daemon's decision once its request ended without its program running: it keeps the
session's end record, its log and the name that leads to it exactly when the command that asked took
neither the request's ticket nor the daemon's report of that ending, so that they tell an ending no
command told, and otherwise keeps nothing, since the command told it, so that every ending is told
exactly once. -/
def keeps (taken : Bool) : Bool := !taken

/-- What a command answers once its request is decided, or once its waits for the daemon that took
the ticket run out, from whether the command took the ticket and what it knows of whether the
program runs, `none` when that daemon did not say: that it runs only when the daemon took the
ticket and ran it, that it cannot tell only when that daemon did not say, and otherwise that it
does not. -/
def answer (took : Bool) (said : Option Bool) : Answer :=
  match said with
  | some runs => if !took && runs then .started else .notStarted
  | none => if took then .notStarted else .unknown

end Linger.Session.Start
