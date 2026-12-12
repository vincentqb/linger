module

public import Linger.Session.CoreSpec
import Terminal.CoreCode.Mediation

public section

/-! # Linger.Session.Start — what `start` and `resume` do with a name

`start` runs a program in a new session under a name no session holds. It never takes a name
from a live session or from a saved one, and never resumes one (`plan`). `resume` runs a saved
session's program again and never starts a new session (`resumePlan`). The daemon decides
holding the name, and tells the command that started it what it did (`Report`), through a file
that command named. -/

namespace Linger.Session.Start

/-- What `start` does with a name, given whether a live session and a saved one hold it. A live
session comes first: its daemon owns the saved state too. -/
def plan (live saved : Bool) : Plan := if live then .running else if saved then .saved else .take

/-- What a start of a name comes to, given whether a live session and a saved one hold it and
how its program's start went, `none` when it started: a session that holds the name keeps it, as
`plan` says which, so the program runs only under a name no session holds, and one that could
not start there fails for its own reason. The daemon and the command decide whether to start
before the program's start, by the result of one that goes: a held name is held whatever the
start would do. -/
def result (live saved : Bool) (fails : Option Spawn.Failure) : Result :=
  match plan live saved with
  | .take =>
    match fails with
    | none => .started
    | some why => .failed why
  | holder => .held holder

/-- What `resume` does with a name. -/
inductive Resumption where
  /-- A live session holds the name: its program already runs, and nothing changes. -/
  | running
  /-- A saved session holds the name, an ended one included: its program runs again, in its
  saved directory and on its last screen. -/
  | resume
  /-- No session holds the name, and none starts. -/
  | missing
  deriving Repr, DecidableEq

/-- What `resume` does with a name, given whether a live session and a saved one hold it: it
starts only a saved session, never a new one, and a live session comes first. -/
def resumePlan (live saved : Bool) : Resumption :=
  if live then .running else if saved then .resume else .missing

/-- What a daemon started for `start` tells the command that started it. -/
inductive Report where
  /-- The program runs in the new session. -/
  | started
  /-- A live session holds the name, so nothing started. -/
  | running
  /-- A saved session holds the name, so nothing started. -/
  | saved
  /-- The program could not start: `status` is what a shell or `env` reports for that, and
  `why` says why. -/
  | failed (status : UInt8) (why : List UInt8)
  deriving Repr, DecidableEq

/-- The report's bytes; `decode` reads them back (`decode_encode`). -/
def Report.encode : Report → List UInt8
  | .started => [0]
  | .running => [1]
  | .saved => [2]
  | .failed status why => 3 :: status :: why

/-- The report these bytes hold, or `none` for bytes no report has. -/
def Report.decode : List UInt8 → Option Report
  | [0] => some .started
  | [1] => some .running
  | [2] => some .saved
  | 3 :: status :: why => some (.failed status why)
  | _ => none

/-- The program a daemon starts, and its arguments: a command's first word and the rest of its
words, verbatim and with no shell between, or without a command the session's shell, alone. -/
def programOf (shell : String) : List String → String × Array String
  | [] => (shell, #[])
  | program :: words => (program, words.toArray)

/-- The variables a session sets for its program: the session's ID (`Linger.Session.Names`),
which no rename changes, the terminal linger is: an xterm of 256 colours that keeps and
repaints 24-bit colour too, with linger's version, and `NOTIFY_SOCKET`, the path of the socket
its daemon reads the program's `sd_notify` notifications from, as systemd sets it for a
service. -/
def session (id notify : String) : List (String × String) :=
  [("LINGER_SESSION", id), ("TERM", "xterm-256color"), ("COLORTERM", "truecolor"),
    ("TERM_PROGRAM", "linger"), ("TERM_PROGRAM_VERSION", Terminal.Mediation.versionNumber),
    ("NOTIFY_SOCKET", notify)]

/-- What a session's program reads unlike the command that asked for the session, whose
environment's variables `names` names: none of linger's own variables (`lingers`), then the
session's (`session`). -/
def environment (id notify : String) (names : List String) : List (String × Option String) :=
  (names.filter lingers).map (fun key => (key, none)) ++
    (session id notify).map fun (key, value) => (key, some value)

/-- What a session's program reads as the command that asked for the session had it, though its
daemon runs with another environment, `own`, as the shell that started the daemon passed it on:
each of `own`'s variables that the command's environment, `command`, lacks, unset, and each of
`command`'s that `own` lacks or holds otherwise, set as `command` has it, the first pair of a name
counting in each. -/
def fromCommand (own command : List (String × String)) : List (String × Option String) :=
  ((own.map (·.1)).filter fun key => (command.lookup key).isNone).map (fun key => (key, none)) ++
    ((command.map (·.1)).filter fun key => own.lookup key != command.lookup key).map fun key =>
      (key, command.lookup key)

/-- The words that begin the bytes in which a command hands its environment to the daemon it
begins (`handEnvironment`): the format's name and version, and how many variables follow. -/
def handedHeader (count : Nat) : String := s!"linger-env 1 {count}"

/-- The most bytes a daemon reads of the environment handed to it, more than an exec takes of
words and environment together: at most 6 MiB on Linux and 1 MiB on macOS. -/
def handedCap : Nat := 8 * 1024 * 1024

/-- The bytes in which a command hands its environment, `vars`, to the daemon it begins, which
reads them on its descriptor 3: the header (`handedHeader`) and then each variable as
`NAME=VALUE`, each followed by NUL. `takeEnvironment` reads them back. -/
def handEnvironment (vars : List (String × String)) : ByteArray :=
  vars.foldl (fun bytes (key, value) => (bytes ++ s!"{key}={value}".toUTF8).push 0)
    ((handedHeader vars.length).toUTF8.push 0)

/-- The environment `handEnvironment` handed in `bytes`, its variables in order, `none` for bytes
it did not write: UTF-8 that NUL ends, in parts that NUL separates, the first the header, which
counts the others, and each other a name of at least one character, `=`, and its value. -/
def takeEnvironment (bytes : ByteArray) : Option (List (String × String)) := do
  let header :: rest := (← String.fromUTF8? bytes).splitOn "\x00" | none
  guard (rest.getLast? == some "")
  let entries := rest.dropLast
  guard (header == handedHeader entries.length)
  entries.mapM fun entry =>
      match entry.splitOn "=" with
      | key :: first :: more =>
        if key.isEmpty then none else some (key, "=".intercalate (first :: more))
      | _ => none

/-- What a session's program starts without, of the process state its daemon would pass on, and
through the daemon the command that asked for the session: every signal goes back to its default
action, none stays blocked, and no descriptor stays open past the three of its terminal. -/
def reset : Spawn.Reset := { dispositions := true, mask := true, descriptors := true }

/-- The status `start` returns for a program that could not start, as a shell or `env -C`
reports it: 125 when its directory cannot be entered, 127 when no program of its name is found,
and 126 when the program cannot be run. -/
def failureStatus : Spawn.Failure → UInt8
  | .directory _ => 125
  | .notFound _ => 127
  | .notRunnable _ => 126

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

/-- The daemon's decision before its session's program starts: it starts it exactly when a save on
disk holds the session, its first, for a new session, or the checkpoint a resume loads, and starts
nothing for a session no save holds, so that a session a crash ends once anyone heard it runs is
one a resume finds. -/
def begins (saved : Bool) : Bool := saved

/-- What a command answers once its request is decided, from whether the command took the ticket
and whether the program runs: that it runs only when the daemon took the ticket and ran it, and
otherwise that it does not. -/
def answer (took runs : Bool) : Answer := if !took && runs then .started else .notStarted

end Linger.Session.Start
