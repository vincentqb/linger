module

public section

/-! # What exit-status headlines are stated in

The answers a command gives, as its exit status gives them: an answer of linger's own, the
signal that stopped it or the session it attached to or waited for, or the status of the program
the command waited for. An exit status is the operating system's, and the selector answers as
the session commands do, so the answers sit in the bottom layer, where
every component that answers can name them; the codes linger gave before a status said which
signal it stood for, which the kills put in place of the program's; the statuses and the
environment variables' meanings their standards give, which `signals_standard` holds linger's
parts to; and what an environment policy holds (`Env.Policy`), the variables' meanings and the
modes of what linger keeps, with the wrong policies the kills put in place of linger's. -/

namespace Linger.Os

/-- What a command answers, as its exit status gives it: an answer of linger's own, the signal
that stopped it or the session it attached to or waited for, or the status of the program the
command waited for. The statuses are a shell's, and a program may exit with one linger also uses,
as with `timeout` and `env`, so a status alone cannot tell the two apart; the porcelain output
says exactly. -/
inductive Answer where
  /-- It did what was asked. -/
  | done
  /-- It did not, refused or failed, and linger says why. -/
  | notDone
  /-- Its command line is not one linger takes. -/
  | usage
  /-- Its time limit passed first. -/
  | timedOut
  /-- linger failed, or could not find out what was asked. -/
  | failed
  /-- The program it was to run cannot be run. -/
  | cannotRun
  /-- The program, or the session, it names does not exist. -/
  | notFound
  /-- Its chooser was cancelled, by a key or by the end of its input, as fzf answers a chooser
  cancelled with Esc or ^C. -/
  | cancelled
  /-- The signal with this number stopped it, once it had handed its terminal back: it ends as
  the signal ends a program that does not catch it, which a shell reports as 128 plus the
  number. -/
  | stopped (signal : UInt8)
  /-- The session it attached to or waited for was saved when the signal with this number
  stopped its daemon, which a shell reports as it reports a job that signal stopped, 128 plus the
  number. -/
  | saved (signal : UInt8)
  /-- The program it waited for ended with this status, as a shell reports it: the program's
  code, or 128 plus the number of the signal that killed it. -/
  | program (status : UInt32)
  deriving Repr, DecidableEq

/-- Whether an answer is linger's own, and not the status a signal or a program gives. -/
@[expose]
def Answer.Own : Answer → Prop
  | .stopped _ | .saved _ | .program _ => False
  | _ => True

/-- The codes linger gave before a status said which signal it stood for: every signal that
stopped a command, or a session's daemon, gave 130, the status of SIGINT, which a cancelled
chooser also gives. -/
@[expose]
def Answer.lumped : Answer → UInt32
  | .done => 0
  | .notDone => 1
  | .usage => 2
  | .timedOut => 124
  | .failed => 125
  | .cannotRun => 126
  | .notFound => 127
  | .cancelled | .stopped _ | .saved _ => 130
  | .program status => status

/-- The exit status each answer gives, as its standard means it: 0, 1 and 2 for done, refused or
failed, and usage; 124 for a time limit, 125 for a failure of linger's own, 126 for a program
that cannot be run and 127 for one, or a session, that does not exist, as `timeout` and `env` use
them; 130 for a cancelled chooser, as fzf answers one; 128 + N for signal N, as a shell reports a
job the signal stopped; and a program's own status as it gave it. -/
@[expose]
def Answer.standard : Answer → UInt32
  | .done => 0
  | .notDone => 1
  | .usage => 2
  | .timedOut => 124
  | .failed => 125
  | .cannotRun => 126
  | .notFound => 127
  | .cancelled => 130
  | .stopped signal => 128 + signal.toUInt32
  | .saved signal => 128 + signal.toUInt32
  | .program status => status

/-- The program a session starts without a command, as SHELL names it: its value, when it is set
and not empty, and `sh` otherwise, since an empty word names no program. -/
@[expose]
def Env.shellPolicy (shell : Option String) : String := (shell.filter (· != "")).getD "sh"

/-- Whether the detach key detaches: always in a read-only view, which forwards no input, so the
key is its only exit, and in a writable one exactly when LINGER_NO_DETACH_KEY is unset. -/
@[expose]
def Env.detachPolicy (readOnly : Bool) (flag : Option String) : Bool := readOnly || flag.isNone

/-- The remote hosts file HOME names: `.config/linger/remotes` under a set and nonempty HOME, and
none under an unset or empty one, which names no directory. -/
@[expose]
def Env.remotesOf (home : Option String) : Option String :=
  (home.filter (· != "")).map (· ++ "/.config/linger/remotes")

/-- Where a resume runs: its saved directory while that is a directory, and otherwise a set and
nonempty HOME, or nowhere. -/
@[expose]
def Env.resumeOf (home : Option String) (saved : String) (savedIsDir : Bool) : Option String :=
  if savedIsDir then some saved else home.filter (· != "")

/-- Whether linger colors what it writes: when it writes to a terminal, NO_COLOR is unset or empty,
since a NO_COLOR of any other value turns color off (no-color.org), and TERM names a terminal
other than `dumb`, which takes no escape sequences; an unset or empty TERM names none. -/
@[expose]
def Env.colorOf (terminal : Bool) (noColor term : Option String) : Bool :=
  terminal && (noColor == none || noColor == some "") &&
    term.any fun name => name != "" && name != "dumb"

/-- What the values of the environment linger reads mean, and the modes it gives what it keeps:
`signals_standard` holds the meanings to their standards and `user_alone` states the modes. -/
structure Env.Policy where
  /-- The program a session starts without a command, of SHELL's value. -/
  shellOf : Option String → String
  /-- The remote hosts file, of HOME's value. -/
  remotesFile : Option String → Option String
  /-- Whether the detach key detaches, of whether the view is read-only and of
  LINGER_NO_DETACH_KEY's value. -/
  detachEnabled : Bool → Option String → Bool
  /-- Where a resume runs, of HOME's value, the saved directory and whether that is still a
  directory. -/
  resumeDir : Option String → String → Bool → Option String
  /-- Whether linger colors what it writes, of whether it writes to a terminal and of NO_COLOR's
  and TERM's values. -/
  withColor : Bool → Option String → Option String → Bool
  /-- The mode of each directory linger keeps its sessions in. -/
  dirMode : UInt32
  /-- The mode of each file linger writes in those directories. -/
  fileMode : UInt32

/-- A policy that colors by NO_COLOR's presence and ignores TERM, so that an empty NO_COLOR turns
color off and a `dumb` terminal takes escape sequences: `signals_standard` rejects it. -/
@[expose]
def Env.colorByPresence (E : Env.Policy) : Env.Policy :=
  { E with withColor := fun terminal noColor _ => terminal && noColor.isNone }

/-- A policy that starts `sh` whatever SHELL names: `signals_standard` rejects it. -/
@[expose]
def Env.fixedShell (E : Env.Policy) : Env.Policy := { E with shellOf := fun _ => "sh" }

/-- A policy whose detach key never detaches, so that a read-only view has no way out:
`signals_standard` rejects it. -/
@[expose]
def Env.neverDetaches (E : Env.Policy) : Env.Policy := { E with detachEnabled := fun _ _ => false }

/-- A policy that reads one remote hosts file whatever HOME is, unset or empty included, so that
another account could choose the hosts: `signals_standard` rejects it. -/
@[expose]
def Env.sharedRemotes (E : Env.Policy) : Env.Policy :=
  { E with remotesFile := fun _ => some "remotes" }

/-- A policy that resumes in the saved directory even once it is gone: `signals_standard` rejects
it. -/
@[expose]
def Env.goneResume (E : Env.Policy) : Env.Policy :=
  { E with resumeDir := fun _ saved _ => some saved }

/-- A policy whose directories every account may read and enter, 0755: `user_alone` rejects
it. -/
@[expose]
def Env.sharedDirs (E : Env.Policy) : Env.Policy := { E with dirMode := 0o755 }

/-- A policy whose files every account may read, 0644: `user_alone` rejects it. -/
@[expose]
def Env.sharedFiles (E : Env.Policy) : Env.Policy := { E with fileMode := 0o644 }

end Linger.Os
