module

public import Linger.Os.CoreSpec

public section

/-! # Linger.Os.Env — what an environment value means

The runtime reads SHELL, LINGER_NO_DETACH_KEY, the chooser's LINGER_SESSION, the remotes
file's HOME and a resume's HOME once each, and NO_COLOR and TERM once for each listing that may
color, those of `ls` and the chooser's, and passes the result here, so what an unset or empty value means
is a pure decision with a theorem (`Linger/Os/Proofs/Env.lean`). The suites run the program with
both. The modes linger gives the directories it keeps sessions in and the files it writes there
are fixed here too, since no value of the environment changes them, the umask included
(`user_alone`). Each of these is a field of one policy, `Linger.Os.env`, which `signals_standard`
and `user_alone` state, and the runtime reads it through the names below, each its field.
-/

namespace Linger.Os

/-- linger's environment policy: what the values of SHELL, HOME, LINGER_NO_DETACH_KEY, NO_COLOR
and TERM mean, unset and empty included, and the modes linger gives the directories it keeps
sessions in and the files it writes there. The names of `Linger.Os.Env` give each field. -/
def env : Env.Policy where
  shellOf
    | some shell => if shell.isEmpty then "sh" else shell
    | none => "sh"
  remotesFile
    | some dir => if dir.isEmpty then none else some (dir ++ "/.config/linger/remotes")
    | none => none
  detachEnabled readOnly flag := readOnly || flag.isNone
  resumeDir home saved savedIsDir :=
    if savedIsDir then some saved
    else
      match home with
      | some dir => if dir.isEmpty then none else some dir
      | none => none
  withColor terminal noColor term :=
    terminal && (noColor.getD "").isEmpty && !["", "dumb"].contains (term.getD "")
  dirMode := 0o700
  fileMode := 0o600

namespace Env

/-- The program a session starts without a command: `$SHELL`, or `sh` when SHELL is
unset or empty, since an empty word names no program (`env`'s `shellOf`). -/
def shellOf : Option String → String := env.shellOf

/-- The remote hosts file, `$HOME/.config/linger/remotes`. An unset or empty HOME
configures none: a fallback such as world-writable `/tmp` would let another
account choose the hosts (`env`'s `remotesFile`). -/
def remotesFile : Option String → Option String := env.remotesFile

/-- Whether the detach key detaches. A read-only view forwards no input and raw mode
clears ISIG, so the key is its only exit; `LINGER_NO_DETACH_KEY`, set to any value,
disables it for writable attach only (`env`'s `detachEnabled`). -/
def detachEnabled : Bool → Option String → Bool := env.detachEnabled

/-- Where a resumed session runs: its saved directory while that is a directory, else `$HOME`.
An unset or empty HOME names none, so the resume refuses rather than run anywhere else
(`env`'s `resumeDir`). -/
def resumeDir : Option String → String → Bool → Option String := env.resumeDir

/-- Whether linger colors what it writes: exactly when it goes to a terminal, NO_COLOR is unset
or empty, since a NO_COLOR of any other value turns color off (no-color.org), and TERM names a
terminal other than `dumb`, which takes no escape sequences. An unset or empty TERM names no
terminal (`env`'s `withColor`). -/
def withColor : Bool → Option String → Option String → Bool := env.withColor

/-- The session linger runs inside: `LINGER_SESSION`, which a session's start sets to its ID,
when it is set and not empty; none when it is unset or empty, since an empty word names no
session. -/
def inSession (value : Option String) : Option String := value.filter (!·.isEmpty)

/-- The mode of each directory linger keeps its sessions in: its owner reads, writes and enters
it, and no one else does anything (`env`'s `dirMode`, which `user_alone` states). -/
def dirMode : UInt32 := env.dirMode

/-- The mode of each file linger writes in those directories: its owner reads and writes it, and
no one else does anything (`env`'s `fileMode`, which `user_alone` states). -/
def fileMode : UInt32 := env.fileMode

end Env

end Linger.Os
