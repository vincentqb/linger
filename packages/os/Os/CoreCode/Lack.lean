module

public section

/-! # Os.Lack — what a host keeps from a daemon

Lean 4.36 reads a process's words and directory, and which of its descriptors close on exec, only
from files, which Linux's `/proc` holds, and a session's daemon runs no tool, so on a host without
`/proc`, as macOS, the daemon tells neither of the first two and closes none of the descriptors the
command that started it left open from 10 up. `Os.Shell.lacks` probes the host once a process, and
the daemon logs each lack once an image. -/

namespace Os

/-- What a host keeps from a session's daemon, as `Os.Shell.lacks` finds it. -/
inductive Lack where
  /-- The foreground program of a session's terminal, its words and its directory, which `ls`
  shows (`Os.Shell.foreground`). -/
  | words
  /-- The directory a session's program is in when its checkpoint is saved, which a resume
  reopens (`Os.Shell.dirOf`): the checkpoint keeps the one the session started in. -/
  | directory
  /-- The descriptors from 10 up that the command that started a daemon left open across exec,
  which a fresh daemon closes (`Os.Shell.closeInherited`): the daemon keeps them. -/
  | descriptors
  deriving DecidableEq, Repr

/-- The lacks of a host that has Linux's `/proc` (`procfs`) or not: none, or all three. -/
def Lack.of (procfs : Bool) : List Lack := if procfs then [] else [.words, .directory, .descriptors]

/-- What a daemon's log says of the lack. -/
def Lack.line : Lack → String
  | .words => "this host has no /proc, so no session shows its foreground program or its directory"
  | .directory =>
    "this host has no /proc, so a checkpoint keeps the directory its session started in, which a \
    resume reopens"
  | .descriptors =>
    "this host has no /proc, so a daemon keeps the descriptors from 10 up that the command that \
    started it left open"

end Os
