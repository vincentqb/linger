module

public section

/-! # Os.Lack — what a host does not let a daemon tell

Lean 4.36 reads a process's words and directory only from files, which Linux's `/proc` holds, and
a session's daemon runs no tool, so on a host without `/proc`, as macOS, the daemon tells neither.
`Os.Shell.lacks` probes the host once a process, and the daemon logs each lack once an image. -/

namespace Os

/-- What a host does not let a session's daemon tell, as `Os.Shell.lacks` finds it. -/
inductive Lack where
  /-- The foreground program of a session's terminal, its words and its directory, which `ls`
  shows (`Os.Shell.foreground`). -/
  | words
  /-- The directory a session's program is in when its checkpoint is saved, which a resume
  reopens (`Os.Shell.dirOf`): the checkpoint keeps the one the session started in. -/
  | directory
  deriving DecidableEq, Repr

/-- The lacks of a host that has Linux's `/proc` (`procfs`) or not: none, or both. -/
def Lack.of (procfs : Bool) : List Lack := if procfs then [] else [.words, .directory]

/-- What a daemon's log says of the lack. -/
def Lack.line : Lack → String
  | .words => "this host has no /proc, so no session shows its foreground program or its directory"
  | .directory =>
    "this host has no /proc, so a checkpoint keeps the directory its session started in, which a \
    resume reopens"

end Os
