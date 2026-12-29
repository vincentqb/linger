module

public section

namespace Os

inductive Lack where
  | words
  | directory
  | descriptors
  deriving DecidableEq, Repr

def Lack.of (procfs : Bool) : List Lack := if procfs then [] else [.words, .directory, .descriptors]

def Lack.line : Lack → String
  | .words => "this host has no /proc, so no session shows its foreground program or its directory"
  | .directory =>
    "this host has no /proc, so a checkpoint keeps the directory its session started in, which a \
    resume reopens"
  | .descriptors =>
    "this host has no /proc, so a daemon keeps the descriptors from 10 up that the command that \
    started it left open"

end Os
