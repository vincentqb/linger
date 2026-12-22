module

import Linger.Session.CoreCode.Names
import Linger.Session.WorldCode.Names
import Linger.Session.WorldCode.Paths
import Verify.Harness

public section

/-! # Linger.Session.Suites.Sweep — the files no name leads to, swept

The check runs this process's sweep of the files no name leads to (`Shell.Names.sweep`) in a
scratch namespace of its own, whose files are as linger names them, made by hand, and looks at what
is there after it. A start that places the entry of the fresh ID it claimed once the sweep read the
names table does so as the sweep's step after that read (`Shell.Names.sweep`'s `between`). -/

namespace Linger.Session.Suites.Sweep

open Verify.Harness

/-- Session IDs, as `Names` draws them: a dot and 16 hexadecimal digits. -/
private def claimedId : String := ".00000000000000a1"

private def orphanId : String := ".00000000000000b2"

/-- A sweep that finds a fresh ID's claim lock, which no entry led to as it read the names table,
and the ID's entry placed after that read, as a start places the entry of the ID it claimed, keeps
both, since the ID's lock files go only as its locks are let go, while no entry leads to it
(`Locks.release`), as the socket lock the sweep took and kept shows; the files of an ID no name
leads to go. -/
private def claimed (root : System.FilePath) : IO Unit := do
  let state := root / "state"
  let dirs : Linger.Session.Shell.Paths.Dirs :=
    { sockets := (root / "run").toString, state := state.toString }
  for dir in [root / "run", state, state / ".locks", state / "logs", state / "names"] do
    IO.FS.createDirAll dir
    Os.Shell.chmod dir.toString 0o700
  let claimLock := state / ".locks" / s!"{claimedId}.lock"
  let entry := state / "names" / Linger.Session.names.entryFile "claimed"
  IO.FS.writeFile claimLock ""
  let orphan := [state / "logs" / s!"{orphanId}.log", state / ".locks" / s!"{orphanId}.lock"]
  for file in orphan do
    IO.FS.writeFile file ""
  let between ← IO.mkRef false
  let told ←
    Linger.Session.Shell.Paths.withDirs dirs <|
        Linger.Session.Shell.Names.sweep (between := do
          IO.FS.writeBinFile entry
              (ByteArray.mk (Linger.Session.names.entryBytes claimedId).toArray)
          between.set true)
  let taken ← (root / "run" / s!"{claimedId}.lock").pathExists
  let left ← orphan.filterM (·.pathExists)
  expect
      ((← between.get) && (← claimLock.pathExists) && (← entry.pathExists) && taken &&
        left.isEmpty &&
        told.orphans.isEmpty &&
        told.unread.isEmpty)
      s!"a sweep keeps a claim lock whose entry a start placed once the sweep read the names \
        table, and the entry, removes the files no name leads to and tells nothing (took its \
        locks {taken}, left {left}, told of {told.orphans} and {told.unread.map (·.1)})"

/-- The checks of the sweep of the files no name leads to, each in a scratch directory of its
own. -/
def run : IO Unit := do
  for (name, check) in [("claimed", claimed)] do
    IO.FS.withTempDir fun root => do
        try
          check (← IO.FS.realPath root)
        catch err =>
          expect false s!"the sweep's check {name} threw: {err}"

end Linger.Session.Suites.Sweep
