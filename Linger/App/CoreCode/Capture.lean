module

public import Linger.App.CoreSpec.Commands
public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Checkpoint

public section

/-! # Linger.App.Capture — the steps of `capture` of a saved session

A capture of a name no live session holds reads the name's checkpoint as every offline reader
does, holding both of its locks, and writes what it rendered only once it has let them go
(`locks_to_read_holds`): its write waits for whoever reads it, a pager that is not reading or
a pipe nobody reads, and an attach or a resume that starts the session meanwhile waits for the
locks only as long as a load and a render take. The shell runs the phases `phases` cuts the
steps into, in order, each run of steps between an `acquire` and the next `release` inside one
hold of the locks, and what it shows of the files it read is what `shows` decides. -/

namespace Linger.App.Capture

/-- The steps of `capture` of a saved session: take the name's locks, load its checkpoint and
render it, let the locks go, and then write what it rendered. -/
def plan : List Step := [.acquire, .load, .render, .release, .write]

/-- The phases of `steps` once `held`, the steps gathered since an unmatched `acquire`, if any:
the steps from an `acquire` to the next `release`, or to the end, run in one hold of the locks, a
second `acquire` or an unmatched `release` changes nothing, and every other step runs alone,
holding no lock. -/
def phasesFrom : Option (List Step) → List Step → List Phase
  | none, [] => []
  | some inside, [] => [.locked inside]
  | held, step :: rest =>
    match step, held with
    | .acquire, none => phasesFrom (some []) rest
    | .acquire, some inside => phasesFrom (some inside) rest
    | .release, some inside => .locked inside :: phasesFrom none rest
    | .release, none => phasesFrom none rest
    | step, some inside => phasesFrom (some (inside ++ [step])) rest
    | step, none => .unlocked step :: phasesFrom none rest

/-- The phases the shell runs a plan's steps in, holding no lock when it begins
(`locks_to_read_holds`). -/
def phases (steps : List Step) : List Phase := phasesFrom none steps

/-- What a capture of a name no live session holds shows (`resume_restores`), from the bytes it
read of the name's checkpoint and, when it has none, of its final screen, `none` for no file: the
terminal a checkpoint that loads holds (`Checkpoint.loadBytes`), and with no checkpoint the one a
final screen that loads holds. A file that does not load is damaged, never taken for no file, so
a damaged checkpoint is never passed over for the final screen; and a name with neither has no
session. -/
def shows (saved final : Option ByteArray) : Shown Terminal.Vt.Vt :=
  match saved, final with
  | some bytes, _ =>
    ((Linger.Session.Checkpoint.loadBytes bytes).map fun ck => .screen ck.vt).getD
      (.damaged .checkpoint)
  | none, some bytes =>
    ((Linger.Session.Checkpoint.loadBytes bytes).map fun ck => .screen ck.vt).getD
      (.damaged .finalScreen)
  | none, none => .missing

end Linger.App.Capture
