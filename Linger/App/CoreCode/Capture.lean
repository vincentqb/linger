module

public import Linger.App.CoreSpec.Commands
public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Checkpoint

public section

namespace Linger.App.Capture

def plan : List Step := [.acquire, .load, .render, .release, .write]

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

def phases (steps : List Step) : List Phase := phasesFrom none steps

def shows (saved final : Os.Found ByteArray) : Shown Terminal.Vt.Vt :=
  match saved with
  | .found bytes =>
    ((Linger.Session.Checkpoint.loadBytes bytes).map fun ck => .screen ck.vt).getD
      (.damaged .checkpoint)
  | .failed why => .unread .checkpoint why
  | .missing =>
    match final with
    | .found bytes =>
      ((Linger.Session.Checkpoint.loadBytes bytes).map fun ck => .screen ck.vt).getD
        (.damaged .finalScreen)
    | .failed why => .unread .finalScreen why
    | .missing => .missing

end Linger.App.Capture
