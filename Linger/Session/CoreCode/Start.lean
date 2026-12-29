module

public import Linger.Session.CoreSpec
import Linger.Os.CoreCode.Env

public section

namespace Linger.Session.Start

def heard : Look → Option Heard
  | .absent => some .nobody
  | .busy | .lost | .silent => none
  | .ending => some .ended
  | .answered fields =>
    some (if (fields.lookup "exit").isSome || (fields.lookup "saved").isSome then .ended else .live)
  | .refused => some .live

def unreached : Os.Connect.Failure → Look
  | .busy => .busy
  | .refused | .missing | .failed => .absent

def plan (heard : Heard) (saved : Bool) : Plan :=
  match heard with
  | .live => .running
  | .ended => .ending
  | .nobody => if saved then .saved else .take

def result (heard : Heard) (saved : Bool) (fails : Option Spawn.Failure) : Result :=
  match plan heard saved with
  | .take =>
    match fails with
    | none => .started
    | some why => .failed why
  | holder => .held holder

def resumePlan (heard : Heard) (saved : Bool) : Resumption :=
  match heard with
  | .live => .running
  | .ended => .ending
  | .nobody => if saved then .resume else .missing

def savedOf : Os.Found Unit → Option Bool
  | .missing => some false
  | .found () => some true
  | .failed _ => none

def firstSave : Names.Call := .link

inductive Report where
  | started
  | running
  | saved (why : List UInt8)
  | failed (status : UInt8) (why : List UInt8)
  | missing (why : List UInt8)
  deriving Repr, DecidableEq

def Report.encode : Report → List UInt8
  | .started => [0]
  | .running => [1]
  | .saved why => 2 :: why
  | .failed status why => 3 :: status :: why
  | .missing why => 4 :: why

def Report.decode : List UInt8 → Option Report
  | [0] => some .started
  | [1] => some .running
  | 2 :: why => some (.saved why)
  | 3 :: status :: why => some (.failed status why)
  | 4 :: why => some (.missing why)
  | _ => none

def programOf (shell : String) : List String → String × Array String
  | [] => (shell, #[])
  | program :: words => (program, words.toArray)

def readVar (entries : List (List UInt8)) (name : String) : Os.Env.PathRead :=
  Linger.Os.Env.pathOf (valueOf entries name)

def reset : Spawn.Reset :=
  { dispositions := true, mask := true, descriptors := true, hugePages := true }

def failureStatus : Spawn.Failure → UInt8
  | .directory _ => 125
  | .notFound _ => 127
  | .notRunnable _ => 126

def unsaved : Linger.Os.Answer := .failed

def metadata (name pid created cmd dir : String) (saved : Option String) : List (String × String) :=
  [("name", name), ("pid", pid), ("created", created), ("cmd", cmd), ("start_dir", dir)] ++
    match saved with
    | some savedDir => if savedDir = dir then [] else [("saved_dir", savedDir)]
    | none => []

def started (starter : String) : List (String × String) := [("started_by", starter)]

def proceeds (took : Bool) : Bool := took

def begins (_saved : Bool) : Bool := true

def keeps (taken : Bool) : Bool := !taken

def answer (took : Bool) (said : Option Bool) : Answer :=
  match said with
  | some runs => if !took && runs then .started else .notStarted
  | none => if took then .notStarted else .unknown

end Linger.Session.Start
