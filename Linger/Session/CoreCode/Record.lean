module

public import Linger.Session.CoreSpec.Values
import Linger.Session.CoreCode.Wire

public section

namespace Linger.Session

def outcomeFields : Outcome → List (String × String)
  | .exited code => [("exit", toString code.toNat)]
  | .signaled signal =>
    [("exit", toString (Outcome.signaled signal).status.toNat), ("signal", toString signal.toNat)]
  | .unknown => [("exit", toString Outcome.unknown.status.toNat), ("outcome", "unknown")]

def endingFields : Ending → List (String × String)
  | .program outcome => outcomeFields outcome
  | .saved signal => [("saved", toString signal.toNat)]
  | .dismissed => []

def Ending.ofFields (fields : List (String × String)) : Option Ending :=
  let small (key : String) : Option UInt8 :=
    ((fields.lookup key).bind (·.toNat?)).bind fun n => if n < 256 then some n.toUInt8 else none
  (small "saved").map .saved <|>
    if fields.lookup "outcome" == some "unknown" then some (.program .unknown)
    else
      (small "signal").map (fun signal => .program (.signaled signal)) <|>
        (small "exit").map fun code => .program (.exited code)

namespace Record

def progressCode : Option Terminal.Mediation.Progress → UInt8
  | none => 0
  | some .normal => 1
  | some .error => 2
  | some .indeterminate => 3
  | some .paused => 4

def seenByte (seen : Seen) : UInt8 :=
  8 * progressCode seen.progress + (if seen.running then 1 else 0) +
    (if seen.unseen then 2 else 0) +
    (if seen.asks then 4 else 0)

def natBytes (n : Nat) : List UInt8 :=
  if n < 256 then [n.toUInt8] else natBytes (n / 256) ++ [(n % 256).toUInt8]
termination_by n
decreasing_by omega

def askStart (before : Option (Option Nat)) (asks : Bool) (now : Nat) : Option (Option Nat) :=
  if asks then some (before.getD (some now)) else none

def encode : Record → List UInt8
  | .running none => [0x4C, 0x4E, 0x47, 0x45, 1, 0]
  | .running (some seen) =>
    match seen.askedAt with
    | none => [0x4C, 0x4E, 0x47, 0x45, 3, 0, seenByte seen]
    | some start => [0x4C, 0x4E, 0x47, 0x45, 4, 0, seenByte seen] ++ natBytes start
  | .ended outcome => [0x4C, 0x4E, 0x47, 0x45, 1, 1] ++ Wire.outcomeBytes outcome
  | .saved signal => [0x4C, 0x4E, 0x47, 0x45, 1, 2, signal]
  | .dismissed => [0x4C, 0x4E, 0x47, 0x45, 1, 3]

def published (bytes : List UInt8) : Option Seen :=
  match decode bytes with
  | some (.running seen) => seen
  | _ => none

def told (fields : List (String × String)) : Option (Record × Bool) :=
  (Ending.ofFields fields).map fun ending => (ending.record, fields.lookup "kept" != some "false")

def settled : Option (List UInt8) → Option (Option Ending)
  | none => some none
  | some bytes =>
    match decode bytes with
    | some (.ended outcome) => some (some (.program outcome))
    | some (.saved signal) => some (some (.saved signal))
    | some .dismissed => some (some .dismissed)
    | _ => none

end Record

end Linger.Session
