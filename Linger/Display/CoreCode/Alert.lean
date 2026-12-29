module

public import Linger.Display.CoreSpec
import Terminal.CoreCode.Title

public section

namespace Linger.Display.Alert

open Linger.Display.Status (Attention)

def announce (since : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
    (own : String) : List String :=
  (current.filter fun row =>
        row.1 != own &&
          row.2.any fun start =>
            since < start && known.all fun k => k.1 != row.1 || k.2 < start).map
    (·.1)

def known (before : List (String × Nat)) (current : List (String × Option Nat)) :
    List (String × Nat) :=
  current.filterMap fun row => (((before.lookup row.1).toList ++ row.2.toList).max?).map (row.1, ·)

def startFields : Option Nat → List (String × String)
  | some start => [("askedAt", toString start)]
  | none => []

def starts (rows : List (List (String × String))) : List (String × Option Nat) :=
  rows.map fun row => ((row.lookup "name").getD "", (row.lookup "askedAt").bind String.toNat?)

@[expose]
def held (status : List (String × String) → Linger.Display.Status.Status)
    (previous : Option (List (String × Attention))) (rows : List (List (String × String))) :
    List (String × Attention) :=
  rows.map fun row =>
    ((row.lookup "name").getD "",
      if row.lookup "state" = some "live" ∧ (status row).state = .unknown then
        (previous.bind fun before => before.lookup ((row.lookup "name").getD "")).getD
          (status row).attention
      else (status row).attention)

def text (name notice : String) : List Char :=
  (Terminal.Title.payload s!"{name}: {if notice.isEmpty then "bell" else notice}").map drawnChar

def notification (name notice : String) : List UInt8 := (Piece.notify (text name notice)).bytes

end Linger.Display.Alert
