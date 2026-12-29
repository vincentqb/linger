module

public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.Status

public section

namespace Linger.Display.View

open Linger.Display.Status (Status)

def placeState : Status.State → Status.State
  | .errored | .paused | .idle => .working
  | .exitedBad => .exitedOk
  | st => st

def place (st : Status) : Status := ⟨st.attention, placeState st.state⟩

def order : List Status :=
  [Status.Attention.asked, .unread, .none].flatMap fun a =>
    [Status.State.working, .resumable, .exitedOk, .unknown].map fun st => ⟨a, st⟩

def sort {α : Type} (status : α → Status) (rows : List α) : List α :=
  order.flatMap fun st => rows.filter fun x => place (status x) == st

def headerParts (labels : List String) (statuses : List Status) : List String :=
  "linger" :: labels ++
    toString statuses.length ::
      if (Status.summary (statuses.map (·.attention))).isEmpty then []
      else [Status.summary (statuses.map (·.attention))]

def separator (c : Char) : Bool := c == '-' || c == '_' || c == '.'

def stemChars : Nat → List Char → List Char
  | _, [] => []
  | depth, c :: cs =>
    if c == '@' then []
    else
      if separator c then if depth ≤ 1 then [] else c :: stemChars (depth - 1) cs
      else c :: stemChars depth cs

def stem (depth : Nat) (target : String) : String := String.ofList (stemChars depth target.toList)

def groups : List String → List (String × Nat)
  | [] => []
  | k :: ks => (k, ks.count k + 1) :: groups (ks.filter (· != k))
termination_by keys => keys.length
decreasing_by
  have hle := List.length_filter_le (· != k) ks
  simp only [List.length_cons, List.unattach_filter, List.unattach_attach] at hle ⊢
  omega

def maxGroups : Nat := 6

def depths : List Nat := [1, 2, 3]

def largest (depth : Nat) (targets : List String) : Nat :=
  ((groups (targets.map (stem depth))).map (·.2)).foldl max 0

def useful (depth : Nat) (targets : List String) : Bool :=
  let count := (groups (targets.map (stem depth))).length
  count ≤ maxGroups && count < targets.length

def better (targets : List String) (best : Option Nat) (depth : Nat) : Option Nat :=
  if useful depth targets then
    match best with
    | some b => if largest depth targets ≤ largest b targets then some depth else best
    | none => some depth
  else best

def chooseDepth (targets : List String) : Option Nat := depths.foldl (better targets) none

def hidden (targets : List String) : Nat × List (String × Nat) :=
  (targets.length,
    ((chooseDepth targets).map fun depth => groups (targets.map (stem depth))).getD [])

def byName {α : Type} (before : String → String → Bool) (name : α → String) (rows : List α) :
    List α := rows.mergeSort fun a b => !before (name b) (name a)

end Linger.Display.View
