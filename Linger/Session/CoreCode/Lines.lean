module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Loop

@[expose]
def note {L : Type} (n : Nat) : List (Entry L) := if n = 0 then [] else [.dropped n]

@[expose]
def offer {L : Type} (size : L → Nat) (q : Lines L) (l : L) : Lines L :=
  if q.bytes size + size l ≤ logCap then { queue := q.queue ++ [(q.dropped, l)], dropped := 0 }
  else { q with dropped := q.dropped + 1 }

@[expose]
def take {L : Type} (q : Lines L) : Option (List (Entry L) × Lines L) :=
  match q.queue with
  | (n, l) :: rest => some (note n ++ [.line l], { q with queue := rest })
  | [] => if q.dropped = 0 then none else some ([.dropped q.dropped], { q with dropped := 0 })

@[expose]
def waits : Call → Await
  | .write _ => .never
  | .refresh => .never
  | .name => .never
  | .look => .upTo lookMs
  | .probe => .never

@[expose]
def restartAfter : Option Nat → Nat
  | none => Failures.napMs
  | some before => min Failures.napCapMs (2 * before)

end Linger.Session.Loop
