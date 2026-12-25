module

public import Linger.Session.CoreCode

public section

namespace Linger.Session.Driver

open Linger.Session (State Event Effect step)
open Terminal.Replay (Plan)

theorem feedback_depth {P : Type} (eff : Effect P) (reply : Reply eff) :
    ∀ ev ∈ feedback eff reply, eventDepth ev < effectDepth eff := by
  cases eff <;> simp [feedback, eventDepth, effectDepth]

theorem step_depth (s : State) (ev : Event) :
    ∀ eff ∈ (step s ev).2, effectDepth eff ≤ eventDepth ev := by
  cases ev with
  | closed id =>
    intro eff h
    rcases Session.closed_effects s id eff h with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [effectDepth, eventDepth]
  | dropped id bytes => simp [Session.dropped_effects]
  | stopped outcome =>
    intro eff h
    have := Session.stopped_effects s outcome eff h
    cases eff <;> simp_all [effectDepth, eventDepth]
  | _ =>
    intro eff _
    cases eff <;> simp [effectDepth, eventDepth]

/-- The events a reply feeds back that are shallower than `depth`, the depth of the event that
asked for its effect, each with the proof that it is: every one, when the effect is no deeper than
its event, as each of the session's is (`step_depth`). -/
private def shallower {P : Type} (eff : Effect P) (reply : Reply eff) (depth : Nat) :
    List { ev : Event // eventDepth ev < depth } :=
  ((feedback eff reply).filter (eventDepth · < depth)).attach.map fun ev =>
    ⟨ev.val, by
      have kept := (List.mem_filter.mp ev.property).2
      exact of_decide_eq_true kept⟩

/-- Execute a finite effect list in order, keeping the events each reply feeds back that are
shallower than `depth`, with the proof that they are. -/
private def effects {S P : Type} {m : Type → Type} [Monad m] {World : Type}
    (execute : S → World → (eff : Effect P) → m (World × Reply eff)) (st : S) (world : World)
    (depth : Nat) (effs : List (Effect P)) :
    m (World × List { ev : Event // eventDepth ev < depth }) := do
  let (world, reversed) ←
    effs.foldlM
        (fun (acc : World × List { ev : Event // eventDepth ev < depth }) eff => do
          let (world, reply) ← execute st acc.1 eff
          return (world, (shallower eff reply depth).reverse ++ acc.2))
        (world, [])
  return (world, reversed.reverse)

/-- Settle one event and its feedback before consuming another external event.
Recursion is justified by feedback depth, never by a retry count or fuel. -/
private def handle {S P : Type} (step : S → Event → S × List (Effect P)) {m : Type → Type} [Monad m]
    {World : Type} (execute : S → World → (eff : Effect P) → m (World × Reply eff))
    (r : Result S World) (ev : Event) : m (Result S World) := do
  if r.exiting then
    return r
  let stepped := step r.st ev
  let (world, more) ← effects execute stepped.1 r.world (eventDepth ev) stepped.2
  let next : Result S World := { st := stepped.1, world, exiting := stepped.2.any Effect.exits }
  if next.exiting then
    return next
  more.foldlM (fun r follow => handle step execute r follow.val) next
termination_by eventDepth ev
decreasing_by exact follow.property

/-- Whether `eff` sends a message to a connection (`Effect.send`). -/
def isSend {P : Type} : Effect P → Bool
  | .send .. => true
  | _ => false

/-- The messages the effects `effs` send, each with the connection it is to, every other effect
left out: the program runs it only through `toldWithin`, which takes the proof that `effs` holds no
other, so that none is lost (`Theorems.Coverage.gated`). -/
def toldOf {P : Type} (effs : List (Effect P)) : List (Nat × Wire.Msg) :=
  effs.filterMap fun
    | .send id m => some (id, m)
    | _ => none

/-- The messages the effects `effs` send (`toldOf`), of effects each of which sends one (`isSend`),
so that none is left out: what an upgrade owes each connection of the landing it hands over, which
linger's landing gives (`impl_landing_sends`), and the gate `toldOf` runs through. -/
def toldWithin {P : Type} (effs : List (Effect P)) (_ : effs.all isSend = true) :
    List (Nat × Wire.Msg) := toldOf effs

/-- The daemon's finite-batch driver over the transition `step`, parameterized by its effect
interpreter. The interpreter owns world state; only `step` owns session state. -/
def runBatch {S P : Type} (step : S → Event → S × List (Effect P)) {m : Type → Type} [Monad m]
    {World : Type} (execute : S → World → (eff : Effect P) → m (World × Reply eff))
    (r : Result S World) : List Event → m (Result S World)
  | [] => pure r
  | ev :: rest => do
    if r.exiting then
      return r
    let next ← handle step execute r ev
    runBatch step execute next rest

end Linger.Session.Driver

namespace Linger.Session

/-- The daemon's driver, `Driver.runBatch`, which the daemon runs every batch of events through. -/
def drive : Driver where
  run := Driver.runBatch

end Linger.Session
