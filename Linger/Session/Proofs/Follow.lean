module

import all Linger.Session.CoreCode
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Program
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Session.Detach
import Linger.Session.Proofs.Machine
import Linger.Session.CoreCode.Machine
import all Terminal.CoreCode.Mediation
import all Terminal.CoreCode.Vt
public import Linger.Session.CoreSpec

/-! # A client with no size of its own follows the session's terminal at its size

At every state a daemon runs, each event tells a connection the size of the screen it leaves right
before each repaint it asks, to that repaint's connection, and at no other place
(`step_tells_size`). An event that resizes the pty restarts each connection that follows the
session's terminal at its size, in roster order, from the counts of the screen before it, and any
other event restarts none (`step_restarted`). Together they are `clients_follow_size_holds`. One
trace, a watch, then a typist whose attach shrinks the terminal, rejects a machine that restarts
nobody, tells no size, restarts every attached connection or restarts from the counts the shrink
leaves.

**Friend module**, as `Linger.Session.Proofs.Session` is: these statements read the session's
private handlers and its records. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-! ## The size before each repaint -/

/-- An effect that neither tells a size nor repaints leaves `Repaint.sized` to the effects after
it. -/
theorem repaint_sized_cons {size : Nat × Nat} {e : Effect Plan} (hs : e.sizes = false)
    (hr : e.replays = false) (rest : List (Effect Plan)) :
    Repaint.sized size (e :: rest) = Repaint.sized size rest := by
  cases e
  case send id m =>
    cases m
    case sized => simp [Effect.sizes] at hs
    all_goals rfl
  case replay => simp [Effect.replays] at hr
  all_goals rfl

/-- Effects none of which tells a size or repaints tell every size they must. -/
theorem repaint_sized_quiet {size : Nat × Nat} {effs : List (Effect Plan)}
    (hq : ∀ e ∈ effs, e.sizes = false ∧ e.replays = false) : Repaint.sized size effs = true := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    have he := hq e List.mem_cons_self
    rw [repaint_sized_cons he.1 he.2]
    exact ih fun x mem => hq x (List.mem_cons_of_mem e mem)

/-- Effects none of which tells a size or repaints leave `Repaint.sized` to the effects after
them. -/
theorem repaint_sized_append {size : Nat × Nat} {front : List (Effect Plan)}
    (hq : ∀ e ∈ front, e.sizes = false ∧ e.replays = false) (rest : List (Effect Plan)) :
    Repaint.sized size (front ++ rest) = Repaint.sized size rest := by
  induction front with
  | nil => rfl
  | cons e front ih =>
    have he := hq e List.mem_cons_self
    rw [List.cons_append, repaint_sized_cons he.1 he.2]
    exact ih fun x mem => hq x (List.mem_cons_of_mem e mem)

/-- A connection told the size of the screen `v` right before its repaint leaves `Repaint.sized`
to the effects after the repaint. -/
theorem repaint_sized_pair (v : Vt.Vt) (id : Nat) (plan : Plan) (rest : List (Effect Plan)) :
    Repaint.sized (v.colCount, v.rowCount)
        (.send id (Outbox.sized Vt.Vt.colCount Vt.Vt.rowCount v) :: .replay id plan :: rest) =
      Repaint.sized (v.colCount, v.rowCount) rest := by
  simp [Repaint.sized, Outbox.sized]

/-- An ending's report tells no size. -/
theorem told_no_sized (ending : Ending) (w h : UInt32) : Msg.sized w h ∉ ending.told := by
  cases ending <;> simp [Ending.told]

/-- What an attach of an ended session is told after its repaint neither tells a size, repaints,
resizes the pty nor restarts a connection. -/
theorem told_unsized (ending : Ending) (id : Nat) :
    ∀ e ∈ ending.told.map (Effect.send (Plan := Plan) id),
      e.sizes = false ∧ e.replays = false ∧ e.resizes = false ∧ e.restarts = false := by
  cases ending <;> simp [Ending.told, Effect.sizes, Effect.replays, Effect.resizes, Effect.restarts]

/-- A focus report neither tells a size, repaints, resizes the pty nor restarts a connection. -/
theorem focusEffects_quiet (typist before : Bool) (s : State) :
    ∀ e ∈ focusEffects typist before s,
      e.sizes = false ∧ e.replays = false ∧ e.resizes = false ∧ e.restarts = false := by
  unfold focusEffects
  split <;> simp [Effect.sizes, Effect.replays, Effect.resizes, Effect.restarts]

/-- The pty's resize and a restart neither tell a size nor repaint. -/
theorem quiet_of_resized {e : Effect Plan} (h : (e.resizes || e.restarts) = true) :
    e.sizes = false ∧ e.replays = false := by
  cases e <;> simp_all [Effect.resizes, Effect.restarts, Effect.sizes, Effect.replays]

/-- Effects among which no size is told and nothing repaints neither tell a size nor repaint. -/
theorem unsized_of {effs : List (Effect Plan)}
    (sized : ∀ to w h, Effect.send to (.sized w h) ∉ effs)
    (replayed : ∀ to plan, Effect.replay to plan ∉ effs) :
    ∀ e ∈ effs, e.sizes = false ∧ e.replays = false := by
  intro e mem
  cases e
  case send to m =>
    cases m
    case sized w h => exact absurd mem (sized to w h)
    all_goals exact ⟨rfl, rfl⟩
  case replay to plan => exact absurd mem (replayed to plan)
  all_goals exact ⟨rfl, rfl⟩

/-- A message other than an attach tells no size. -/
theorem onMsg_no_sized (s : State) (c : Peer) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows) (to : Nat) (w h : UInt32) :
    Effect.send to (.sized w h) ∉ (onMsg s c m).2 := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize infoMsgs Effect.dropsTold outputMsgs
      focusEffects
    dsimp only
    repeat' split
  all_goals simp [told_no_sized]

/-- A connection's close tells no size. -/
theorem closeClient_no_sized (s : State) (id to : Nat) (w h : UInt32) :
    Effect.send to (.sized w h) ∉ (closeClient s id).2 := fun mem => by
  rcases closeClient_effects s id _ mem with e | e | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e

/-- Only a message tells a size. -/
theorem step_no_sized (s : State) (ev : Event) (message : ∀ id m, ev ≠ .msg id m) (to : Nat)
    (w h : UInt32) : Effect.send to (.sized w h) ∉ (step s ev).2 := by
  cases ev
  case msg id m => exact absurd rfl (message id m)
  case closed id =>
    simp only [step]
    split
    · simp
    · exact closeClient_no_sized s id to w h
  case malformed id =>
    simp only [step]
    split
    · simp
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · split at hm
        · cases hm
        · exact closeClient_no_sized s id to w h hm
  all_goals
    simp only [step, conclude, flushOnly, broadcast, showSaves]
    repeat' split
  all_goals simp [told_no_sized]

/-- **A message tells a connection the size of the screen it leaves right before each repaint it
asks, to the repaint's connection, and at no other place**: only an attach of a connection not
yet attached repaints, right after the size of the screen its resize leaves. -/
theorem onMsg_tells_size (s : State) (c : Peer) (m : Msg) :
    Repaint.sized ((onMsg s c m).1.vt.colCount, (onMsg s c m).1.vt.rowCount) (onMsg s c m).2 =
      true := by
  cases m
  case attach mode cols rows =>
    cases ha : c.attached with
    | false =>
      unfold onMsg
      dsimp only
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [repaint_sized_pair]
        exact
          repaint_sized_quiet fun e mem =>
            ⟨(told_unsized _ _ e mem).1, (told_unsized _ _ e mem).2.1⟩
      · rw [repaint_sized_append, repaint_sized_pair]
        · rfl
        · intro e mem
          rcases List.mem_append.mp mem with mem | mem
          · exact quiet_of_resized ((resizeOwned_resized _ _).quiet e mem)
          · exact ⟨(focusEffects_quiet _ _ _ e mem).1, (focusEffects_quiet _ _ _ e mem).2.1⟩
    | true =>
      rw [onMsg_attach_already s c mode cols rows ha]
      rfl
  all_goals
    exact
      repaint_sized_quiet
        (unsized_of (onMsg_no_sized s c _ (by simp)) (onMsg_no_replay s c _ (by simp)))

/-- **Each event tells a connection the size of the screen it leaves right before each repaint it
asks, to the repaint's connection, and at no other place.** -/
theorem step_tells_size (s : State) (ev : Event) :
    Repaint.sized ((step s ev).1.vt.colCount, (step s ev).1.vt.rowCount) (step s ev).2 = true := by
  cases ev
  case msg id m =>
    cases hc : s.client? id with
    | none =>
      have quiet : step s (.msg id m) = (s, []) := by simp [step, hc]
      rw [quiet]
      rfl
    | some c =>
      rw [step_msg_some hc]
      exact onMsg_tells_size s c m
  all_goals
    exact
      repaint_sized_quiet (unsized_of (step_no_sized s _ (by simp)) (step_no_replay s _ (by simp)))

/-! ## The restarts a resize owes -/

/-- The restarts among `effs`, of a session whose connections are `clients` after them: one for
each connection that follows the session's terminal at its size, in order, from the counts
`counts`, when `effs` resize the pty, and none otherwise, as `ClientsFollowSize` states them. -/
def Restarted (clients : List Peer) (effs : List (Effect Plan)) (counts : Nat × Nat) : Prop :=
  effs.filter Effect.restarts =
    bif effs.any (·.resizes) then
      (clients.filter Peer.follows).map fun c => Effect.restart c.id counts
    else []

/-- Effects that neither resize the pty nor restart a connection restart as `Restarted` states. -/
theorem restarted_quiet {clients : List Peer} {effs : List (Effect Plan)} {counts : Nat × Nat}
    (hq : ∀ e ∈ effs, e.resizes = false ∧ e.restarts = false) : Restarted clients effs counts := by
  have hf : effs.filter Effect.restarts = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).2]
  have ha : effs.any (·.resizes) = false :=
    List.any_eq_false.mpr fun e mem => by simp [(hq e mem).1]
  simp only [Restarted, hf, ha, Bool.cond_false]

/-- Restarts as `Restarted` states them, then effects that neither resize the pty nor restart a
connection. -/
theorem Restarted.append_quiet_right {clients : List Peer} {effs quiet : List (Effect Plan)}
    {counts : Nat × Nat} (h : Restarted clients effs counts)
    (hq : ∀ e ∈ quiet, e.resizes = false ∧ e.restarts = false) :
    Restarted clients (effs ++ quiet) counts := by
  have hf : quiet.filter Effect.restarts = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).2]
  have ha : quiet.any (·.resizes) = false :=
    List.any_eq_false.mpr fun e mem => by simp [(hq e mem).1]
  unfold Restarted at h ⊢
  rw [List.filter_append, List.any_append, hf, ha, Bool.or_false, List.append_nil]
  exact h

/-- Effects that neither resize the pty nor restart a connection, then restarts as `Restarted`
states them. -/
theorem Restarted.append_quiet_left {clients : List Peer} {quiet effs : List (Effect Plan)}
    {counts : Nat × Nat} (hq : ∀ e ∈ quiet, e.resizes = false ∧ e.restarts = false)
    (h : Restarted clients effs counts) : Restarted clients (quiet ++ effs) counts := by
  have hf : quiet.filter Effect.restarts = [] :=
    List.filter_eq_nil_iff.mpr fun e mem => by simp [(hq e mem).2]
  have ha : quiet.any (·.resizes) = false :=
    List.any_eq_false.mpr fun e mem => by simp [(hq e mem).1]
  unfold Restarted at h ⊢
  rw [List.filter_append, List.any_append, hf, ha, Bool.false_or, List.nil_append]
  exact h

/-- An effect that neither resizes the pty nor restarts a connection, then restarts as
`Restarted` states them. -/
theorem Restarted.cons_quiet {clients : List Peer} {e : Effect Plan} {effs : List (Effect Plan)}
    {counts : Nat × Nat} (he : e.resizes = false ∧ e.restarts = false)
    (h : Restarted clients effs counts) : Restarted clients (e :: effs) counts :=
  Restarted.append_quiet_left (quiet := [e])
    (fun x mem => by
      rw [List.mem_singleton.mp mem]
      exact he)
    h

/-- `Restarted` reads of the connections only the identifiers of those that follow the session's
terminal at its size, in order. -/
theorem Restarted.clients_congr {clients clients' : List Peer} {effs : List (Effect Plan)}
    {counts : Nat × Nat} (h : Restarted clients effs counts)
    (hid : (clients'.filter Peer.follows).map (·.id) = (clients.filter Peer.follows).map (·.id)) :
    Restarted clients' effs counts := by
  have e :
    ∀ l : List Peer,
      (l.filter Peer.follows).map (fun c => Effect.restart (Plan := Plan) c.id counts) =
        ((l.filter Peer.follows).map (·.id)).map fun i => Effect.restart i counts := by
    intro l
    simp only [List.map_map, Function.comp_def]
  unfold Restarted at h ⊢
  rw [e, hid, ← e]
  exact h

/-- A rewrite of each connection's record that keeps its identifier and whether it follows the
session's terminal at its size keeps the identifiers of those that follow it. -/
theorem follows_map {f : Peer → Peer} {l : List Peer}
    (h : ∀ x ∈ l, (f x).id = x.id ∧ (f x).follows = x.follows) :
    ((l.map f).filter Peer.follows).map (·.id) = (l.filter Peer.follows).map (·.id) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have rest := ih fun y mem => h y (List.mem_cons_of_mem x mem)
    rw [List.map_cons]
    cases hf : x.follows with
    | false =>
      have n1 : ¬(f x).follows = true := by simp [hx.2, hf]
      have n2 : ¬x.follows = true := by simp [hf]
      rw [List.filter_cons_of_neg n1, List.filter_cons_of_neg n2]
      exact rest
    | true =>
      have p1 : (f x).follows = true := by rw [hx.2, hf]
      rw [List.filter_cons_of_pos p1, List.filter_cons_of_pos hf]
      simp only [List.map_cons, hx.1, rest]

/-- Rewriting a connection's record with one that follows the session's terminal at its size as
the record it replaces did keeps the identifiers of those that follow it. -/
theorem setClient_follows (s : State) (c : Peer)
    (h : ∀ x ∈ s.clients, x.id = c.id → x.follows = c.follows) :
    ((s.setClient c).clients.filter Peer.follows).map (·.id) =
      (s.clients.filter Peer.follows).map (·.id) := by
  unfold State.setClient
  apply follows_map
  intro x mem
  by_cases hx : x.id = c.id
  · simp [hx, h x mem hx]
  · simp [hx]

/-- The pty's resize, then a restart from the counts `counts` for each connection that follows the
session's terminal at its size, restart as `Restarted` states. -/
theorem restarted_resize {clients : List Peer} {cols rows : UInt32} {counts : Nat × Nat} :
    Restarted clients
      (.resizePty cols rows :: (clients.filter Peer.follows).map fun c => .restart c.id counts)
      counts := by
  have hall :
    ((clients.filter Peer.follows).map fun c => Effect.restart (Plan := Plan) c.id counts).filter
        Effect.restarts =
      (clients.filter Peer.follows).map fun c => Effect.restart c.id counts :=
    List.filter_eq_self.mpr fun e mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have hn : ¬(Effect.resizePty (Plan := Plan) cols rows).restarts = true := by
    simp [Effect.restarts]
  unfold Restarted
  rw [List.filter_cons_of_neg hn, hall]
  rfl

/-- A resize restarts as `Restarted` states, from the counts of the terminal before it. -/
theorem resize_restarted (t : State) (cols rows : UInt32) :
    Restarted (resize t cols rows).1.clients (resize t cols rows).2 (t.vt.pushes, t.vt.takes) := by
  rw [resize_clients]
  unfold resize
  split
  · exact restarted_quiet nofun
  · exact restarted_resize

/-- …and so does the size owner's. -/
theorem resizeOwned_restarted (s : State) (c : Peer) :
    Restarted (resizeOwned s c).1.clients (resizeOwned s c).2 (s.vt.pushes, s.vt.takes) := by
  unfold resizeOwned
  split
  · exact resize_restarted _ _ _
  · exact restarted_quiet nofun

/-- Making a connection the one active last restarts as `Restarted` states, from the counts of the
terminal before it. -/
theorem freshen_restarted (s : State) (c : Peer) :
    Restarted (freshen s c).1.clients (freshen s c).2.2 (s.vt.pushes, s.vt.takes) := by
  unfold freshen
  dsimp only
  split
  · exact resize_restarted _ _ _
  · exact restarted_quiet nofun

/-- The connection made the one active last has, among the connections, the record making it so
gives it. -/
theorem freshen_record (s : State) (c : Peer) :
    ∀ x ∈ (freshen s c).1.clients, x.id = c.id → x = (freshen s c).2.1 := by
  rw [freshen_clients, freshen_peer]
  intro x mem hx
  unfold State.setClient at mem
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp mem
  by_cases hy : y.id = c.id
  · simp [hy]
  · simp [hy] at hx

/-- A control connection's resize restarts as `Restarted` states, from the counts of the terminal
before it. -/
theorem controlResize_restarted (s : State) (c : Peer) (cols rows : UInt32) :
    Restarted (controlResize s c cols rows).1.clients (controlResize s c cols rows).2
      (s.vt.pushes, s.vt.takes) := by
  unfold controlResize
  split
  · exact restarted_quiet (by simp [Effect.resizes, Effect.restarts])
  · split
    · exact restarted_quiet (by simp [Effect.resizes, Effect.restarts])
    · exact
        (resize_restarted s cols rows).append_quiet_right
          (by simp [Effect.resizes, Effect.restarts])

/-- The size a connection's leaving owes restarts as `Restarted` states, from the counts of the
terminal its leaving left. -/
theorem inherit_restarted (s t : State) (id : Nat) :
    Restarted (inherit s t id).1.clients (inherit s t id).2 (t.vt.pushes, t.vt.takes) := by
  rcases inherit_eq s t id with h | ⟨_, _, o, _, h⟩
  · rw [h]
    exact restarted_quiet nofun
  · rw [h]
    exact resize_restarted t o.cols o.rows

/-- A connection's close restarts as `Restarted` states, from the counts of the terminal before
it. -/
theorem closeClient_restarted (s : State) (id : Nat) :
    Restarted (closeClient s id).1.clients (closeClient s id).2 (s.vt.pushes, s.vt.takes) := by
  have h := inherit_restarted s (dropConnection s id).1 id
  rw [dropConnection_vt] at h
  unfold closeClient
  dsimp only
  exact
    h.append_quiet_left fun e mem => by
      rcases dropConnection_effects s id e mem with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Effects among which the pty is not resized and no connection restarted neither resize the
pty nor restart a connection. -/
theorem unresized_of {effs : List (Effect Plan)}
    (resized : ∀ cols rows, Effect.resizePty cols rows ∉ effs)
    (restarted : ∀ to since, Effect.restart to since ∉ effs) :
    ∀ e ∈ effs, e.resizes = false ∧ e.restarts = false := by
  intro e mem
  cases e
  case resizePty cols rows => exact absurd mem (resized cols rows)
  case restart to since => exact absurd mem (restarted to since)
  all_goals exact ⟨rfl, rfl⟩

/-- A message other than an attach, keys, key events and a size neither resizes the pty nor
restarts a connection. -/
theorem onMsg_unresized (s : State) (c : Peer) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows) (input : ∀ bytes, m ≠ .input bytes)
    (keys : ∀ ks, m ≠ .keys ks) (sizing : ∀ cols rows, m ≠ .resize cols rows) :
    ∀ e ∈ (onMsg s c m).2, e.resizes = false ∧ e.restarts = false := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  case input bytes => exact absurd rfl (input bytes)
  case keys ks => exact absurd rfl (keys ks)
  case resize cols rows => exact absurd rfl (sizing cols rows)
  all_goals
    refine unresized_of (fun cols rows => ?_) (fun to since => ?_)
    all_goals
      unfold onMsg freshen controlResize resizeOwned resize infoMsgs Effect.dropsTold outputMsgs
        focusEffects
      dsimp only
      repeat' split
  all_goals simp

/-- An event other than a message, a close and bytes a framer cannot read neither resizes the pty
nor restarts a connection. -/
theorem step_unresized (s : State) (ev : Event) (message : ∀ id m, ev ≠ .msg id m)
    (closed : ∀ id, ev ≠ .closed id) (malformed : ∀ id, ev ≠ .malformed id) :
    ∀ e ∈ (step s ev).2, e.resizes = false ∧ e.restarts = false := by
  cases ev
  case msg id m => exact absurd rfl (message id m)
  case closed id => exact absurd rfl (closed id)
  case malformed id => exact absurd rfl (malformed id)
  all_goals
    refine unresized_of (fun cols rows => ?_) (fun to since => ?_)
    all_goals
      simp only [step, conclude, flushOnly, broadcast, showSaves]
      repeat' split
  all_goals simp

/-- A message restarts as `Restarted` states, from the counts of the terminal before it. -/
theorem onMsg_restarted (s : State) (c : Peer) (m : Msg) :
    Restarted (onMsg s c m).1.clients (onMsg s c m).2 (s.vt.pushes, s.vt.takes) := by
  cases m
  case attach mode cols rows =>
    cases ha : c.attached with
    | false =>
      unfold onMsg
      dsimp only
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split
      · refine restarted_quiet fun e mem => ?_
        simp only [List.mem_cons] at mem
        rcases mem with rfl | rfl | mem
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨(told_unsized _ _ e mem).2.2.1, (told_unsized _ _ e mem).2.2.2⟩
      · refine
          Restarted.append_quiet_right (Restarted.append_quiet_right (resizeOwned_restarted _ _) ?_)
            ?_
        · exact fun e mem =>
            ⟨(focusEffects_quiet _ _ _ e mem).2.2.1, (focusEffects_quiet _ _ _ e mem).2.2.2⟩
        · simp [Effect.resizes, Effect.restarts]
    | true =>
      rw [onMsg_attach_already s c mode cols rows ha]
      exact restarted_quiet (by simp [Effect.resizes, Effect.restarts])
  case input bytes =>
    cases hend : s.ended with
    | some ending =>
      unfold onMsg
      simp only [hend]
      refine restarted_quiet fun e mem => ?_
      split at mem
      · simp at mem
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact ⟨rfl, rfl⟩
    | none =>
      cases hm : c.mode with
      | writable =>
        cases ha : c.attached with
        | false =>
          rw [onMsg_input_of s c bytes hm hend (r := (s, c, []))
              (by
                rw [ha]; rfl)]
          exact restarted_quiet (by simp [Effect.resizes, Effect.restarts])
        | true =>
          rw [onMsg_input_of s c bytes hm hend (r := freshen s c)
              (by
                rw [ha]; rfl)]
          refine
            Restarted.clients_congr (Restarted.append_quiet_right (freshen_restarted s c) ?_)
              (setClient_follows _ _ fun x mem hx =>
                (congrArg Peer.follows (freshen_record s c x mem hx)).trans rfl)
          simp [Effect.resizes, Effect.restarts]
      | readOnly =>
        rw [onMsg_input_readonly s c bytes hm hend]
        exact restarted_quiet nofun
  case keys ks =>
    cases hend : s.ended with
    | some ending =>
      unfold onMsg
      simp only [hend]
      refine restarted_quiet fun e mem => ?_
      split at mem
      · simp at mem
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact ⟨rfl, rfl⟩
    | none =>
      cases hm : c.mode with
      | writable =>
        cases ht : (c.attached && takesSize s c ks) with
        | false =>
          rw [onMsg_keys_of s c ks hm hend (r := (s, c, []))
              (by
                rw [ht]; rfl)]
          exact restarted_quiet (by simp [Effect.resizes, Effect.restarts])
        | true =>
          rw [onMsg_keys_of s c ks hm hend (r := freshen s c)
              (by
                rw [ht]; rfl)]
          refine
            Restarted.clients_congr (Restarted.append_quiet_right (freshen_restarted s c) ?_)
              (setClient_follows _ _ fun x mem hx =>
                (congrArg Peer.follows (freshen_record s c x mem hx)).trans rfl)
          simp [Effect.resizes, Effect.restarts]
      | readOnly =>
        rw [onMsg_keys_readonly s c ks hm hend]
        exact restarted_quiet nofun
  case resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · split
      · exact restarted_quiet nofun
      · refine restarted_quiet fun e mem => ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        exact ⟨rfl, rfl⟩
    · split
      · exact freshen_restarted s _
      · exact controlResize_restarted s c cols rows
  all_goals exact restarted_quiet (onMsg_unresized s c _ (by simp) (by simp) (by simp) (by simp))

/-- **An event that resizes the pty restarts each connection that follows the session's terminal
at its size, in roster order, from the counts of the terminal before it, and any other event
restarts none.** -/
theorem step_restarted (s : State) (ev : Event) :
    Restarted (step s ev).1.clients (step s ev).2 (s.vt.pushes, s.vt.takes) := by
  cases ev
  case msg id m =>
    cases hc : s.client? id with
    | none =>
      have quiet : step s (.msg id m) = (s, []) := by simp [step, hc]
      rw [quiet]
      exact restarted_quiet nofun
    | some c =>
      rw [step_msg_some hc]
      exact onMsg_restarted s c m
  case closed id =>
    simp only [step]
    split
    · exact restarted_quiet nofun
    · exact closeClient_restarted s id
  case malformed id =>
    cases hc : s.client? id with
    | none =>
      rw [step_malformed_none s id hc]
      exact restarted_quiet nofun
    | some c =>
      rw [step_malformed s id c hc]
      refine Restarted.cons_quiet (by exact ⟨rfl, rfl⟩) ?_
      split
      · exact restarted_quiet nofun
      · exact closeClient_restarted s id
  all_goals exact restarted_quiet (step_unresized s _ (by simp) (by simp) (by simp))

/-! ## The headline -/

/-- **A client with no size of its own follows the session's terminal at its size**: at every
state a daemon runs, each event tells a connection the size of the screen it leaves right before
each repaint it asks, to the repaint's connection, and at no other place; and an event that
resizes the pty restarts each connection that follows the session's terminal at its size, in
roster order, from the counts of the screen before it, while any other event restarts none. -/
theorem clients_follow_size_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    ClientsFollowSize State.boot load step State.peers State.terminal Vt.Vt.colCount
      Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes :=
  fun _ _ s _ ev => ⟨step_tells_size s ev, step_restarted s ev⟩

/-! ## The kills -/

/-- The counts a restart starts from, and nothing for any other effect. -/
def restartCounts : Effect Plan → Option (Nat × Nat)
  | .restart _ since => some since
  | _ => none

/-! The kills' trace

Each kill runs one trace: a terminal of one column and two rows, its cursor on the second row, a
watch that attaches with no size of its own, then a typist whose attach at one column and one row
shrinks the terminal, which pushes the screen's first row into the history. -/

/-- A machine that restarts nobody leaves the watch at the size it no longer has. -/
theorem clients_follow_size_rejects_unrestarted_holds :
    ¬ClientsFollowSize.of (Machine.without Effect.restarts impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.pushes Vt.Vt.takes := by
  intro h
  have k :=
    (h _ _ _
        (reach_boot _ _ _ ((Vt.Vt.init 1 2).feed [0x0A]) [] []
          [.connected 1, .msg 1 (.attach .readOnly 0 0), .connected 2])
        (.msg 2 (.attach .writable 1 1))).2
  exact absurd k (by decide +kernel)

/-- A machine that tells no size repaints the typist at a size it was not told. -/
theorem clients_follow_size_rejects_unsized_holds :
    ¬ClientsFollowSize.of (Machine.without Effect.sizes impl) Vt.Vt.colCount Vt.Vt.rowCount
        Vt.Vt.pushes Vt.Vt.takes := by
  intro h
  have k :=
    (h _ _ _
        (reach_boot _ _ _ ((Vt.Vt.init 1 2).feed [0x0A]) [] []
          [.connected 1, .msg 1 (.attach .readOnly 0 0), .connected 2])
        (.msg 2 (.attach .writable 1 1))).1
  exact absurd k (by decide +kernel)

/-- A machine that restarts every attached connection restarts the typist, whose terminal lays the
screen out itself. -/
theorem clients_follow_size_rejects_every_holds :
    ¬ClientsFollowSize.of (Machine.restartsAttached impl) Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.pushes
        Vt.Vt.takes := by
  intro h
  have k :=
    congrArg List.length
      (h _ _ _
          (reach_boot _ _ _ ((Vt.Vt.init 1 2).feed [0x0A]) [] []
            [.connected 1, .msg 1 (.attach .readOnly 0 0), .connected 2])
          (.msg 2 (.attach .writable 1 1))).2
  exact absurd k (by decide +kernel)

/-- A machine that restarts from the counts the shrink leaves tells the watch it missed none of
the row the shrink pushed into the history, which it was never shown. -/
theorem clients_follow_size_rejects_late_holds :
    ¬ClientsFollowSize.of (Machine.restartsLate Vt.Vt.pushes Vt.Vt.takes impl) Vt.Vt.colCount
        Vt.Vt.rowCount Vt.Vt.pushes Vt.Vt.takes := by
  intro h
  have k :=
    congrArg (List.map restartCounts)
      (h _ _ _
          (reach_boot _ _ _ ((Vt.Vt.init 1 2).feed [0x0A]) [] []
            [.connected 1, .msg 1 (.attach .readOnly 0 0), .connected 2])
          (.msg 2 (.attach .writable 1 1))).2
  exact absurd k (by decide +kernel)

end Linger.Session
