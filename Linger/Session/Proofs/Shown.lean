module

import all Linger.Session.CoreCode
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Ending
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Session.Detach
import Linger.Session.Proofs.Machine
import Linger.Session.CoreCode.Machine
import all Linger.Session.CoreCode.Driver
public import Linger.Session.CoreSpec

namespace Linger.Session

open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

theorem savesTo_quiet {effs : List (Effect Plan)}
    (quiet : ∀ to failed late, Effect.send to (.saving failed late) ∉ effs) (id : Nat) :
    effs.filterMap (Effect.savesTo id) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e mem => ?_
  cases e
  case send to m =>
    cases m
    case saving failed late => exact absurd mem (quiet to failed late)
    all_goals rfl
  all_goals rfl

theorem savesTo_saving (to id : Nat) (failed late : Bool) :
    Effect.savesTo (Plan := Plan) id (.send to (.saving failed late)) =
      if to = id then some (failed, late) else none := rfl

theorem savesTo_sized (to id : Nat) (w h : UInt32) :
    Effect.savesTo (Plan := Plan) id (.send to (.sized w h)) = none := rfl

theorem savesTo_replay (to id : Nat) (plan : Plan) : Effect.savesTo id (.replay to plan) = none :=
  rfl

theorem told_no_saving (ending : Ending) (failed late : Bool) :
    Msg.saving failed late ∉ ending.told := by cases ending <;> simp [Ending.told]

theorem onMsg_no_saving (s : State) (c : Peer) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows) (to : Nat) (failed late : Bool) :
    Effect.send to (.saving failed late) ∉ (onMsg s c m).2 := by
  cases m
  case attach mode cols rows => exact absurd rfl (attach mode cols rows)
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize infoMsgs outputMsgs focusEffects
    dsimp only
    repeat' split
  all_goals simp [told_no_saving]

theorem closeClient_no_saving (s : State) (id to : Nat) (failed late : Bool) :
    Effect.send to (.saving failed late) ∉ (closeClient s id).2 := fun mem => by
  rcases closeClient_effects s id _ mem with e | e | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e

theorem step_no_saving (s : State) (ev : Event) (message : ∀ id m, ev ≠ .msg id m)
    (failed : ev ≠ .checkpointFailed) (saved : ∀ wallS, ev ≠ .checkpointSaved wallS)
    (late : ev ≠ .checkpointLate) (to : Nat) (f l : Bool) :
    Effect.send to (.saving f l) ∉ (step s ev).2 := by
  cases ev
  case msg id m => exact absurd rfl (message id m)
  case checkpointFailed => exact absurd rfl failed
  case checkpointSaved wallS => exact absurd rfl (saved wallS)
  case checkpointLate => exact absurd rfl late
  case closed id =>
    simp only [step]
    split
    · simp
    · exact closeClient_no_saving s id to f l
  case malformed id =>
    simp only [step]
    split
    · simp
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · split at hm
        · cases hm
        · exact closeClient_no_saving s id to f l hm
  all_goals
    simp only [step, conclude, flushOnly, broadcast]
    repeat' split
  all_goals simp [told_no_saving]

theorem told_savesTo (ending : Ending) (to id : Nat) :
    (ending.told.map (Effect.send (Plan := Plan) to)).filterMap (Effect.savesTo id) = [] := by
  cases ending <;> rfl

theorem focus_savesTo (typist before : Bool) (t : State) (id : Nat) :
    (focusEffects typist before t).filterMap (Effect.savesTo (Plan := Plan) id) = [] := by
  unfold focusEffects
  split <;> rfl

theorem resizeOwned_told (t : State) (c : Peer) : (resizeOwned t c).1.told = t.told := by
  unfold resizeOwned resize
  split <;> (try split) <;> rfl

theorem resizeOwned_savesTo (t : State) (c : Peer) (id : Nat) :
    (resizeOwned t c).2.filterMap (Effect.savesTo id) = [] :=
  savesTo_quiet
    (fun _ _ _ mem => by
      rcases resizeOwned_effects t c _ mem with e | e <;>
        simp [Effect.resizes, Effect.restarts] at e)
    id

theorem onMsg_attach_saves (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (fresh : c.attached = false) (id : Nat) :
    (onMsg s c (.attach mode cols rows)).2.filterMap (Effect.savesTo id) =
      if s.ended = none ∧ c.id = id then [(onMsg s c (.attach mode cols rows)).1.saves.flags]
      else [] := by
  have kept : (onMsg s c (.attach mode cols rows)).1.saves = s.saves := onMsg_told s c _
  rw [kept]
  cases hend : s.ended with
  | some ending =>
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    unfold onMsg
    simp only [fresh, Bool.false_eq_true, ↓reduceIte, State.setClient, hend]
    rw [List.filterMap_cons, List.filterMap_cons, told_savesTo]
    rfl
  | none =>
    simp only [true_and]
    unfold onMsg
    simp only [fresh, Bool.false_eq_true, ↓reduceIte, State.setClient, hend]
    by_cases hi : c.id = id
    · simp [hi, List.filterMap_append, List.filterMap_cons, resizeOwned_savesTo, focus_savesTo,
        savesTo_saving, savesTo_sized, savesTo_replay, Outbox.sized, resizeOwned_told, State.saves,
        Saves.flags]
    · simp [hi, List.filterMap_append, List.filterMap_cons, resizeOwned_savesTo, focus_savesTo,
        savesTo_saving, savesTo_sized, savesTo_replay, Outbox.sized]

theorem sends_savesTo (clients : List Peer) (nodup : (clients.map (·.id)).Nodup) (f l : Bool)
    (id : Nat) :
    ((clients.filter (·.attached)).map fun c =>
            Effect.send (Plan := Plan) c.id (.saving f l)).filterMap
        (Effect.savesTo id) =
      if (clients.find? (·.id == id)).any (·.attached) = true then [(f, l)] else [] := by
  induction clients with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    have rest_eq := ih nodup.2
    by_cases hi : c.id = id
    · subst hi
      have absent : rest.find? (·.id == c.id) = none :=
        List.find?_eq_none.mpr fun x mem e => nodup.1 (List.mem_map.mpr ⟨x, mem, by simpa using e⟩)
      rw [absent] at rest_eq
      cases ha : c.attached <;> simp_all [Effect.savesTo]
    · cases ha : c.attached <;> simp_all [Effect.savesTo]

theorem showSaves_savesTo (s : State) (nodup : (s.clients.map (·.id)).Nodup) (told : Saves)
    (id : Nat) :
    (showSaves s told).filterMap (Effect.savesTo id) =
      if s.ended = none ∧ told.flags ≠ s.told.flags ∧ (s.client? id).any (·.attached) = true then
        [told.flags]
      else [] := by
  unfold showSaves
  by_cases hend : s.ended = none
  · by_cases hf : told.flags = s.told.flags
    · simp [hend, hf]
    · simp only [hend, hf, ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte]
      rw [sends_savesTo _ nodup]
      rfl
  · simp [hend]

theorem any_attached (o : Option Peer) :
    o.any (·.attached) = (o.map Rights.of).any (·.attached) := by cases o <;> rfl

theorem read_attaches (r : Rights) (m : Msg) (fresh : r.attached = false)
    (h : (Rights.read r [m]).attached = true) : ∃ mode cols rows, m = .attach mode cols rows := by
  cases m <;> simp_all [Rights.read]

theorem attaches_only (s : State) (ev : Event) (id : Nat)
    (after : ((step s ev).1.client? id).any (·.attached) = true)
    (before : (s.client? id).any (·.attached) = false) :
    ∃ c mode cols rows,
      s.client? id = some c ∧ c.attached = false ∧ ev = .msg id (.attach mode cols rows) := by
  rw [any_attached, step_rights] at after
  rw [any_attached] at before
  cases ev with
  | msg i m =>
    simp only [Rights.after] at after
    by_cases hi : i = id
    · subst hi
      cases hc : s.client? i with
      | none => simp [hc] at after
      | some c =>
        simp [hc] at after before
        obtain ⟨mode, cols, rows, rfl⟩ := read_attaches (Rights.of c) m before after
        exact ⟨c, mode, cols, rows, rfl, before, rfl⟩
    · have ne : (i == id) = false := by simpa using hi
      simp only [ne, Bool.false_eq_true, ↓reduceIte] at after
      exfalso
      cases m
      case detachAll =>
        simp only at after
        split at after
        · cases hc : s.client? id <;> simp [hc] at after
        · simp_all
      all_goals simp_all
  | connected i =>
    simp only [Rights.after] at after
    exfalso
    split at after
    · simp at after
    · simp_all
  | malformed i =>
    simp only [Rights.after] at after
    exfalso
    split at after
    · simp at after
    · simp_all
  | closed i =>
    simp only [Rights.after] at after
    exfalso
    split at after
    · simp at after
    · simp_all
  | _ =>
    simp only [Rights.after] at after
    simp_all

theorem step_saves_shown (s : State) (nodup : (s.clients.map (·.id)).Nodup) (ev : Event)
    (id : Nat) :
    (step s ev).2.filterMap (Effect.savesTo id) =
      if
          s.ended = none ∧
            ((step s ev).1.client? id).any (·.attached) = true ∧
            ((s.client? id).any (·.attached) = false ∨
              (step s ev).1.saves.flags ≠ s.saves.flags) then
        [(step s ev).1.saves.flags]
      else [] := by
  by_cases save :
    ev = .checkpointFailed ∨ (∃ wallS, ev = .checkpointSaved wallS) ∨ ev = .checkpointLate
  · have kept : (step s ev).1.clients = s.clients := by
      rcases save with rfl | ⟨_, rfl⟩ | rfl <;> rfl
    have same : (step s ev).1.client? id = s.client? id := by simp only [State.client?, kept]
    rw [step_saves_effects s ev save, showSaves_savesTo s nodup, same, step_saves s ev]
    refine ite_cond_congr (propext ?_)
    cases (s.client? id).any (·.attached) <;> simp [State.saves]
  · have hear : s.saves.hear ev = s.saves := by cases ev <;> simp_all [Saves.hear]
    have flags : (step s ev).1.saves = s.saves := (step_saves s ev).trans hear
    rw [flags]
    by_cases attaching :
      ∃ c mode cols rows,
        s.client? id = some c ∧ c.attached = false ∧ ev = .msg id (.attach mode cols rows)
    · obtain ⟨c, mode, cols, rows, hc, fresh, rfl⟩ := attaching
      have own : c.id = id := client?_id hc
      have kept : (onMsg s c (.attach mode cols rows)).1.saves = s.saves := onMsg_told s c _
      obtain ⟨c', found, attached, -⟩ := onMsg_attach_rights s c mode cols rows (own ▸ hc) fresh
      rw [own] at found
      rw [step_msg_some hc, onMsg_attach_saves s c mode cols rows fresh id, kept, found]
      simp [hc, fresh, own, attached]
    · have stays :
        ((step s ev).1.client? id).any (·.attached) = true →
          (s.client? id).any (·.attached) = true := by
        intro after
        cases before : (s.client? id).any (·.attached)
        · exact absurd (attaches_only s ev id after before) attaching
        · rfl
      have quiet : (step s ev).2.filterMap (Effect.savesTo id) = [] := by
        cases ev with
        | msg i m =>
          cases hc : s.client? i with
          | none => simp [step, hc]
          | some c =>
            rw [step_msg_some hc]
            by_cases isAttach : ∃ mode cols rows, m = .attach mode cols rows
            · obtain ⟨mode, cols, rows, rfl⟩ := isAttach
              cases fresh : c.attached
              · rw [onMsg_attach_saves s c mode cols rows fresh id]
                have other : c.id ≠ id := by
                  intro e
                  have hi : i = id := (client?_id hc).symm.trans e
                  subst hi
                  exact attaching ⟨c, mode, cols, rows, hc, fresh, rfl⟩
                simp [other]
              · rw [onMsg_attach_already s c mode cols rows fresh]
                rfl
            · exact
                savesTo_quiet
                  (onMsg_no_saving s c m fun mode cols rows e => isAttach ⟨mode, cols, rows, e⟩) id
        | checkpointFailed => exact absurd (.inl rfl) save
        | checkpointSaved wallS => exact absurd (.inr (.inl ⟨wallS, rfl⟩)) save
        | checkpointLate => exact absurd (.inr (.inr rfl)) save
        | _ => exact savesTo_quiet (step_no_saving s _ (by simp) (by simp) (by simp) (by simp)) id
      rw [quiet]
      split
      · rename_i h
        obtain ⟨-, after, before | changed⟩ := h
        · rw [stays after] at before
          cases before
        · exact absurd rfl changed
      · rfl

theorem saves_shown_holds : SavesShown.of impl := by
  intro o pre s reached ev id
  have held := reach_held (fun _ _ _ l => (Handoff.load_valid l).2.2.1) reached
  have shown := step_saves_shown s held.1 ev id
  show (step s ev).2.filterMap (Effect.savesTo id) = _
  rw [shown]
  cases fresh : Trace.unended pre
  · have ended := reach_ended fresh reached
    have hend : s.ended ≠ none := fun e => by simp [e] at ended
    simp [hend]
  · have hend := reach_unended (fun _ _ _ l => Handoff.load_unended l) fresh reached
    exact ite_cond_congr (propext ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨hend, h.2⟩⟩)

end Linger.Session
