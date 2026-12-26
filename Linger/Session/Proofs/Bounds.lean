module

import all Linger.Session.CoreCode
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Frames
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreSpec.Events
import Linger.Session.Proofs.Ending

/-! # The session's bounds

Every state a daemon runs, booted or loaded from a handoff whose states keep them, keeps the
session's bounds (`Bounded`): at most `maxClients` connections and `maxFields` fields, each
connection's decoder healthy and holding at most one frame, and the terminal's scanner within its
caps (`reach_bounded`). Every event, at any state, asks only effects a connection can read: each
message the session sends fits one frame (`step_fits`). With the proofs that a message answers its
connection once at most (`step_msg_one_reply`) and that ticks settle (`ticks_settle`), these give
the session's bounds as the headline states them (`bounds_holds`); and the daemon's poll waits what
poll's standard reads as the time to its earliest deadline (`pollTimeout_timeoutOf`).

**Friend module**, as `Linger.Session.Proofs.Session` is: these statements read the session's
private handlers and its records. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-! ## Every message the session sends fits one frame -/

/-- A refusal whose text fits one frame's payload fits. -/
theorem err_fits (id : Nat) (s : String) (h : s.utf8ByteSize ≤ Wire.maxPayload) :
    (Effect.send id (.err s.toUTF8.toList) : Effect Plan).Fits := by
  simp only [Effect.Fits, Msg.Fits, Wire.toUTF8_length]
  exact h

theorem fits_append {l l' : List (Effect Plan)} (h : ∀ e ∈ l, e.Fits) (h' : ∀ e ∈ l', e.Fits) :
    ∀ e ∈ l ++ l', e.Fits := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact h' e he

theorem fits_single {e : Effect Plan} (h : e.Fits) : ∀ x ∈ [e], x.Fits := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact h

theorem fits_nil : ∀ x ∈ ([] : List (Effect Plan)), x.Fits := by simp

/-- Output frames are at most `outputChunk` bytes, a quarter of a frame's payload. -/
theorem outputMsgs_fits (id : Nat) (bs : List UInt8) : ∀ e ∈ outputMsgs id bs, e.Fits := by
  intro e he
  unfold outputMsgs at he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  exact Nat.le_trans (Frames.frames_le bs c hc) (by decide)

/-- An `info` reply's frames and its refusal are at most `outputChunk` bytes. -/
theorem infoMsgs_fits (id : Nat) (bs : List UInt8) (dropped : Nat) :
    ∀ e ∈ infoMsgs id bs dropped, e.Fits := by
  intro e he
  unfold infoMsgs at he
  rcases List.mem_append.mp he with he | he
  · unfold Effect.dropsTold at he
    split at he
    · simp at he
    · simp only [List.mem_singleton] at he
      subst he
      trivial
  · split at he
    · simp only [List.mem_singleton] at he
      subst he
      exact Nat.le_trans infoRefusal_length (by decide)
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        exact Nat.le_trans (chunksOf_le outputChunk (by decide) bs c hc) (by decide)
      · simp only [List.mem_singleton] at he
        subst he
        trivial

/-- The frames presentation bytes are sent in are at most `outputChunk` bytes. -/
theorem outFrames_le (bs : List UInt8) : ∀ frame ∈ outFrames bs, frame.length ≤ outputChunk := by
  intro frame h
  unfold outFrames at h
  split at h
  · cases h
  · exact Frames.frames_le bs frame h

theorem broadcast_fits (s : State) (bs after : List UInt8) :
    ∀ e ∈ broadcast s bs after, e.Fits := by
  intro e he
  obtain ⟨c, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨frame, hf, rfl⟩ := List.mem_map.mp he
  split at hf <;> exact Nat.le_trans (outFrames_le _ frame hf) (by decide)

/-- How a session ended is told in messages that carry no bytes of their own. -/
theorem told_fits (id : Nat) (ending : Ending) :
    ∀ e ∈ ending.told.map (Effect.send id), (e : Effect Plan).Fits := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  cases ending <;> simp [Ending.told] at hm <;> rcases hm with rfl | rfl <;> trivial

theorem resize_fits (s : State) (cols rows : UInt32) : ∀ e ∈ (resize s cols rows).2, e.Fits := by
  intro e he
  unfold resize at he
  split at he
  · simp at he
  · rcases List.mem_cons.mp he with rfl | he
    · trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      trivial

theorem resizeOwned_fits (s : State) (c : Peer) : ∀ e ∈ (resizeOwned s c).2, e.Fits := by
  intro e he
  unfold resizeOwned at he
  split at he
  · exact resize_fits _ _ _ e he
  · simp at he

theorem focusEffects_fits (typist before : Bool) (s : State) :
    ∀ e ∈ focusEffects typist before s, (e : Effect Plan).Fits := by
  intro e he
  unfold focusEffects at he
  split at he
  · simp only [List.mem_singleton] at he
    subst he
    trivial
  · simp at he

theorem freshen_fits (s : State) (c : Peer) : ∀ e ∈ (freshen s c).2.2, e.Fits := by
  unfold freshen
  dsimp only
  split
  · exact resize_fits _ _ _
  · exact fits_nil

theorem controlResize_fits (s : State) (c : Peer) (cols rows : UInt32) :
    ∀ e ∈ (controlResize s c cols rows).2, e.Fits := by
  intro e he
  unfold controlResize at he
  split at he
  · simp only [List.mem_singleton] at he
    subst he
    exact err_fits _ _ (by decide)
  · split at he
    · simp only [List.mem_singleton] at he
      subst he
      exact err_fits _ _ (by decide)
    · rcases List.mem_append.mp he with he | he
      · exact resize_fits _ _ _ e he
      · simp only [List.mem_singleton] at he
        subst he
        trivial

theorem onMsg_fits (s : State) (c : Peer) (m : Msg) : ∀ e ∈ (onMsg s c m).2, e.Fits := by
  cases m with
  | attach mode cols rows =>
    simp only [onMsg]
    split
    · exact fits_single (err_fits _ _ (by decide))
    · split
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · trivial
        · rcases List.mem_cons.mp he with rfl | he
          · trivial
          · exact told_fits _ _ e he
      · refine fits_append (fits_append (resizeOwned_fits _ _) (focusEffects_fits _ _ _)) ?_
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · trivial
        · rcases List.mem_cons.mp he with rfl | he
          · trivial
          · rw [List.mem_singleton] at he
            subst he
            trivial
  | input bytes =>
    simp only [onMsg]
    split
    · split
      · exact fits_nil
      · exact told_fits _ _
    · split
      · exact fits_nil
      · refine fits_append ?_ (fits_single trivial)
        split
        · exact freshen_fits _ _
        · exact fits_nil
  | keys groups =>
    simp only [onMsg]
    split
    · split
      · exact fits_nil
      · exact told_fits _ _
    · split
      · exact fits_nil
      · refine fits_append ?_ ?_
        · split
          · exact freshen_fits _ _
          · exact fits_nil
        · split <;> split
          · exact fits_nil
          · exact fits_single trivial
          · exact fits_nil
          · exact fits_single trivial
  | resize cols rows =>
    simp only [onMsg]
    split
    · split
      · exact fits_nil
      · exact told_fits _ _
    · split
      · exact freshen_fits _ _
      · exact controlResize_fits _ _ _ _
  | detachAll =>
    simp only [onMsg]
    split
    · exact fits_single (err_fits _ _ (by decide))
    · refine fits_append (fits_append (fits_append ?_ ?_) ?_) (fits_single trivial)
      · split
        · exact fits_nil
        · exact focusEffects_fits _ _ _
      · split
        · exact fits_single trivial
        · exact fits_nil
      · intro e he
        obtain ⟨c', -, he⟩ := List.mem_flatMap.mp he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> trivial
  | kill =>
    simp only [onMsg]
    split
    · exact fits_single (err_fits _ _ (by decide))
    · split
      · intro e he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · rcases List.mem_append.mp he with he | he
            · split at he
              · rw [List.mem_singleton.mp he]
                trivial
              · cases he
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> trivial
          · exact told_fits _ _ e he
        · simp only [List.mem_singleton] at he
          subst he
          trivial
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> trivial
  | info =>
    simp only [onMsg]
    exact infoMsgs_fits _ _ _
  | history =>
    simp only [onMsg]
    split
    · exact fits_single (err_fits _ _ (by decide))
    · exact fits_append (outputMsgs_fits _ _) (fits_single trivial)
  | screen =>
    simp only [onMsg]
    split
    · exact fits_single (err_fits _ _ (by decide))
    · exact fits_append (outputMsgs_fits _ _) (fits_single trivial)
  | wait =>
    simp only [onMsg]
    split
    · exact told_fits _ _
    · exact fits_nil
  | upgrade exe =>
    simp only [onMsg]
    split
    · exact fits_single (err_fits _ _ (by decide))
    · split
      · exact fits_single (err_fits _ _ (by decide))
      · split
        · exact told_fits _ _
        · exact fits_single trivial
  | unknown tag payload =>
    simp only [onMsg]
    exact fits_single (err_fits _ _ (by decide))
  | output _
  | exited _
  | ended _
  | saved _
  | infoReply _
  | done
  | err _
  | dropped _
  | missed _ _
  | sized _ _
  | saving _ _
  | detached =>
    simp only [onMsg]
    exact fits_nil

theorem closeClient_fits (s : State) (id : Nat) : ∀ e ∈ (closeClient s id).2, e.Fits := by
  intro e he
  rcases closeClient_effects s id e he with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial

theorem conclude_fits (s : State) (ending : Ending) (keep : Bool) :
    ∀ e ∈ (conclude s ending keep).2, e.Fits := by
  simp only [conclude]
  refine fits_append (fits_append (fits_append (broadcast_fits _ _ _) ?_) ?_) ?_
  · intro e he
    obtain ⟨c, -, he⟩ := List.mem_flatMap.mp he
    exact told_fits c.id ending e he
  · intro e he
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp he
    trivial
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · split <;> trivial
    · trivial

theorem feedMsgs_fits (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : ∀ e ∈ acc.2, e.Fits) : ∀ e ∈ (feedMsgs id msgs acc).2, e.Fits :=
  feedMsgs_induct id msgs acc (P := fun acc => ∀ e ∈ acc.2, e.Fits)
    (fun acc c m _ _ _ _ prev => fits_append prev (onMsg_fits acc.1 c m)) h

/-- **Every message the session sends fits one frame**, at any state and event: refusals are
short texts, output and `info` replies go in frames of at most `outputChunk` bytes, and the
rest carry a few bytes or none. -/
theorem step_fits (s : State) (ev : Event) : ∀ e ∈ (step s ev).2, e.Fits := by
  cases ev with
  | connected id =>
    simp only [step]
    split
    · exact fits_nil
    · split
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact err_fits _ _ (by decide)
        · trivial
      · exact fits_nil
  | msg id m =>
    rw [step_msg]
    exact feedMsgs_fits _ _ _ fits_nil
  | malformed id =>
    simp only [step]
    split
    · exact fits_nil
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · trivial
      · split at he
        · simp at he
        · exact closeClient_fits _ _ e he
  | closed id =>
    simp only [step]
    split
    · exact fits_nil
    · exact closeClient_fits _ _
  | ptyOut chunk =>
    simp only [step]
    refine fits_append ?_ (broadcast_fits _ _ _)
    split
    · exact fits_nil
    · exact fits_single trivial
  | childExited outcome =>
    intro e he
    have he := step_childExited_sub s outcome he
    rcases List.mem_cons.mp he with rfl | he
    · trivial
    · exact conclude_fits _ _ _ e he
  | stopped outcome => exact fun e he => conclude_fits _ _ _ e (step_stopped_sub s outcome he)
  | signal signal =>
    intro e he
    rcases List.mem_cons.mp (step_signal_sub s signal he) with rfl | he
    · trivial
    · exact conclude_fits _ _ _ e he
  | tick now =>
    simp only [step]
    split
    · split
      · exact fits_nil
      · exact fits_single trivial
    · exact fits_nil
  | observed observation => exact fits_nil
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    intro e he
    obtain ⟨-, _, -, -, rfl⟩ := step_saves_sends s _ (by simp) e he
    trivial
  | notified datagram => exact fits_nil
  | dropped id bytes => exact fits_nil

/-! ## Every state a daemon runs keeps the bounds -/

/-- A boot holds no connection and at most `maxFields` fields. -/
theorem boot_bounded (vt : Vt.Vt) (fields metadata : List (String × String)) :
    Bounded (State.boot vt fields metadata) := ⟨Nat.zero_le _, List.length_take_le _ _, trivial⟩

/-- **Every state a daemon runs keeps the bounds**, booted or loaded from a handoff whose states
keep them (`Bounded`). -/
theorem reach_bounded {W : Type} {load : List UInt8 → Option (State × W)}
    (loaded : ∀ l s w, load l = some (s, w) → Bounded s) {o : Origin Vt.Vt} {pre : List Event}
    {s : State} (reached : reach State.boot load step o pre = some s) : Bounded s := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  rw [trace_step]
  refine run_preserves s0 pre (fun s ev _ h => step_bounded s ev h) ?_
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start] at started
    cases started
    exact boot_bounded vt fields metadata
  | handed bytes =>
    simp only [Origin.start] at started
    obtain ⟨⟨s', w⟩, l, rfl⟩ := Option.map_eq_some_iff.mp started
    exact loaded bytes s' w l

/-- **The session's bounds** (`Bounds`), at every state a daemon runs, booted or loaded from a
handoff whose states keep `Bounded`. -/
theorem bounds_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Bounded s) :
    Bounds State.boot load step State.peers State.fieldList State.nextTick := by
  intro o pre s reached
  have bounded := reach_bounded loaded reached
  exact
    ⟨bounded.clientsLe, bounded.fieldsLe, step_fits s, step_msg_one_reply s, fun now t₁ =>
      ticks_settle s now t₁⟩

/-- **The daemon's poll waits until its earliest deadline**, as poll's standard reads the timeout
(`Poll.timeoutOf`). -/
theorem pollTimeout_timeoutOf (now : Nat) (deadlines : List Nat) :
    pollTimeout now deadlines = Poll.timeoutOf now deadlines := rfl

end Linger.Session
