module

import all Linger.Session.CoreCode
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Linger.Session.CoreCode.Wire
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Render
import all Linger.Session.Proofs.Wire
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Session
import Std.Data.String.ToNat
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)
open Terminal.Vt (Live LiveReachableVt Renderable)

theorem seen_progress (s : State) : s.seen.progress = s.owned.commands.said.join := rfl

theorem seen_running (s : State) : s.seen.running = s.owned.commands.works := rfl

theorem step_tick_seen (s : State) (now : Nat) : (step s (.tick now)).1.seen = s.seen := by
  unfold step
  dsimp only
  split <;> rfl

theorem trace_ticks_seen (s : State) (times : List Nat) :
    (trace step s (times.map Event.tick)).1.seen = s.seen := by
  induction times generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, trace]
    rw [ih, step_tick_seen]

theorem onMsg_unseen (s : State) (c : Peer) (m : Msg) (h : (onMsg s c m).1.unseenLines = true) :
    s.unseenLines = true := by
  revert h
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects
    unfold infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient, detachEvery]

theorem step_unseen_raised (s : State) (ev : Event) (out : ∀ chunk, ev ≠ .ptyOut chunk)
    (h : (step s ev).1.seen.unseen = true) : s.seen.unseen = true := by
  simp only [State.seen, unseen] at h ⊢
  cases ev with
  | msg id m =>
    rw [step_msg] at h
    exact
      feedMsgs_preserves id [m] _ (P := fun t => t.unseenLines = true → s.unseenLines = true)
        (fun t c' m _ ht hm => ht (onMsg_unseen t c' m hm)) (fun hx => hx) h
  | malformed id =>
    cases hc : s.client? id with
    | none => rwa [step_malformed_none s id hc] at h
    | some c =>
      rw [step_malformed s id c hc] at h
      exact (closeClient_unseen s id).symm.trans h
  | ptyOut chunk => exact absurd rfl (out chunk)
  | connected id =>
    revert h; unfold step; dsimp only; split <;> exact fun x => x
  | closed id => exact (closeClient_unseen s id).symm.trans h
  | childExited o =>
    revert h; simp only [step, conclude]; exact fun x => x
  | stopped o =>
    revert h; simp only [step, conclude]; exact fun x => x
  | signal n =>
    revert h; simp only [step, conclude]; exact fun x => x
  | tick now =>
    revert h; unfold step; dsimp only; split <;> exact fun x => x
  | observed o => exact h
  | checkpointFailed => exact h
  | notified d => exact h
  | checkpointSaved w => exact h

theorem step_ptyOut_unseen (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.seen.unseen =
      (!seenBy s.peers &&
        (s.seen.unseen || (Terminal.Mediation.feed s.terminal s.scanner chunk).lines)) :=
  unseen_ptyOut s chunk

theorem step_msg_look_unseen (s : State) (id : Nat) {m : Msg} {c : Peer}
    (hc : s.client? id = some c) (fresh : c.attached = false) (looks : m.Looks) :
    (step s (.msg id m)).1.seen.unseen = false := by
  simp only [step, hc]
  simp only [State.seen, unseen]
  cases m <;> simp only [Msg.Looks] at looks
  · unfold onMsg resizeOwned resize
    simp only [fresh, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl
  · rw [onMsg_screen s c fresh]

theorem seen_asks (s : State) : s.seen.asks = s.owned.asks := rfl

def atZero : Observation := { nowMs := 0, wallS := 0, login := false, foreground := none }

def wroteUnticked : State :=
  (trace step (State.boot (Vt.Vt.init 2 1) [] []) [.ptyOut [], .observed atZero]).1

theorem lookup_idle (s : State) (o : Observation) (hm : s.metaKv = []) (hfs : s.fields = [])
    (he : s.ended = none) (ho : s.observed = some o) (ht : s.vt.windowTitle = "")
    (hn : s.notice = none) (hf : s.commands.finished = none) :
    (infoFields s).lookup "idle" = s.lastOutMs.map fun t => toString ((o.nowMs - t) / 1000) := by
  cases hl : s.lastOutMs <;> cases hs : s.status <;> cases hfg : o.foreground <;>
    cases hec : o.echo <;>
    cases htl : s.told.landed <;>
    simp [infoFields, hm, hfs, he, ho, ht, hn, hf, hl, hs, hfg, hec, htl, Saves.fields, titleFields,
      noticeFields, finishedFields, presentFields, notifiedFields, State.owned, List.lookup] <;>
    grind

theorem lookup_behind (s : State) (hm : s.metaKv = []) :
    (infoFields s).lookup "behind" = some (toString (behind s)) := by
  simp [infoFields, hm, List.lookup]

theorem windowed_unticked :
    (Seen.windowed infoFields State.seen wroteUnticked).running = false := by decide +kernel

theorem windowed_ticked :
    (Seen.windowed infoFields State.seen (step wroteUnticked (.tick 0)).1).running = true := by
  simp only [Seen.windowed]
  rw [lookup_idle _ atZero rfl rfl rfl rfl rfl rfl rfl,
    show (step wroteUnticked (.tick 0)).1.lastOutMs = some 0 by decide +kernel]
  simp [atZero, Nat.toNat?_repr]

theorem ticked_declares_nothing :
    (step wroteUnticked (.tick 0)).1.owned.commands.works = false := by decide +kernel

theorem anyOutput_output :
    (Seen.anyOutput infoFields State.seen
          (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [])).1).unseen =
      true := by
  simp only [Seen.anyOutput]
  rw [lookup_behind _ rfl,
    show behind (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [])).1 = 1 from rfl]
  simp [Nat.toNat?_repr]

theorem anyOutput_boot :
    (Seen.anyOutput infoFields State.seen (State.boot (Vt.Vt.init 2 1) [] [])).unseen = false := by
  simp only [Seen.anyOutput]
  rw [lookup_behind _ rfl, show behind (State.boot (Vt.Vt.init 2 1) [] []) = 0 from rfl]
  simp [Nat.toNat?_repr]

def report (state : UInt8) : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B, 0x34, 0x3B, state, 0x07]

def declaredError : State := (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x32))).1

theorem errorWorks_declaredError :
    (Seen.errorWorks State.seen declaredError).progress ≠
      declaredError.owned.commands.said.join := by
  decide +kernel

def declaredPause : State := (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x34))).1

theorem pauseWorks_declaredPause :
    (Seen.pauseWorks State.seen declaredPause).progress ≠
      declaredPause.owned.commands.said.join := by
  decide +kernel

def forgotError : State :=
  (forgetsProgress step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x32))).1

theorem forgets_forgotError :
    (forgetsProgress step forgotError (.ptyOut [])).1.owned.commands.said ≠
      forgotError.owned.commands.said := by
  decide +kernel

def shellMark (mark : UInt8) : List UInt8 := [0x1B, 0x5D, 0x31, 0x33, 0x33, 0x3B, mark, 0x07]

def rests : State :=
  (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (shellMark 0x43 ++ report 0x30))).1

theorem restWorks_rests :
    (Seen.restWorks State.owned State.seen rests).running ≠ rests.owned.commands.works := by
  decide +kernel

def reported : State :=
  (outlivesCommand State.seen step (State.boot (Vt.Vt.init 2 1) [] [])
      (.ptyOut (shellMark 0x43 ++ report 0x33))).1

theorem outlivesCommand_reported :
    (outlivesCommand State.seen step reported (.ptyOut (shellMark 0x44))).1.owned.commands.said ≠
      ((Terminal.Mediation.feed reported.terminal reported.scanner (shellMark 0x44)).marks.foldl
          Commands.hear reported.owned.commands).said := by
  decide +kernel

theorem feed_nil_lines (v : Vt.Vt) (scan : Terminal.Mediation.Scan) :
    (Terminal.Mediation.feed v scan []).lines = false := rfl

theorem Notify.heard_cons (ev : Event) (evs : List Event) :
    Notify.heard (ev :: evs) = Notify.heard [ev] ++ Notify.heard evs := by cases ev <;> rfl

theorem Notify.ready_append (a b : List (List UInt8)) :
    Notify.ready (a ++ b) = (Notify.ready a || Notify.ready b) := by
  simp [Notify.ready, List.any_append]

theorem Notify.status_append (a b : List (List UInt8)) :
    Notify.status (a ++ b) = (Notify.status b).or (Notify.status a) := by
  simp only [Notify.status, List.flatMap_append, List.filterMap_append, List.getLast?_append]

theorem step_notified_fields (s : State) (ev : Event) :
    (step s ev).1.owned.ready = (s.owned.ready || Notify.ready (Notify.heard [ev])) ∧
      (step s ev).1.owned.status = (Notify.status (Notify.heard [ev])).or s.owned.status := by
  have none : Notify.ready [] = false ∧ Notify.status [] = none := ⟨rfl, rfl⟩
  cases ev with
  | notified d => exact ⟨rfl, rfl⟩
  | ptyOut chunk =>
    rw [step_ptyOut_owned]
    simp [Owned.hear, Notify.heard, none]
  | msg id m =>
    rcases step_msg_owned s id m with h | ⟨h, -⟩ <;> rw [h] <;>
      simp [Owned.look, Notify.heard, none]
  | observed o =>
    rw [step_observed_owned]
    simp [Owned.observe, Notify.heard, none]
  | _ =>
    rw [step_owned_kept s _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)]
    simp [Notify.heard, none]

theorem trace_notified (s : State) (evs : List Event) :
    (trace step s evs).1.owned.ready = (s.owned.ready || Notify.ready (Notify.heard evs)) ∧
      (trace step s evs).1.owned.status = (Notify.status (Notify.heard evs)).or s.owned.status := by
  induction evs generalizing s with
  | nil =>
    exact
      ⟨by simp [trace, Notify.heard, Notify.ready], by simp [trace, Notify.heard, Notify.status]⟩
  | cons ev evs ih =>
    obtain ⟨h1, h2⟩ := ih (step s ev).1
    obtain ⟨e1, e2⟩ := step_notified_fields s ev
    simp only [trace]
    rw [h1, h2, e1, e2, Notify.heard_cons ev evs, Notify.ready_append, Notify.status_append]
    exact ⟨Bool.or_assoc _ _ _, Option.or_assoc.symm⟩

theorem outputNotifies_ready :
    (trace (outputNotifies step) (State.boot (Vt.Vt.init 1 1) [] [])
          [.ptyOut [0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]]).1.owned.ready =
      true := by
  simp only [trace, outputNotifies, List.append_nil]
  rw [step_notified_owned]
  simp only [Owned.notify]
  have : Notify.ready [[0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]] = true := rfl
  rw [this, Bool.or_true]

theorem step_clearStatus (s : State) :
    (step s (.notified clearStatus)).1 = { s with status := some [] } := by
  have r : Notify.ready [clearStatus] = false := by decide
  have t : Notify.status [clearStatus] = some [] := by decide
  simp only [step, r, t, Bool.or_false, Option.some_or]

end Linger.Session
