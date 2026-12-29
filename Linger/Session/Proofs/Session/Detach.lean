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
import all Linger.Session.Proofs.Frames
import all Linger.Session.Proofs.Outside
public import Linger.Session.CoreSpec.Events

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

theorem inherit_eq (s t : State) (id : Nat) :
    inherit s t id = (t, []) ∨
      s.ended = none ∧
        (sizeOwner s).any (·.id == id) = true ∧
        ∃ o, sizeOwner t = some o ∧ inherit s t id = resize t o.cols o.rows := by
  unfold inherit
  split
  · rename_i cond
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at cond
    cases owner : sizeOwner t with
    | none => exact .inl rfl
    | some o => exact .inr ⟨cond.1, cond.2, o, rfl, rfl⟩
  · exact .inl rfl

theorem inherit_none (s t : State) (id : Nat)
    (h : (sizeOwner s).any (·.id == id) = false ∨ s.ended.isSome = true ∨ sizeOwner t = none) :
    inherit s t id = (t, []) := by
  rcases inherit_eq s t id with e | ⟨ended, owned, o, owner, -⟩
  · exact e
  · rcases h with h | h | h
    · rw [owned] at h
      cases h
    · rw [ended] at h
      simp at h
    · rw [owner] at h
      cases h

theorem inherit_frame (s t : State) (id : Nat) :
    (∃ vt dirty,
        (inherit s t id).1 =
          { t with
            vt, dirty }) ∧
      ∀ e ∈ (inherit s t id).2,
        (∃ cols rows, e = .resizePty cols rows) ∨ ∃ to since, e = .restart to since := by
  rcases inherit_eq s t id with e | ⟨-, -, o, -, e⟩ <;> rw [e]
  · exact ⟨⟨t.vt, t.dirty, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
  · unfold resize
    split
    · exact ⟨⟨t.vt, t.dirty, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
    · refine ⟨⟨_, _, rfl⟩, fun _ h => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · exact .inl ⟨_, _, h⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact .inr ⟨_, _, rfl⟩

theorem inherit_vt (s t : State) (id : Nat) :
    inherit s t id = (t, []) ∨
      s.ended = none ∧
        ∃ cols rows,
          (inherit s t id).1.vt = t.vt.resize cols rows ∧
            (inherit s t id).1.dirty = true ∧ (inherit s t id).2.any (·.resizes) = true := by
  rcases inherit_eq s t id with e | ⟨ended, -, o, -, e⟩
  · exact .inl e
  · rw [e]
    unfold resize
    split
    · exact .inl rfl
    · exact .inr ⟨ended, _, _, rfl, rfl, rfl⟩

theorem sizeOwner_unattached {t : State} (h : t.clients.all (fun c => !c.attached) = true) :
    sizeOwner t = none := by
  have empty : t.clients.filter (·.sizes) = [] :=
    List.filter_eq_nil_iff.mpr fun c mem => by
      have hc := List.all_eq_true.mp h c mem
      cases ha : c.attached <;> simp_all [Peer.sizes]
  unfold sizeOwner
  simp only [empty, List.foldl_nil]

theorem sizeOwner_mem {t : State} {o : Peer} (h : sizeOwner t = some o) :
    o ∈ t.clients ∧ o.sizes = true := by
  unfold sizeOwner at h
  have key :
    ∀ (l : List Peer) (acc : Option Peer),
      (∀ b, acc = some b → b ∈ t.clients.filter (·.sizes)) →
        (∀ c ∈ l, c ∈ t.clients.filter (·.sizes)) →
        ∀ r,
          l.foldl
                (fun best c =>
                  match best with
                  | none => some c
                  | some b => if c.seq ≥ b.seq then some c else some b)
                acc =
              some r →
            r ∈ t.clients.filter (·.sizes) := by
    intro l
    induction l with
    | nil => exact fun acc hacc _ r hr => hacc r hr
    | cons x l ih =>
      intro acc hacc hl r hr
      rw [List.foldl_cons] at hr
      refine ih _ ?_ (fun c mem => hl c (List.mem_cons_of_mem _ mem)) r hr
      intro b hb
      cases acc with
      | none =>
        dsimp only at hb
        cases hb
        exact hl x List.mem_cons_self
      | some a =>
        dsimp only at hb
        split at hb
        · cases hb
          exact hl x List.mem_cons_self
        · cases hb
          exact hacc _ rfl
  exact List.mem_filter.mp (key _ none (fun _ e => nomatch e) (fun _ mem => mem) o h)

theorem closeClient_frame (s : State) (id : Nat) :
    (∃ vt dirty,
        (closeClient s id).1 =
          { (dropConnection s id).1 with
            vt, dirty }) ∧
      (closeClient s id).2 = (dropConnection s id).2 ++ (inherit s (dropConnection s id).1 id).2 ∧
      ∀ e ∈ (inherit s (dropConnection s id).1 id).2,
        (∃ cols rows, e = .resizePty cols rows) ∨ ∃ to since, e = .restart to since :=
  ⟨(inherit_frame s (dropConnection s id).1 id).1, rfl, (inherit_frame s _ id).2⟩

theorem closeClient_fst (s : State) (id : Nat) :
    ∃ vt dirty,
      (closeClient s id).1 =
        { s.dropClient id with
          vt, dirty } := by
  obtain ⟨⟨vt, dirty, e⟩, -⟩ := closeClient_frame s id
  rw [e]
  unfold dropConnection
  dsimp only
  split
  · exact ⟨vt, dirty, rfl⟩
  · exact ⟨vt, dirty, rfl⟩

theorem closeClient_last_dirty (s : State) (id : Nat) (hd : s.dirty = true)
    (ha : s.clients.any (fun c => c.id == id && c.attached) = true)
    (hl : (s.dropClient id).clients.all (fun c => !c.attached) = true) :
    closeClient s id =
      ({ s.dropClient id with dirty := false },
        focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id) ++
          [.checkpoint]) := by
  have drop :
    dropConnection s id =
      ({ s.dropClient id with dirty := false },
        focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id) ++
          [.checkpoint]) := by
    simp [dropConnection, hd, ha, hl]
  have unowned : sizeOwner (dropConnection s id).1 = none := by
    rw [drop]
    exact sizeOwner_unattached hl
  unfold closeClient
  dsimp only
  rw [inherit_none s _ id (.inr (.inr unowned)), drop]
  simp only [List.append_nil]

theorem dropConnection_effects (s : State) (id : Nat) :
    ∀ e ∈ (dropConnection s id).2, e = .checkpoint ∨ e = .writePty (focusReport false) := by
  have hfocus :
    ∀ eff ∈ focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id),
      eff = .writePty (focusReport false) := by
    intro eff h
    unfold focusEffects at h
    split at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      subst h
      cases hd : (s.dropClient id).focused
      · rfl
      · simp [focused_dropClient s id hd, hd] at hc
    · simp at h
  intro eff h
  unfold dropConnection at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact .inr (hfocus eff h)
    · simp only [List.mem_singleton] at h
      exact .inl h
  · exact .inr (hfocus eff h)

theorem closeClient_effects (s : State) (id : Nat) :
    ∀ e ∈ (closeClient s id).2,
      e = .checkpoint ∨
        e = .writePty (focusReport false) ∨
        (∃ cols rows, e = .resizePty cols rows) ∨ ∃ to since, e = .restart to since := by
  obtain ⟨-, effects, resizes⟩ := closeClient_frame s id
  intro eff h
  rw [effects] at h
  rcases List.mem_append.mp h with h | h
  · rcases dropConnection_effects s id eff h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (resizes eff h))

theorem dropConnection_clients (s : State) (id : Nat) :
    (dropConnection s id).1.clients = s.clients.filter (·.id != id) := by
  unfold dropConnection
  dsimp only
  split <;> rfl

@[simp]
theorem mode_beq (a b : Mode) : (a == b) = decide (a = b) := rfl

theorem closeClient_vt (s : State) (id : Nat) :
    (closeClient s id).1.vt = s.vt ∨
      s.ended = none ∧
        ∃ cols rows,
          (closeClient s id).1.vt = s.vt.resize cols rows ∧
            (closeClient s id).1.dirty = true ∧ (closeClient s id).2.any (·.resizes) = true := by
  have drop : (dropConnection s id).1.vt = s.vt := by
    unfold dropConnection
    dsimp only
    split <;> rfl
  rcases inherit_vt s (dropConnection s id).1 id with e | ⟨ended, cols, rows, vt, dirty, resizes⟩
  · left
    show (inherit s (dropConnection s id).1 id).1.vt = s.vt
    rw [e]
    exact drop
  · refine .inr ⟨ended, cols, rows, vt.trans (by rw [drop]), dirty, ?_⟩
    rw [(closeClient_frame s id).2.1, List.any_append, resizes, Bool.or_true]

theorem closeClient_vt_preserves {P : Vt.Vt → Prop}
    (hresize : ∀ vt cols rows, P vt → P (vt.resize cols rows)) (s : State) (id : Nat) (h : P s.vt) :
    P (closeClient s id).1.vt := by
  rcases closeClient_vt s id with e | ⟨-, cols, rows, e, -⟩
  · rw [e]
    exact h
  · rw [e]
    exact hresize _ _ _ h

theorem closeClient_vt_changed_dirty (s : State) (id : Nat) (h : (closeClient s id).1.vt ≠ s.vt) :
    (closeClient s id).1.dirty = true := by
  rcases closeClient_vt s id with e | ⟨-, -, -, -, dirty, -⟩
  · exact absurd e h
  · exact dirty

@[simp]
theorem closeClient_labels (s : State) (id : Nat) : (closeClient s id).1.fields = s.fields := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

theorem closeClient_seqs (s : State) (id : Nat) :
    (closeClient s id).1.lookSeq = s.lookSeq ∧ (closeClient s id).1.outSeq = s.outSeq := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨rfl, rfl⟩

theorem closeClient_lastCkptMs (s : State) (id : Nat) :
    (closeClient s id).1.lastCkptMs = s.lastCkptMs := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

theorem closeClient_unsaved_kept (s : State) (id : Nat)
    (h : Effect.checkpoint ∉ (closeClient s id).2) :
    (closeClient s id).1.lastCkptMs = s.lastCkptMs ∧
      (s.dirty = true → (closeClient s id).1.dirty = true) := by
  refine ⟨closeClient_lastCkptMs s id, fun d => ?_⟩
  have kept : (dropConnection s id).1.dirty = true := by
    rw [(closeClient_frame s id).2.1, List.mem_append, not_or] at h
    have h := h.1
    unfold dropConnection at h ⊢
    dsimp only at h ⊢
    split at h
    · simp at h
    · rename_i cond
      rw [ite_eq_right cond]
      exact d
  rcases inherit_vt s (dropConnection s id).1 id with i | ⟨-, -, -, -, marked, -⟩
  · show (inherit s (dropConnection s id).1 id).1.dirty = true
    rw [i]
    exact kept
  · exact marked

theorem closeClient_heard (s : State) (id : Nat) :
    (closeClient s id).1.asking = s.asking ∧
      (closeClient s id).1.notice = s.notice ∧
      (closeClient s id).1.running = s.running ∧ (closeClient s id).1.finished = s.finished := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem closeClient_unseen (s : State) (id : Nat) :
    (closeClient s id).1.progress = s.progress ∧
      (closeClient s id).1.unseenLines = s.unseenLines := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨rfl, rfl⟩

theorem setClient_ended (s : State) (c : Peer) : (s.setClient c).ended = s.ended := rfl

theorem foldl_seq_ge (l : List Peer) (n : Nat) : n ≤ l.foldl (fun n c => max n (c.seq + 1)) n := by
  induction l generalizing n with
  | nil => exact Nat.le_refl n
  | cons c l ih => exact Nat.le_trans (Nat.le_max_left n (c.seq + 1)) (ih _)

theorem foldl_seq_lt {l : List Peer} {c : Peer} (hc : c ∈ l) (n : Nat) :
    c.seq < l.foldl (fun n c => max n (c.seq + 1)) n := by
  induction l generalizing n with
  | nil => cases hc
  | cons b l ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
          (foldl_seq_ge l _)
    · exact ih hc _

theorem nextSeq_ge (s : State) : s.attachSeq ≤ s.nextSeq := foldl_seq_ge _ _

theorem seq_lt_nextSeq {s : State} {c : Peer} (hc : c ∈ s.clients) : c.seq < s.nextSeq :=
  foldl_seq_lt hc _

theorem freshen_clients (s : State) (c : Peer) :
    (freshen s c).1.clients = (s.setClient { c with seq := s.nextSeq }).clients := by
  unfold freshen resize
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem freshen_attachSeq (s : State) (c : Peer) : (freshen s c).1.attachSeq = s.nextSeq + 1 := by
  unfold freshen resize
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem freshen_client? (s : State) (c : Peer) (id : Nat) :
    (freshen s c).1.client? id = (s.setClient { c with seq := s.nextSeq }).client? id := by
  simp only [State.client?, freshen_clients]

theorem freshen_ended (s : State) (c : Peer) : (freshen s c).1.ended = s.ended := by
  unfold freshen resize
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem freshen_unsized (s : State) (c : Peer)
    (h : Peer.sizes { c with seq := s.nextSeq } = false) :
    (freshen s c).1.vt = s.vt ∧ (freshen s c).2.2 = [] := by
  unfold freshen
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

theorem any_never {α : Type} (l : List α) : (l.any fun _ => false) = false :=
  List.any_eq_false.mpr fun _ _ => Bool.false_ne_true

theorem onMsg_ended (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.ended =
      s.ended.map fun e => (e.1, e.2 && !(onMsg s c m).2.any Effect.drops) := by
  cases he : s.ended with
  | none =>
    cases m
    all_goals
      unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
      dsimp only
      repeat' split
    all_goals
      first
      | exact he
      | simp_all
  | some e =>
    cases m
    case detachAll =>
      unfold onMsg State.detachSaves
      dsimp only
      split <;> simp [he, any_never, Effect.drops, show (detachEvery s).ended = s.ended from rfl]
    all_goals
      unfold onMsg infoMsgs outputMsgs
      dsimp only
      try simp only [setClient_ended, he]
      repeat' split
    all_goals simp_all [any_never, Effect.drops, setClient_ended, Function.comp_def]

theorem onMsg_unended {s : State} (unended : s.ended = none) (c : Peer) (m : Msg) :
    (onMsg s c m).1.ended = none := by
  rw [onMsg_ended, unended]
  rfl

theorem closeClient_ended (s : State) (id : Nat) : (closeClient s id).1.ended = s.ended := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

def feedMsgs (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)) :
    State × List (Effect Plan) :=
  msgs.foldl
    (fun (acc : State × List (Effect Plan)) m =>
      if acc.2.contains (.close id) || acc.2.contains .exit then acc
      else
        match acc.1.client? id with
        | none => acc
        | some c' =>
          let r := onMsg acc.1 c' m
          (r.1, acc.2 ++ r.2))
    acc

theorem step_msg (s : State) (id : Nat) (m : Msg) :
    step s (.msg id m) = feedMsgs id [m] (s, []) := by
  simp only [step, feedMsgs, List.foldl_cons, List.foldl_nil, List.contains_nil, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

theorem step_msg_some {s : State} {id : Nat} {c : Peer} (hc : s.client? id = some c) (m : Msg) :
    step s (.msg id m) = onMsg s c m := by simp [step, hc]

theorem step_malformed (s : State) (id : Nat) (c : Peer) (hc : s.client? id = some c) :
    step s (.malformed id) =
      ((closeClient s id).1, .close id :: if s.ended.isSome then [] else (closeClient s id).2) := by
  simp [step, hc]

theorem step_malformed_unended (s : State) (id : Nat) (c : Peer) (hc : s.client? id = some c)
    (unended : s.ended = none) :
    step s (.malformed id) = ((closeClient s id).1, .close id :: (closeClient s id).2) := by
  simp [step, hc, unended]

theorem step_malformed_none (s : State) (id : Nat) (hc : s.client? id = none) :
    step s (.malformed id) = (s, []) := by simp [step, hc]

theorem step_closed_frame (s : State) (id : Nat) (unended : s.ended = none) :
    (step s (.closed id)).1 =
        { s with
          clients := s.clients.filter (·.id != id), vt := (step s (.closed id)).1.vt,
          dirty := (step s (.closed id)).1.dirty } ∧
      ∃ heir : List (Effect Plan),
        (∀ e ∈ heir, (∃ cols rows, e = .resizePty cols rows) ∨ ∃ to since, e = .restart to since) ∧
          ((step s (.closed id)).2 =
              focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id) ++
                heir ∨
            (step s (.closed id)).2 =
              focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id) ++
                [.checkpoint] ++
                heir) := by
  have closes : step s (.closed id) = closeClient s id := by
    simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prod.eta]
  rw [closes]
  obtain ⟨-, effects, resizes⟩ := closeClient_frame s id
  obtain ⟨vt, dirty, e⟩ := closeClient_fst s id
  refine
    ⟨by
      rw [e]; rfl, _, resizes, ?_⟩
  rw [effects]
  unfold dropConnection
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

theorem step_ptyOut_no_clients (s : State) (chunk : List UInt8) (h : s.clients = [])
    (unended : s.ended = none) :
    step s (.ptyOut chunk) =
      let r := Terminal.Mediation.feed s.vt s.scan chunk
      ({ s with
          vt := r.vt, scan := r.scan, dirty := true, outSeq := s.outSeq + 1,
          asking := s.asking || r.asks, notice := r.notice.or s.notice,
          running := (r.marks.foldl hearMark (s.running, s.finished)).1,
          finished := (r.marks.foldl hearMark (s.running, s.finished)).2,
          progress := r.progress.getD s.progress, unseenLines := s.unseenLines || r.lines },
        if r.replies.isEmpty then [] else [Effect.writePty r.replies]) := by
  simp [step, broadcast, h, unended]

theorem step_ptyOut_vt (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.vt = s.vt.feed chunk := by
  simpa [step] using Terminal.Mediation.feed_vt s.vt s.scan chunk

theorem step_ptyOut_scan (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.scan = (Terminal.Mediation.feed s.vt s.scan chunk).scan := rfl

theorem broadcast_empty (s : State) : broadcast s [] [] = [] := by simp [broadcast, outFrames]

theorem broadcast_mem (s : State) (bytes after : List UInt8) :
    ∀ eff ∈ broadcast s bytes after,
      ∃ c ∈ s.clients, c.attached = true ∧ ∃ frame, eff = .send c.id (.output frame) := by
  intro eff h
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  obtain ⟨frame, -, rfl⟩ := List.mem_map.mp h
  obtain ⟨hc, attached⟩ := List.mem_filter.mp hc
  exact ⟨c, hc, attached, frame, rfl⟩

theorem broadcast_no_writePty (s : State) (bytes after : List UInt8) :
    (broadcast s bytes after).filter
        (fun e =>
          match e with
          | .writePty _ => true
          | _ => false) =
      [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨_, -, -, _, rfl⟩ := broadcast_mem s bytes after e he
  simp

theorem step_ptyOut_effects (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).2 =
      let r := Terminal.Mediation.feed s.vt s.scan chunk
      let outside :=
        if s.clients.any (·.joined) then Terminal.Mediation.feed s.vt (Output.outside s.scan) chunk
        else r
      (if r.replies.isEmpty || s.ended.isSome then [] else [Effect.writePty r.replies]) ++
        broadcast s r.visible outside.visible := rfl

theorem ptyOut_reply_roster_independent (s t : State) (chunk : List UInt8) (hv : s.vt = t.vt)
    (hs : s.scan = t.scan) (he : s.ended = t.ended) :
    (step s (.ptyOut chunk)).2.filter
        (fun e =>
          match e with
          | .writePty _ => true
          | _ => false) =
      (step t (.ptyOut chunk)).2.filter
        (fun e =>
          match e with
          | .writePty _ => true
          | _ => false) := by
  rw [step_ptyOut_effects, step_ptyOut_effects]
  dsimp only
  rw [hv, hs, he]
  rw [List.filter_append, List.filter_append, broadcast_no_writePty, broadcast_no_writePty]

theorem step_childExited_scan (s : State) (outcome : Outcome) :
    (step s (.childExited outcome)).1.scan = .ground := by
  simp [step, conclude, Terminal.Mediation.finish]

theorem conclude_effects (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).2 =
      let flush :=
        broadcast s (Terminal.Mediation.finish s.scan).1
          (Terminal.Mediation.finish (Output.outside s.scan)).1
      let notify :=
        s.clients.filter (fun c => c.attached || c.waiting) |>.flatMap
          (fun c => ending.told.map (Effect.send c.id))
      let closes := s.clients.map (fun c => Effect.close c.id)
      flush ++ notify ++ closes ++
        [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit] := rfl

theorem step_childExited_effects (s : State) (outcome : Outcome) (unended : s.ended = none) :
    (step s (.childExited outcome)).2 =
      .finalScreen ::
        (conclude s (.program outcome) (!seenBy s.peers || outcome.interrupts)).2 := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    State.peers]

theorem step_childExited_state (s : State) (outcome : Outcome) :
    (step s (.childExited outcome)).1 =
      (conclude s (s.ended.getD (.program outcome, !seenBy s.peers || outcome.interrupts)).1
          (s.ended.getD (.program outcome, !seenBy s.peers || outcome.interrupts)).2).1 := rfl

theorem step_stopped_effects (s : State) (outcome : Outcome) (unended : s.ended = none) :
    (step s (.stopped outcome)).2 = (conclude s (.program outcome) false).2 := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]

theorem step_signal_effects (s : State) (signal : UInt8) (unended : s.ended = none) :
    (step s (.signal signal)).2 = .hangUp :: (conclude s (.saved signal) true).2 := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]

theorem step_signal_state (s : State) (signal : UInt8) :
    (step s (.signal signal)).1 =
      (conclude s (s.ended.getD (.saved signal, true)).1
          (s.ended.getD (.saved signal, true)).2).1 := rfl

theorem flushOnly_prefix (s : State) (ending : Ending) (keep : Bool) :
    flushOnly s <+: (conclude s ending keep).2 := by
  rw [conclude_effects]
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem step_childExited_sub (s : State) (o : Outcome) :
    (step s (.childExited o)).2 ⊆
      .finalScreen ::
        (conclude s (s.ended.getD (.program o, !seenBy s.peers || o.interrupts)).1
            (s.ended.getD (.program o, !seenBy s.peers || o.interrupts)).2).2 := by
  intro eff h
  simp only [step] at h
  split at h
  · exact List.mem_cons_of_mem _ ((flushOnly_prefix _ _ _).subset h)
  · exact h

theorem step_stopped_sub (s : State) (o : Outcome) :
    (step s (.stopped o)).2 ⊆
      (conclude s (s.ended.getD (.program o, false)).1 (s.ended.getD (.program o, false)).2).2 := by
  intro eff h
  simp only [step] at h
  split at h
  · exact (flushOnly_prefix _ _ _).subset h
  · exact h

theorem step_signal_sub (s : State) (n : UInt8) :
    (step s (.signal n)).2 ⊆
      .hangUp ::
        (conclude s (s.ended.getD (.saved n, true)).1 (s.ended.getD (.saved n, true)).2).2 := by
  intro eff h
  simp only [step] at h
  split at h
  · exact List.mem_cons_of_mem _ ((flushOnly_prefix _ _ _).subset h)
  · exact h

theorem conclude_terminal (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).1.terminal = s.terminal := rfl

theorem conclude_clients (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).1.clients = s.clients.map fun c => { c with joined := false } := rfl

theorem broadcast_sends (s : State) (bytes after : List UInt8) :
    ∀ eff ∈ broadcast s bytes after, ∃ id m, eff = .send id m := by
  intro eff h
  obtain ⟨_, -, -, _, rfl⟩ := broadcast_mem s bytes after eff h
  exact ⟨_, _, rfl⟩

theorem broadcast_no_dropCheckpoint (s : State) (bytes after : List UInt8) :
    Effect.dropCheckpoint ∉ broadcast s bytes after := by
  intro h
  obtain ⟨_, _, he⟩ := broadcast_sends s bytes after _ h
  cases he

theorem broadcast_no_checkpoint (s : State) (bytes after : List UInt8) :
    Effect.checkpoint ∉ broadcast s bytes after := by
  intro h
  obtain ⟨_, _, he⟩ := broadcast_sends s bytes after _ h
  cases he

theorem broadcast_no_exit (s : State) (bytes after : List UInt8) :
    Effect.exit ∉ broadcast s bytes after := by
  intro h
  obtain ⟨_, _, he⟩ := broadcast_sends s bytes after _ h
  cases he

theorem infix_flatMap_of_mem {α β : Type} {f : α → List β} {l : List α} {a : α} (h : a ∈ l) :
    f a <:+: l.flatMap f := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem h
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  exact List.infix_append _ _ _

theorem conclude_shape (s : State) (ending : Ending) (keep : Bool) :
    ∃ front,
      (conclude s ending keep).2 =
          front ++ [.record ending.record, if keep then .checkpoint else .dropCheckpoint, .exit] ∧
        (∀ eff ∈ front, (∃ id m, eff = .send id m) ∨ ∃ id, eff = .close id) ∧
        ∀ c ∈ s.peers,
          c.attached = true ∨ c.waiting = true → ending.told.map (Effect.send c.id) <:+: front := by
  refine ⟨_, conclude_effects s ending keep, ?_, ?_⟩
  · intro eff h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact .inl (broadcast_sends _ _ _ _ h)
    · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
      exact .inl ⟨_, _, rfl⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨_, rfl⟩
  · intro c hc listening
    have heard : c ∈ s.clients.filter (fun c => c.attached || c.waiting) :=
      List.mem_filter.mpr ⟨hc, by rcases listening with h | h <;> simp [h]⟩
    exact
      (infix_flatMap_of_mem (f := fun c => ending.told.map (Effect.send c.id)) heard).trans
        (List.infix_append _ _ _)

theorem front_quiet {front : List (Effect Plan)}
    (only : ∀ eff ∈ front, (∃ id m, eff = .send id m) ∨ ∃ id, eff = .close id) :
    Effect.checkpoint ∉ front ∧
      Effect.dropCheckpoint ∉ front ∧
      Effect.exit ∉ front ∧
      Effect.stopProgram ∉ front ∧
      Effect.hangUp ∉ front ∧ ∀ cols rows, Effect.resizePty cols rows ∉ front := by
  refine
      ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun cols rows h => ?_⟩ <;>
    rcases only _ h with ⟨_, _, he⟩ | ⟨_, he⟩ <;>
    cases he

theorem seenBy_false {roster : List Peer} (unseen : ∀ c ∈ roster, c.attached = false) :
    seenBy roster = false := by
  simp only [seenBy, List.any_eq_false]
  intro c hc
  simp [unseen c hc]

theorem seenBy_true {roster : List Peer} {c : Peer} (hc : c ∈ roster)
    (attached : c.attached = true) : seenBy roster = true := List.any_eq_true.mpr ⟨c, hc, attached⟩

theorem step_childExited_keeps (s : State) (o : Outcome) (unended : s.ended = none)
    (unseen : ∀ c ∈ s.peers, c.attached = false) :
    (∃ front,
        (step s (.childExited o)).2 = .finalScreen :: front ++ [.checkpoint, .exit] ∧
          Effect.dropCheckpoint ∉ front) ∧
      (step s (.childExited o)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s (.program o) true
  refine ⟨⟨front ++ [.record (.ended o)], ?_, ?_⟩, rfl⟩
  · rw [step_childExited_effects s o unended, seenBy_false unseen, Bool.not_false, Bool.true_or,
      effects]
    simp [Ending.record]
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (front_quiet only).2.1 h
    · simp at h

theorem step_childExited_seen (s : State) (o : Outcome) (unended : s.ended = none) {c : Peer}
    (hc : c ∈ s.peers) (attached : c.attached = true) (exits : o.interrupts = false) :
    (∃ front,
        (step s (.childExited o)).2 =
            .finalScreen :: front ++ [.record (.ended o), .dropCheckpoint, .exit] ∧
          Effect.checkpoint ∉ front ∧
          ∀ c ∈ s.peers,
            c.attached = true ∨ c.waiting = true →
              (Ending.program o).told.map (Effect.send c.id) <:+: front) ∧
      (step s (.childExited o)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.program o) false
  refine ⟨⟨front, ?_, ?_, heard⟩, rfl⟩
  · rw [step_childExited_effects s o unended, seenBy_true hc attached, Bool.not_true, exits,
      Bool.false_or, effects]
    rfl
  · exact (front_quiet only).1

theorem step_childExited_interrupted (s : State) (o : Outcome) (unended : s.ended = none)
    (interrupts : o.interrupts = true) :
    (∃ front,
        (step s (.childExited o)).2 = .finalScreen :: front ++ [.checkpoint, .exit] ∧
          Effect.dropCheckpoint ∉ front) ∧
      (step s (.childExited o)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s (.program o) true
  refine ⟨⟨front ++ [.record (.ended o)], ?_, ?_⟩, rfl⟩
  · rw [step_childExited_effects s o unended, interrupts, Bool.or_true, effects]
    simp [Ending.record]
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (front_quiet only).2.1 h
    · simp at h

theorem step_stopped_discards (s : State) (o : Outcome) (unended : s.ended = none) :
    (∃ front,
        (step s (.stopped o)).2 = front ++ [.dropCheckpoint, .exit] ∧ Effect.checkpoint ∉ front) ∧
      (step s (.stopped o)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s (.program o) false
  refine ⟨⟨front ++ [.record (.ended o)], ?_, ?_⟩, rfl⟩
  · rw [step_stopped_effects s o unended, effects]
    simp [Ending.record]
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (front_quiet only).1 h
    · simp at h

theorem step_signal_saves (s : State) (signal : UInt8) (unended : s.ended = none) :
    ∃ front,
      (step s (.signal signal)).2 =
          .hangUp :: front ++ [.record (.saved signal), .checkpoint, .exit] ∧
        Effect.dropCheckpoint ∉ front ∧
        (∀ c ∈ s.peers,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved signal) ∈ front) ∧
        (step s (.signal signal)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.saved signal) true
  refine ⟨front, ?_, (front_quiet only).2.1, fun c hc listening => ?_, rfl⟩
  · rw [step_signal_effects s signal unended, effects]
    rfl
  · exact (heard c hc listening).subset (by simp [Ending.told])

theorem onMsg_kill (s : State) (c : Peer) (unended : s.ended = none) :
    onMsg s c .kill =
      if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
      else (s, [.stopProgram, .close c.id]) := by
  simp only [onMsg, unended]

theorem conclude_last (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).2.getLast? = some .exit := by
  rw [conclude_effects]
  simp

theorem onMsg_detachAll (s : State) (c : Peer) (control : c.mode = .writable) :
    onMsg s c .detachAll =
      ({ detachEvery s with dirty := s.dirty && !s.detachSaves },
        (if s.ended.isSome then [] else focusEffects true s.focused (detachEvery s)) ++
          (if s.detachSaves then [.checkpoint] else []) ++
          (s.clients.filter (·.attached) |>.flatMap
            (fun c' => [Effect.send c'.id .detached, .close c'.id])) ++
          [.send c.id .done]) := by
  simp only [onMsg, control]
  rfl

theorem detachAll_closes {l : List Peer} {c : Peer} (mem : c ∈ l) (attached : c.attached = true) :
    Effect.close c.id ∈
      (l.filter (·.attached)).flatMap fun c' =>
        [Effect.send (Plan := Plan) c'.id .detached, .close c'.id] :=
  List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨mem, attached⟩, by simp⟩

theorem detachEvery_client? (s : State) (id : Nat) :
    (detachEvery s).client? id = (s.client? id).map fun c => { c with attached := false } := by
  simp only [detachEvery, State.client?, List.find?_map]
  rfl

theorem Peer.detached_self (c : Peer) (h : c.attached = false) :
    { c with attached := false } = c := by
  cases c
  simp_all

theorem onMsg_attach_same_size_vt (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (hc : s.vt.cols = cols.toNat) (hr : s.vt.rows = rows.toNat) :
    (onMsg s c (.attach mode cols rows)).1.vt = s.vt := by
  unfold onMsg freshen resizeOwned resize
  dsimp only
  split
  · rfl
  · split
    · simp [State.setClient]
    · split
      · simp [State.setClient, hc, hr]
      · simp [State.setClient]

theorem onMsg_attach_already (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = true) :
    onMsg s c (.attach mode cols rows) =
      (s, [.send c.id (.err "already attached".toUTF8.toList)]) := by
  simp [onMsg, h]

theorem onMsg_attach_snapshot (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) :
    ((onMsg s c (.attach mode cols rows)).2.filterMap
        (fun e =>
          match e with
          | .replay id plan => some (id, plan)
          | _ => none)) =
      [(c.id, Replay.start (onMsg s c (.attach mode cols rows)).1.vt)] := by
  unfold onMsg freshen
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  unfold resizeOwned resize focusEffects
  dsimp only
  repeat' split
  all_goals simp

theorem onMsg_typed_writer (s : State) (c : Peer) (h : c.mode = .writable)
    (attached : c.attached = true) (unended : s.ended = none) :
    onMsg s c .typed = ((freshen s c).1, (freshen s c).2.2) := by simp [onMsg, h, attached, unended]

theorem onMsg_typed_idle (s : State) (c : Peer)
    (h : c.mode = .readOnly ∨ c.attached = false ∨ s.ended.isSome = true) :
    onMsg s c .typed = (s, []) := by
  unfold onMsg
  rcases h with h | h | h
  · simp [h]
  · simp [h]
  · simp [Option.isSome_iff_ne_none.mp h]

end Linger.Session
