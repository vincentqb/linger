module

import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Record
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
import all Linger.Session.Proofs.Session.Detach
import Std.Data.String.ToNat
public import Linger.Session.CoreSpec

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

attribute [local grind] controlResize resizeOwned resize freshen State.setClient

theorem onMsg_unknown (s : State) (c : Peer) (t : UInt8) (p : List UInt8) :
    onMsg s c (.unknown t p) = (s, [.send c.id (.err "unknown message".toUTF8.toList)]) := rfl

theorem infoFields_wire (s : State) :
    ("wire", toString Wire.protocol) ∈ infoFields s ∧
      ("version", Terminal.Mediation.versionNumber) ∈ infoFields s := by
  simp [infoFields]

theorem infoFields_seen (s : State) :
    ("progress", progressText s.seen.progress) ∈ infoFields s ∧
      ("running", toString s.seen.running) ∈ infoFields s ∧
      ("unseen", toString s.seen.unseen) ∈ infoFields s ∧
      ("asks", toString s.seen.asks) ∈ infoFields s := by
  simp [infoFields, State.seen]

theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have digits : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    rw [← Nat.toList_repr, ← Nat.toList_repr, ← Nat.toString_eq_repr, ← Nat.toString_eq_repr, h]
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), digits]

theorem outcomeFields_injective {o₁ o₂ : Outcome} (h : outcomeFields o₁ = outcomeFields o₂) :
    o₁ = o₂ := by
  cases o₁ <;> cases o₂ <;> simp only [outcomeFields, List.cons.injEq, Prod.mk.injEq] at h
  all_goals
    first
    | rfl
    | exact congrArg _ (UInt8.toNat_inj.mp (toString_nat_inj h.1.2))
    | exact congrArg _ (UInt8.toNat_inj.mp (toString_nat_inj h.2.1.2))
    | exact absurd h (by simp)

theorem endingFields_injective {e₁ e₂ : Ending} (h : endingFields e₁ = endingFields e₂) :
    e₁ = e₂ := by
  cases e₁ with
  | program o₁ =>
    cases e₂ with
    | program o₂ => exact congrArg _ (outcomeFields_injective h)
    | saved n₂ => cases o₁ <;> simp [endingFields, outcomeFields] at h
    | dismissed => cases o₁ <;> simp [endingFields, outcomeFields] at h
  | saved n₁ =>
    cases e₂ with
    | program o₂ => cases o₂ <;> simp [endingFields, outcomeFields] at h
    | saved
      n₂ =>
      simp only [endingFields, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
      exact congrArg _ (UInt8.toNat_inj.mp (toString_nat_inj h))
    | dismissed => simp [endingFields] at h
  | dismissed =>
    cases e₂ with
    | program o₂ => cases o₂ <;> simp [endingFields, outcomeFields] at h
    | saved n₂ => simp [endingFields] at h
    | dismissed => rfl

theorem endingFields_program (o : Outcome) : endingFields (.program o) = outcomeFields o := rfl

theorem outcomeFields_ne_nil (o : Outcome) : outcomeFields o ≠ [] := by
  cases o <;> simp [outcomeFields]

theorem told_mem {e : Ending} {m : Msg} (h : m ∈ e.told) :
    (∃ o, m = .ended o) ∨ ∃ signal, m = .saved signal := by
  cases e with
  | program o => exact .inl ⟨o, List.mem_singleton.mp h⟩
  | saved n => exact .inr ⟨n, List.mem_singleton.mp h⟩
  | dismissed => simp [Ending.told] at h

theorem onMsg_wrong_direction (s : State) (c : Peer) (bs : List UInt8) :
    onMsg s c (.output bs) = (s, []) ∧
      onMsg s c (.infoReply bs) = (s, []) ∧
      onMsg s c (.err bs) = (s, []) ∧ onMsg s c .done = (s, []) := ⟨rfl, rfl, rfl, rfl⟩

theorem onMsg_info (s : State) (c : Peer) : onMsg s c .info = (s, infoMsgs c.id (infoText s)) := rfl

@[simp]
theorem infoMsgs_no_resize (id : Nat) (bs : List UInt8) (cols rows : UInt32) :
    Effect.resizePty cols rows ∉ infoMsgs id bs := by
  unfold infoMsgs
  split <;> simp

structure Bounded (s : State) : Prop where
  fieldsLe : s.fields.length ≤ maxFields
  scanOk : s.scan.Bounded

theorem client?_isSome (s : State) (id : Nat) :
    (s.client? id).isSome = s.clients.any (·.id == id) := List.isSome_find?

theorem step_connected_open (s : State) (id : Nat) (h : (s.client? id).isSome = true) :
    step s (.connected id) = (s, []) := by
  have h' : s.clients.any (·.id == id) = true := by
    rw [← client?_isSome]; exact h
  unfold step
  dsimp only
  rw [ite_eq_left h']

theorem step_connected_admitted (s : State) (id : Nat) (fresh : s.client? id = none) :
    step s (.connected id) = ({ s with clients := s.clients ++ [{ id }] }, []) := by
  have h' : s.clients.any (·.id == id) = false := by
    rw [← client?_isSome, fresh]; rfl
  unfold step
  dsimp only
  rw [ite_eq_right (show ¬s.clients.any (·.id == id) = true by simp [h'])]

theorem step_tick_quiet (s : State) (now : Nat)
    (h : (s.dirty && decide (now ≥ s.lastCkptMs + ckptIntervalMs)) = false) :
    (step s (.tick now)).2 = [] := by simp [step, h]

theorem step_tick_checkpoint (s : State) (now : Nat) (unended : s.ended = none)
    (h : (s.dirty && decide (now ≥ s.lastCkptMs + ckptIntervalMs)) = true) :
    (step s (.tick now)).2 = [Effect.checkpoint] ∧ (step s (.tick now)).1.lastCkptMs = now := by
  simp_all [step]

theorem step_tick_before_interval (s : State) (now : Nat)
    (h : now - s.lastCkptMs < ckptIntervalMs) :
    (step s (.tick now)).2 = [] ∧
      (step s (.tick now)).1.lastCkptMs = s.lastCkptMs ∧
      (step s (.tick now)).1.dirty = s.dirty := by
  have htime : ¬now ≥ s.lastCkptMs + ckptIntervalMs := by omega
  simp [step, htime, State.ticked]

theorem step_tick_checkpoint_elapsed (s : State) (now : Nat)
    (h : Effect.checkpoint ∈ (step s (.tick now)).2) : ckptIntervalMs ≤ now - s.lastCkptMs := by
  by_cases early : now - s.lastCkptMs < ckptIntervalMs
  · have quiet := (step_tick_before_interval s now early).1
    simp [quiet] at h
  · omega

theorem step_checkpointFailed (s : State) :
    step s .checkpointFailed =
      ({ s with
          dirty := true, told := s.told.hear .checkpointFailed },
        showSaves s (s.told.hear .checkpointFailed)) := rfl

theorem mem_showSaves {s : State} {told : Saves} {eff : Effect Plan} (h : eff ∈ showSaves s told) :
    s.ended = none ∧
      ∃ c ∈ s.clients, c.attached = true ∧ eff = .send c.id (.saving told.failed told.late) := by
  unfold showSaves at h
  split at h
  · rename_i hc
    simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨c, ⟨mem, att⟩, rfl⟩ := h
    exact ⟨hc.1, c, mem, att, rfl⟩
  · simp at h

theorem step_saves_effects (s : State) (ev : Event)
    (save :
      ev = .checkpointFailed ∨ (∃ wallS, ev = .checkpointSaved wallS) ∨ ev = .checkpointLate) :
    (step s ev).2 = showSaves s (s.saves.hear ev) := by
  rcases save with rfl | ⟨wallS, rfl⟩ | rfl <;> rfl

theorem step_saves_sends (s : State) (ev : Event)
    (save : ev = .checkpointFailed ∨ (∃ wallS, ev = .checkpointSaved wallS) ∨ ev = .checkpointLate)
    (eff : Effect Plan) (h : eff ∈ (step s ev).2) :
    s.ended = none ∧
      ∃ c ∈ s.clients,
        c.attached = true ∧
          eff = .send c.id (.saving (s.saves.hear ev).failed (s.saves.hear ev).late) := by
  rw [step_saves_effects s ev save] at h
  exact mem_showSaves h

theorem ticked_frame (s : State) (now : Nat) :
    (s.ticked now).vt = s.vt ∧
      (s.ticked now).clients = s.clients ∧
      (s.ticked now).fields = s.fields ∧
      (s.ticked now).dirty = s.dirty ∧
      (s.ticked now).lastOutMs = (if s.tickOutSeq < s.outSeq then some now else s.lastOutMs) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nextTick_eq_none (s : State) : s.nextTick = none ↔ s.dirty = false := by
  unfold State.nextTick
  cases s.dirty <;> simp

theorem nextTick_save (s : State) (h : s.dirty = true) :
    s.nextTick = some (s.lastCkptMs + ckptIntervalMs) := by simp [State.nextTick, h]

theorem step_tick_sleeps (s : State) (now : Nat) (hd : s.dirty = false) :
    (step s (.tick now)).1.nextTick = none := by
  rw [nextTick_eq_none]
  simp [step, hd, State.ticked]

theorem tick_facts (s : State) (now : Nat) :
    (step s (.tick now)).1.dirty = true →
      s.dirty = true ∧
        now < s.lastCkptMs + ckptIntervalMs ∧ (step s (.tick now)).1.lastCkptMs = s.lastCkptMs := by
  simp only [step, State.ticked]
  split <;> simp_all

theorem ticks_settle (s : State) (now t₁ : Nat)
    (h₁ : (trace step s [.tick now]).1.nextTick = some t₁) :
    (trace step s [.tick now, .tick t₁]).1.nextTick = none := by
  simp only [trace] at h₁ ⊢
  generalize hs0 : (step s (.tick now)).1 = s0 at *
  have hd0 : s0.dirty = true := by
    cases hd : s0.dirty
    · simp [State.nextTick, hd] at h₁
    · rfl
  have ht1 : t₁ = s0.lastCkptMs + ckptIntervalMs := by
    rw [nextTick_save s0 hd0] at h₁; exact (Option.some.inj h₁).symm
  have hd1 : (step s0 (.tick t₁)).1.dirty = false := by
    cases hd : (step s0 (.tick t₁)).1.dirty
    · rfl
    · have := (tick_facts s0 t₁ hd).2.1; omega
  exact (nextTick_eq_none _).mpr hd1

theorem closeClient_bounded (s : State) (id : Nat) (h : Bounded s) :
    Bounded (closeClient s id).1 := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨h.fieldsLe, h.scanOk⟩

theorem onMsg_fields_le (s : State) (c : Peer) (m : Msg) (h : s.fields.length ≤ maxFields) :
    (onMsg s c m).1.fields.length ≤ maxFields := by
  unfold onMsg detachEvery freshen
  grind

theorem onMsg_scan (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.scan = s.scan := by
  unfold onMsg detachEvery freshen
  grind

theorem onMsg_bounded {s : State} {c : Peer} (m : Msg) (h : Bounded s) : Bounded (onMsg s c m).1 :=
  ⟨onMsg_fields_le s c m h.fieldsLe, by
    rw [onMsg_scan]; exact h.scanOk⟩

theorem client?_mem {s : State} {id : Nat} {c : Peer} (h : s.client? id = some c) :
    c ∈ s.clients := List.mem_of_find?_eq_some h

theorem feedMsgs_induct (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    {P : State × List (Effect Plan) → Prop}
    (pres :
      ∀ acc c m,
        m ∈ msgs →
          Effect.close id ∉ acc.2 →
          Effect.exit ∉ acc.2 →
          acc.1.client? id = some c → P acc → P ((onMsg acc.1 c m).1, acc.2 ++ (onMsg acc.1 c m).2))
    (h : P acc) : P (feedMsgs id msgs acc) := by
  unfold feedMsgs
  apply List.foldlRecOn
  · exact h
  · intro current hc m hm
    split
    · exact hc
    · rename_i hstop
      simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hstop
      split
      · exact hc
      · rename_i c hfind
        exact pres current c m hm hstop.1 hstop.2 hfind hc

theorem feedMsgs_append (id : Nat) (before after : List Msg) (acc : State × List (Effect Plan)) :
    feedMsgs id (before ++ after) acc = feedMsgs id after (feedMsgs id before acc) :=
  List.foldl_append

theorem feedMsgs_stopped_suffix (id : Nat) (before after : List Msg)
    (acc : State × List (Effect Plan))
    (h : Effect.close id ∈ (feedMsgs id before acc).2 ∨ Effect.exit ∈ (feedMsgs id before acc).2) :
    feedMsgs id (before ++ after) acc = feedMsgs id before acc := by
  rw [feedMsgs_append]
  apply feedMsgs_induct id after (feedMsgs id before acc) (P := (· = feedMsgs id before acc)) ?_ rfl
  intro current _ _ _ hclose hexit _ heq
  subst current
  exact (h.elim hclose hexit).elim

theorem feedMsgs_after_close (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : Effect.close id ∈ acc.2) : feedMsgs id msgs acc = acc :=
  feedMsgs_stopped_suffix id [] msgs acc (Or.inl h)

theorem feedMsgs_after_exit (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : Effect.exit ∈ acc.2) : feedMsgs id msgs acc = acc :=
  feedMsgs_stopped_suffix id [] msgs acc (Or.inr h)

theorem feedMsgs_preserves (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    {P : State → Prop} (pres : ∀ s c m, s.client? id = some c → P s → P (onMsg s c m).1)
    (h : P acc.1) : P (feedMsgs id msgs acc).1 :=
  feedMsgs_induct id msgs acc (P := fun r => P r.1)
    (fun current c m _ _ _ hc hs => pres current.1 c m hc hs) h

theorem run_preserves (s : State) (evs : List Event) {P : State → Prop}
    (pres : ∀ s ev, ev ∈ evs → P s → P (step s ev).1) (h : P s) : P (run s evs).1 := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev evs ih =>
    exact
      ih (step s ev).1 (fun s e he hs => pres s e (List.mem_cons_of_mem ev he) hs)
        (pres s ev List.mem_cons_self h)

theorem step_unended (s : State) (ev : Event) (unended : s.ended = none)
    (quiet : (ev.ends true).isNone) : (step s ev).1.ended = none := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | msg cid m =>
    rw [step_msg]
    exact
      feedMsgs_preserves _ _ _ (P := (·.ended = none)) (fun _ c m _ h => onMsg_unended h c m)
        unended
  | malformed cid =>
    simp only [step]
    split
    · exact unended
    · exact (closeClient_ended _ _).trans unended
  | closed cid => exact (closeClient_ended _ _).trans unended
  | connected cid =>
    simp only [step]
    split <;> (try split) <;> exact unended
  | ptyOut chunk => exact unended
  | tick now =>
    simp only [step]
    split <;> exact unended
  | checkpointFailed => exact unended
  | observed o => exact unended
  | notified d => exact unended
  | checkpointSaved w => exact unended
  | checkpointLate => exact unended

theorem feedMsgs_bounded (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : Bounded acc.1) : Bounded (feedMsgs id msgs acc).1 :=
  feedMsgs_preserves id msgs acc (fun _ _ m _ hs => onMsg_bounded m hs) h

theorem step_bounded (s : State) (ev : Event) (h : Bounded s) : Bounded (step s ev).1 := by
  obtain ⟨hlb, hscan⟩ := h
  have h' : Bounded s := ⟨hlb, hscan⟩
  unfold step
  split
  · split
    · exact h'
    · exact ⟨hlb, hscan⟩
  · split
    · exact h'
    · exact onMsg_bounded _ h'
  · split
    · exact h'
    · exact closeClient_bounded s _ h'
  · exact closeClient_bounded s _ h'
  · exact ⟨hlb, Terminal.Mediation.feed_bounded _ _ _ hscan⟩
  · exact ⟨hlb, Terminal.Mediation.finish_bounded s.scan⟩
  · exact ⟨hlb, Terminal.Mediation.finish_bounded s.scan⟩
  · exact ⟨hlb, Terminal.Mediation.finish_bounded s.scan⟩
  · split
    · exact ⟨hlb, hscan⟩
    · exact ⟨hlb, hscan⟩
  · exact ⟨hlb, hscan⟩
  · exact ⟨hlb, hscan⟩
  · exact ⟨hlb, hscan⟩
  · exact ⟨hlb, hscan⟩
  · exact ⟨hlb, hscan⟩

def Ranked (next : Nat) (c : Peer) : Prop := c.attached = true → c.seq < next

def Held (s : State) : Prop := (s.clients.map (·.id)).Nodup ∧ ∀ c ∈ s.clients, Ranked s.attachSeq c

theorem Ranked.mono {n m : Nat} {c : Peer} (h : Ranked n c) (le : n ≤ m) : Ranked m c := fun a =>
  Nat.lt_of_lt_of_le (h a) le

theorem boot_held (vt : Vt.Vt) (fields metaKv : List (String × String)) :
    Held (State.boot vt fields metaKv) := ⟨List.nodup_nil, nofun⟩

theorem setClient_held {s : State} {c : Peer} (h : Held s) (hc : Ranked s.attachSeq c) :
    Held (s.setClient c) := by
  refine ⟨?_, ?_⟩
  · have ids : (s.setClient c).clients.map (·.id) = s.clients.map (·.id) := by
      simp only [State.setClient, List.map_map]
      apply List.map_congr_left
      intro c' _
      by_cases e : c'.id = c.id <;> simp [e]
    rw [ids]
    exact h.1
  · intro c' hc'
    simp only [State.setClient, List.mem_map] at hc'
    obtain ⟨c'', mem, rfl⟩ := hc'
    by_cases e : c''.id = c.id
    · have pick : (if c''.id == c.id then c else c'') = c := by simp [e]
      rw [pick]
      exact hc
    · have pick : (if c''.id == c.id then c else c'') = c'' := by simp [e]
      rw [pick]
      exact h.2 c'' mem

theorem setClient_next_held {s : State} {c : Peer} (h : Held s) (next : Nat)
    (le : s.attachSeq ≤ next) (hc : Ranked next c) :
    Held { s.setClient c with attachSeq := next } := by
  have set :=
    setClient_held (s := { s with attachSeq := next }) (c := c)
      ⟨h.1, fun c' mem => (h.2 c' mem).mono le⟩ hc
  exact set

theorem closeClient_held (s : State) (id : Nat) (h : Held s) : Held (closeClient s id).1 := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  have next : (closeClient s id).1.attachSeq = s.attachSeq := by
    rw [e]
    rfl
  have clients : (closeClient s id).1.clients = s.clients.filter (·.id != id) := by
    rw [e]
    rfl
  refine ⟨?_, fun c hc => ?_⟩
  · rw [clients]
    exact h.1.sublist (List.filter_sublist.map _)
  · rw [clients] at hc
    rw [next]
    exact h.2 c (List.mem_filter.mp hc).1

theorem detach_held {s : State} (h : Held s) (dirty : Bool) :
    Held
      { s with
        clients := s.clients.map (fun c => { c with attached := false }), dirty } := by
  refine ⟨?_, fun c mem => ?_⟩
  · show ((s.clients.map fun c => { c with attached := false }).map (·.id)).Nodup
    rw [List.map_map]
    exact h.1
  · obtain ⟨c0, -, rfl⟩ := List.mem_map.mp mem
    intro a
    cases a

theorem onMsg_held (s : State) (c : Peer) (m : Msg) (h : Held s) (hc : Ranked s.attachSeq c) :
    Held (onMsg s c m).1 := by
  have le : s.attachSeq ≤ s.nextSeq + 1 := Nat.le_succ_of_le (nextSeq_ge s)
  have attach :
    ∀ (mode : Mode) (cols rows : UInt32) (joined : Bool),
      Ranked (s.nextSeq + 1)
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined } :=
    fun _ _ _ _ _ => Nat.lt_succ_self _
  have next : ∀ p : Peer, p.seq = s.nextSeq → Ranked (s.nextSeq + 1) p := fun _ seq _ => by omega
  unfold onMsg detachEvery freshen controlResize resizeOwned resize
  dsimp only
  repeat' split
  all_goals
    first
    | exact h
    | exact detach_held h _
    | exact setClient_held h hc
    | exact setClient_next_held h _ le (attach _ _ _ _)
    | exact setClient_next_held h _ le (by exact next _ rfl)

theorem marks_held {s t : State} (h : Held s) (seq : t.attachSeq = s.attachSeq)
    (marks :
      ∃ f : Peer → Bool,
        t.clients = s.clients ∨ t.clients = s.clients.map fun c => { c with joined := f c }) :
    Held t := by
  obtain ⟨f, e | e⟩ := marks
  · unfold Held
    rw [e, seq]
    exact h
  · unfold Held
    rw [e, seq]
    refine ⟨by simpa [List.map_map, Function.comp_def] using h.1, fun c hc => ?_⟩
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hc
    exact h.2 c mem

theorem client?_marks {s t : State} (f : Peer → Bool)
    (e : t.clients = s.clients.map fun c => { c with joined := f c }) (id : Nat) :
    t.client? id = (s.client? id).map fun c => { c with joined := f c } := by
  rw [State.client?, State.client?, e, List.find?_map]
  rfl

theorem marks_any {s t : State}
    (marks :
      ∃ f : Peer → Bool,
        t.clients = s.clients ∨ t.clients = s.clients.map fun c => { c with joined := f c })
    (P : Peer → Bool) (inv : ∀ (c : Peer) (j : Bool), P { c with joined := j } = P c) (id : Nat) :
    (t.client? id).any P = (s.client? id).any P := by
  obtain ⟨f, e | e⟩ := marks
  · rw [State.client?, State.client?, e]
  · rw [client?_marks f e]
    cases s.client? id with
    | none => rfl
    | some c => exact inv c (f c)

theorem ptyOut_marks (s : State) (chunk : List UInt8) :
    ∃ f : Peer → Bool,
      (step s (.ptyOut chunk)).1.clients = s.clients ∨
        (step s (.ptyOut chunk)).1.clients = s.clients.map fun c => { c with joined := f c } := by
  simp only [step]
  split
  · exact ⟨_, .inr rfl⟩
  · exact ⟨fun _ => false, .inl rfl⟩

theorem childExited_marks (s : State) (o : Outcome) :
    (step s (.childExited o)).1.clients = s.clients.map fun c => { c with joined := false } := rfl

theorem stopped_marks (s : State) (o : Outcome) :
    (step s (.stopped o)).1.clients = s.clients.map fun c => { c with joined := false } := rfl

theorem signal_marks (s : State) (n : UInt8) :
    (step s (.signal n)).1.clients = s.clients.map fun c => { c with joined := false } := rfl

theorem step_held (s : State) (ev : Event) (h : Held s) : Held (step s ev).1 := by
  unfold step
  split
  · rename_i id
    split
    · exact h
    · rename_i fresh
      refine ⟨?_, fun c hc => ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨h.1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
        intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        intro e
        subst e
        obtain ⟨c, mem, rfl⟩ := List.mem_map.mp ha
        exact fresh (List.any_eq_true.mpr ⟨c, mem, by simp⟩)
      · rcases List.mem_append.mp hc with hc | hc
        · exact h.2 c hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc
          exact fun a => by simp at a
  · split
    · exact h
    · rename_i c hfind
      exact onMsg_held s c _ h (h.2 c (client?_mem hfind))
  · split
    · exact h
    · exact closeClient_held s _ h
  · exact closeClient_held s _ h
  · refine marks_held h rfl ?_
    dsimp only
    split
    · exact ⟨_, .inr rfl⟩
    · exact ⟨fun _ => false, .inl rfl⟩
  · exact marks_held h rfl ⟨fun _ => false, .inr rfl⟩
  · exact marks_held h rfl ⟨fun _ => false, .inr rfl⟩
  · exact marks_held h rfl ⟨fun _ => false, .inr rfl⟩
  · split
    · exact h
    · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h

theorem run_held (s : State) (evs : List Event) (h : Held s) : Held (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_held s ev hs) h

theorem onMsg_vt_preserves {P : Vt.Vt → Prop}
    (hresize : ∀ vt cols rows, P vt → P (vt.resize cols rows)) {s : State} {c : Peer} (m : Msg)
    (h : P s.vt) : P (onMsg s c m).1.vt := by
  unfold onMsg detachEvery freshen
  grind

theorem step_vt_preserves {P : Vt.Vt → Prop}
    (hresize : ∀ vt cols rows, P vt → P (vt.resize cols rows))
    (hfeed : ∀ vt bytes, P vt → P (vt.feed bytes)) (s : State) (ev : Event) (h : P s.vt) :
    P (step s ev).1.vt := by
  unfold step
  split
  · split
    · exact h
    · exact h
  · split
    · exact h
    · exact onMsg_vt_preserves hresize _ h
  · split
    · exact h
    · exact closeClient_vt_preserves hresize s _ h
  · exact closeClient_vt_preserves hresize s _ h
  · dsimp only
    rw [Terminal.Mediation.feed_vt]
    exact hfeed _ _ h
  · exact h
  · exact h
  · exact h
  · split
    · exact h
    · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h

open Terminal.Vt (Good) in
theorem step_vt_good (s : State) (ev : Event) (h : Good s.vt) : Good (step s ev).1.vt :=
  step_vt_preserves (fun _ cols rows hv => Terminal.Vt.Good.resize cols rows hv)
    (fun _ bytes hv => Terminal.Vt.Good.feed bytes hv) s ev h

theorem outSeq_ptyOut (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.outSeq = s.outSeq + 1 := rfl

theorem unseen_ptyOut (s : State) (chunk : List UInt8) :
    unseen (step s (.ptyOut chunk)).1 =
      (!(s.clients.any (·.attached)) &&
        (unseen s || (Terminal.Mediation.feed s.vt s.scan chunk).lines)) := by
  simp only [unseen, step]

theorem onMsg_screen (s : State) (c : Peer) (free : c.attached = false) :
    onMsg s c .screen =
      ({ s with
          lookSeq := s.outSeq, asking := false, notice := none, finished := none,
          unseenLines := false },
        outputMsgs c.id (Render.screenText s.vt) ++ [.send c.id .done]) := by
  simp only [onMsg, free, Bool.false_eq_true, ↓reduceIte]

theorem screen_marks_seen (s : State) (c : Peer) (free : c.attached = false) :
    unseen (onMsg s c .screen).1 = false := by simp [onMsg_screen s c free, unseen]

theorem screen_behind_zero (s : State) (c : Peer) (free : c.attached = false) :
    behind (onMsg s c .screen).1 = 0 := by simp [onMsg_screen s c free, behind]

theorem onMsg_outSeq (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.outSeq = s.outSeq := by
  unfold onMsg detachEvery freshen
  grind

theorem onMsg_lookSeq_le (s : State) (c : Peer) (m : Msg) (h : s.lookSeq ≤ s.outSeq) :
    (onMsg s c m).1.lookSeq ≤ (onMsg s c m).1.outSeq := by
  unfold onMsg detachEvery freshen
  grind

theorem step_lookSeq_le (s : State) (ev : Event) (h : s.lookSeq ≤ s.outSeq) :
    (step s ev).1.lookSeq ≤ (step s ev).1.outSeq := by
  unfold step
  dsimp only
  repeat' split
  all_goals
    first
    | exact h
    | exact onMsg_lookSeq_le _ _ _ h
    | (rw [(closeClient_seqs s _).1, (closeClient_seqs s _).2]; exact h)
    | (dsimp only; omega)

theorem run_lookSeq_le (s : State) (evs : List Event) (h : s.lookSeq ≤ s.outSeq) :
    (run s evs).1.lookSeq ≤ (run s evs).1.outSeq :=
  run_preserves s evs (P := fun s => s.lookSeq ≤ s.outSeq)
    (fun s ev _ hs => step_lookSeq_le s ev hs) h

theorem client?_id {s : State} {id : Nat} {c : Peer} (h : s.client? id = some c) : c.id = id := by
  have hp := (List.find?_eq_some_iff_append.mp h).1
  simpa using hp

theorem find?_map_set (c : Peer) (other : Nat) (hne : other ≠ c.id) :
    ∀ (l : List Peer),
      (l.map (fun c' => if c'.id == c.id then c else c')).find? (·.id == other) =
        l.find? (·.id == other) := by
  intro l
  induction l <;> grind

theorem find?_filter_drop (id other : Nat) (hne : other ≠ id) :
    ∀ (l : List Peer), (l.filter (·.id != id)).find? (·.id == other) = l.find? (·.id == other) := by
  intro l
  rw [List.find?_filter]
  congr 1
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  exact ⟨And.right, fun h => ⟨fun hid => hne (h.symm.trans hid), h⟩⟩

theorem setClient_other {s : State} {c : Peer} {other : Nat} (h : other ≠ c.id) :
    (s.setClient c).client? other = s.client? other := find?_map_set c other h s.clients

theorem dropClient_other {s : State} {id other : Nat} (h : other ≠ id) :
    (s.dropClient id).client? other = s.client? other := find?_filter_drop id other h s.clients

theorem onMsg_other (s : State) (c : Peer) (m : Msg) {other : Nat} (h : other ≠ c.id)
    (kept : m ≠ .detachAll) : (onMsg s c m).1.client? other = s.client? other := by
  have fresh : ∀ c' : Peer, c'.id = c.id → (freshen s c').1.client? other = s.client? other :=
    fun c' same => by
    rw [freshen_client?]
    exact setClient_other (by simpa [same] using h)
  cases m
  case detachAll => exact absurd rfl kept
  all_goals
    unfold onMsg controlResize resizeOwned resize
    dsimp only
    repeat' split
  all_goals
    first
    | rfl
    | exact setClient_other h
    | exact fresh _ rfl

theorem feedMsgs_other (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)) {other : Nat}
    (h : other ≠ id) (kept : Msg.detachAll ∉ msgs) :
    (feedMsgs id msgs acc).1.client? other = acc.1.client? other := by
  apply feedMsgs_induct id msgs acc (P := fun r => r.1.client? other = acc.1.client? other) ?_ rfl
  intro r c m mem _ _ hc hs
  rw [onMsg_other r.1 c m
      (by
        rw [client?_id hc]; exact h)
      (fun e => kept (e ▸ mem))]
  exact hs

theorem step_msg_isolates (s : State) (id : Nat) (m : Msg) {other : Nat} (h : other ≠ id)
    (kept : m ≠ .detachAll) : (step s (.msg id m)).1.client? other = s.client? other := by
  rw [step_msg, feedMsgs_other id _ _ h (by simpa using Ne.symm kept)]

theorem step_malformed_isolates (s : State) (id : Nat) {other : Nat} (h : other ≠ id) :
    (step s (.malformed id)).1.client? other = s.client? other := by
  unfold step
  dsimp only
  split
  · rfl
  · obtain ⟨_, _, e⟩ := closeClient_fst s id
    rw [e]
    exact dropClient_other h

theorem run_eq_foldl (s : State) (evs : List Event) :
    run s evs =
      evs.foldl
        (fun (acc : State × List (Effect Plan)) ev =>
          ((step acc.1 ev).1, acc.2 ++ (step acc.1 ev).2))
        (s, []) := by
  have hfold :
    ∀ evs s fx,
      evs.foldl
          (fun (acc : State × List (Effect Plan)) ev =>
            ((step acc.1 ev).1, acc.2 ++ (step acc.1 ev).2))
          (s, fx) =
        ((run s evs).1, fx ++ (run s evs).2) := by
    intro evs
    induction evs with
    | nil =>
      intros; simp [run]
    | cons ev evs ih =>
      intros; simp [run, List.foldl_cons, ih, List.append_assoc]
  simpa using (hfold evs s []).symm

def WF (s : State) : Prop := Bounded s ∧ Terminal.Vt.Good s.vt

theorem step_wf (s : State) (ev : Event) (h : WF s) : WF (step s ev).1 :=
  ⟨step_bounded s ev h.1, step_vt_good s ev h.2⟩

theorem run_wf (s : State) (evs : List Event) (h : WF s) : WF (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_wf s ev hs) h

theorem run_msgs_isolates (s : State) (id : Nat) (msgs : List Msg) {other : Nat} (h : other ≠ id)
    (kept : Msg.detachAll ∉ msgs) :
    (run s (msgs.map (Event.msg id))).1.client? other = s.client? other := by
  apply run_preserves _ _ (P := fun t => t.client? other = s.client? other) ?_ rfl
  intro t ev hev ht
  obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hev
  rw [step_msg_isolates t id m h (fun e => kept (e ▸ mem))]
  exact ht

open Terminal.Vt (Live LiveReachableVt Renderable)

def LiveVt (s : State) : Prop := LiveReachableVt s.vt

theorem liveVt_iff (s : State) : LiveVt s ↔ LiveReachableVt s.terminal := Iff.rfl

theorem step_vt_live (s : State) (ev : Event) (h : LiveVt s) : LiveVt (step s ev).1 :=
  step_vt_preserves (P := LiveReachableVt) (fun _ cols rows hv => hv.resize cols rows)
    (fun _ bytes hv => hv.feed bytes) s ev h

theorem run_vt_live (s : State) (evs : List Event) (h : LiveVt s) : LiveVt (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_vt_live s ev hs) h

theorem run_vt_renderable (s : State) (evs : List Event) (h : LiveVt s) :
    Renderable (run s evs).1.vt := Terminal.Vt.renderable_of_liveReachable (run_vt_live s evs h)

theorem liveVt_boot (cols rows : Nat) (ls mk : List (String × String)) :
    LiveVt (State.boot (Vt.Vt.init cols rows) ls mk) := Live.init cols rows

theorem liveVt_boot_of_load {l : List UInt8} {c : Checkpoint.Ckpt Vt.Vt}
    (h : Checkpoint.load l = some c) (ls mk : List (String × String)) :
    LiveVt (State.boot c.vt ls mk) := Checkpoint.load_live h

def resumeVt (b : ByteArray) : Vt.Vt := bootVt ((Checkpoint.loadBytes b).map (·.vt))

theorem liveReachableVt_resumeVt (b : ByteArray) :
    Terminal.Vt.LiveReachableVt (bootVt ((Checkpoint.loadBytes b).map (·.vt))) := by
  unfold bootVt
  rcases hl : Checkpoint.loadBytes b with - | c
  · exact Live.init 80 24
  · exact .feed (.feed (Checkpoint.loadBytes_live hl) _) _

theorem run_boot_vt_live (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (h : Terminal.Vt.LiveReachableVt vt) :
    LiveVt (run (State.boot vt labels metaKv) evs).1 := run_vt_live _ _ h

theorem run_boot_vt_shape (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (h : Terminal.Vt.LiveReachableVt vt) :
    Renderable (run (State.boot vt labels metaKv) evs).1.vt ∧
      Terminal.Vt.TabsOk (run (State.boot vt labels metaKv) evs).1.vt :=
  ⟨Terminal.Vt.renderable_of_liveReachable (run_boot_vt_live vt labels metaKv evs h),
    Terminal.Vt.tabsOk_of_liveReachable (run_boot_vt_live vt labels metaKv evs h)⟩

theorem run_resume_vt_shape (b : ByteArray) (labels metaKv : List (String × String))
    (evs : List Event) :
    Renderable (run (State.boot (resumeVt b) labels metaKv) evs).1.vt ∧
      Terminal.Vt.TabsOk (run (State.boot (resumeVt b) labels metaKv) evs).1.vt :=
  run_boot_vt_shape _ labels metaKv evs (liveReachableVt_resumeVt b)

theorem run_resume_load_save (b : ByteArray) (labels metaKv : List (String × String))
    (evs : List Event) (cwd : String) :
    Checkpoint.loadBytes
        (Checkpoint.saveBytes
          { vt := (run (State.boot (resumeVt b) labels metaKv) evs).1.vt, cwd,
            fields := (run (State.boot (resumeVt b) labels metaKv) evs).1.fields }) =
      some
        { vt := (run (State.boot (resumeVt b) labels metaKv) evs).1.vt.quiesce, cwd,
          fields := (run (State.boot (resumeVt b) labels metaKv) evs).1.fields } :=
  Checkpoint.loadBytes_saveBytes_live _
    (run_boot_vt_live _ labels metaKv evs (liveReachableVt_resumeVt b))

theorem boot_wf (vt : Vt.Vt) (labels metaKv : List (String × String)) (h : Terminal.Vt.Good vt) :
    WF (State.boot vt labels metaKv) := ⟨⟨List.length_take_le _ _, trivial⟩, h⟩

theorem run_boot_wf (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (h : Terminal.Vt.Good vt) :
    WF (run (State.boot vt labels metaKv) evs).1 := run_wf _ _ (boot_wf vt labels metaKv h)

theorem resizeOwned_owner_only (s : State) (c : Peer) :
    (resizeOwned s c).2 ≠ [] → (sizeOwner s).any (·.id == c.id) = true := by
  intro hne
  unfold resizeOwned at hne
  split at hne
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact h.2
  · exact (hne rfl).elim

theorem resize_snd_eq_nil_or (s : State) (cols rows : UInt32) :
    (resize s cols rows).2 = [] ∨
      (resize s cols rows).2 =
        .resizePty (UInt32.ofNat (resize s cols rows).1.vt.colCount)
            (UInt32.ofNat (resize s cols rows).1.vt.rowCount) ::
          (s.clients.filter Peer.follows).map fun c => .restart c.id (s.vt.pushes, s.vt.takes) := by
  unfold resize
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem resize_agrees (s : State) (cols rows ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (resize s cols rows).2) :
    ec.toNat = (resize s cols rows).1.vt.colCount ∧
      er.toNat = (resize s cols rows).1.vt.rowCount := by
  revert h
  unfold resize
  split
  · simp
  · intro h
    rcases List.mem_cons.mp h with h | h
    · simp only [Effect.resizePty.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hdc, hdr⟩ := Vt.resize_dims s.vt cols.toNat rows.toNat
      change
        (UInt32.ofNat (s.vt.resize cols.toNat rows.toNat).colCount).toNat =
            (s.vt.resize cols.toNat rows.toNat).colCount ∧
          (UInt32.ofNat (s.vt.resize cols.toNat rows.toNat).rowCount).toNat =
            (s.vt.resize cols.toNat rows.toNat).rowCount
      rw [hdc, hdr]
      have hc := (Vt.clampDim_range cols.toNat).2.1
      have hr := (Vt.clampDim_range rows.toNat).2.1
      constructor <;> apply UInt32.toNat_ofNat_of_lt' <;> simp only [UInt32.size] <;> omega
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h
      cases h

theorem onMsg_resizePty_agrees (s : State) (c : Peer) (m : Msg) (ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (onMsg s c m).2) :
    ec.toNat = (onMsg s c m).1.vt.colCount ∧ er.toNat = (onMsg s c m).1.vt.rowCount := by
  revert h
  unfold onMsg freshen controlResize resizeOwned focusEffects
  dsimp only
  repeat' split
  all_goals intro h
  all_goals try simp [outputMsgs] at h
  all_goals exact resize_agrees _ _ _ _ _ h

theorem resize_same_effective (s : State) (cols rows : UInt32)
    (hsame :
      (s.vt.colCount == Vt.clampDim cols.toNat && s.vt.rowCount == Vt.clampDim rows.toNat) = true) :
    resize s cols rows = (s, []) := by simp only [resize, hsame, Bool.or_true, ite_true]

theorem resize_changed_dirty (s : State) (cols rows : UInt32)
    (h : (resize s cols rows).1.vt ≠ s.vt) : (resize s cols rows).1.dirty = true := by
  unfold resize at *
  split <;> simp_all

theorem onMsg_labels_changed_dirty (s : State) (c : Peer) (m : Msg)
    (h : (onMsg s c m).1.fields ≠ s.fields) : (onMsg s c m).1.dirty = true := by
  unfold onMsg detachEvery freshen at *
  grind

theorem controlResize_never_overrides (s : State) (c : Peer) (cols rows : UInt32)
    (h : (sizeOwner s).isSome = true) :
    controlResize s c cols rows =
      (s, [.send c.id (.err "an attached client owns the size".toUTF8.toList)]) := by
  unfold controlResize
  rw [ite_eq_left h]

theorem controlResize_applies (s : State) (c : Peer) (cols rows : UInt32)
    (hown : (sizeOwner s).isSome = false) (hnz : (cols == 0 || rows == 0) = false)
    (hdiff :
      ((s.vt.colCount == cols.toNat && s.vt.rowCount == rows.toNat) ||
          (s.vt.colCount == Vt.clampDim cols.toNat && s.vt.rowCount == Vt.clampDim rows.toNat)) =
        false) :
    controlResize s c cols rows =
      ({ s with
          vt := s.vt.resize cols.toNat rows.toNat, dirty := true },
        .resizePty (UInt32.ofNat (s.vt.resize cols.toNat rows.toNat).colCount)
              (UInt32.ofNat (s.vt.resize cols.toNat rows.toNat).rowCount) ::
            ((s.clients.filter Peer.follows).map fun p =>
              .restart p.id (s.vt.pushes, s.vt.takes)) ++
          [.send c.id .done]) := by
  unfold controlResize
  rw [ite_eq_right (by simp [hown]), ite_eq_right (by simp [hnz])]
  simp only [resize, hdiff, Bool.false_eq_true, ite_false]

theorem controlResize_same_size (s : State) (c : Peer) (cols rows : UInt32)
    (hown : (sizeOwner s).isSome = false) (hnz : (cols == 0 || rows == 0) = false)
    (hsame : (s.vt.colCount == cols.toNat && s.vt.rowCount == rows.toNat) = true) :
    controlResize s c cols rows = (s, [.send c.id .done]) := by
  unfold controlResize
  rw [ite_eq_right (by simp [hown]), ite_eq_right (by simp [hnz])]
  simp only [resize, hsame, Bool.true_or, ite_true]
  rfl

theorem onMsg_resize_control (s : State) (c : Peer) (cols rows : UInt32) (hc : c.attached = false)
    (unended : s.ended = none) : onMsg s c (.resize cols rows) = controlResize s c cols rows := by
  unfold onMsg
  simp [hc, unended]

theorem controlResize_replies (s : State) (c : Peer) (cols rows : UInt32) :
    (controlResize s c cols rows).2.any
        (fun e =>
          match e with
          | .send i .done => i == c.id
          | .send i (.err _) => i == c.id
          | _ => false) =
      true := by
  unfold controlResize resize
  repeat' split
  all_goals simp

theorem find?_map_set_self (c : Peer) :
    ∀ (l : List Peer),
      (l.find? (·.id == c.id)).isSome →
        (l.map (fun c' => if c'.id == c.id then c else c')).find? (·.id == c.id) = some c := by
  intro l
  induction l <;> grind

theorem client?_setClient {s : State} {c c0 : Peer} (h : s.client? c.id = some c0) :
    (s.setClient c).client? c.id = some c := by
  unfold State.client? at h
  exact find?_map_set_self c s.clients (by simp [h])

theorem resize_clients (s : State) (cols rows : UInt32) :
    (resize s cols rows).1.clients = s.clients := by
  unfold resize; split <;> rfl

theorem resizeOwned_frame (s : State) (c : Peer) :
    (resizeOwned s c).1.clients = s.clients ∧
      { (resizeOwned s c).1.vt.getModes with synchronized := s.vt.getModes.synchronized } =
        s.vt.getModes := by
  unfold resizeOwned resize
  repeat' split
  all_goals
    first
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, (Vt.resize_observed _ _ _).2.2.1⟩

theorem focused_setClient {s : State} {c c0 : Peer} (h : s.client? c.id = some c0)
    (ha : c.attached = true) (hs : c.mode = .writable) : (s.setClient c).focused = true := by
  have h1 := client?_setClient (c := c) h
  unfold State.client? at h1
  simp only [State.focused, List.any_eq_true]
  exact ⟨c, List.mem_of_find?_eq_some h1, by simp [ha, hs]⟩

theorem onMsg_attach_focus (s : State) (c : Peer) (cols rows : UInt32)
    (hc : s.client? c.id = some c) (h : c.attached = false) (hunfocused : s.focused = false)
    (hmode : s.vt.getModes.focusEvents = true) (unended : s.ended = none) :
    Effect.writePty (focusReport true) ∈ (onMsg s c (.attach .writable cols rows)).2 := by
  let c' : Peer :=
    { c with
      attached := true, mode := .writable, seq := s.nextSeq, cols, rows,
      joined := Output.passes s.scan }
  let s1 : State :=
    { s.setClient c' with
      attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
      finished := none, unseenLines := false }
  have hfocused : (resizeOwned s1 c').1.focused = true := by
    have hf : s1.focused = true := focused_setClient (c := c') hc rfl rfl
    simp only [State.focused, (resizeOwned_frame s1 c').1]
    exact hf
  have hmodes : (resizeOwned s1 c').1.vt.getModes.focusEvents = s.vt.getModes.focusEvents := by
    have h := congrArg Vt.Modes.focusEvents (resizeOwned_frame s1 c').2
    exact h
  have key :
    focusEffects (Mode.writable == .writable) s.focused (resizeOwned s1 c').1 =
      [.writePty (focusReport true)] := by
    simp only [focusEffects, hunfocused, hfocused, hmodes, hmode]
    rfl
  unfold onMsg freshen
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split
  · next _ he => simp [setClient_ended, unended] at he
  · show
      Effect.writePty (focusReport true) ∈
        (resizeOwned s1 c').2 ++
          focusEffects (Mode.writable == .writable) s.focused (resizeOwned s1 c').1 ++
          _
    rw [key]
    simp

theorem closeClient_focus (s : State) (id : Nat) {c : Peer} (hc : s.client? id = some c)
    (hs : c.mode = .writable) (hfocused : s.focused = true)
    (hlast : (s.dropClient id).focused = false) (hmode : s.vt.getModes.focusEvents = true) :
    Effect.writePty (focusReport false) ∈ (closeClient s id).2 := by
  have key :
    focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id) =
      [.writePty (focusReport false)] := by
    have hm : (s.dropClient id).vt.getModes.focusEvents = true := hmode
    simp only [focusEffects, hc, Option.any_some, hs, beq_self_eq_true, hfocused, hlast, hm]
    rfl
  rw [(closeClient_frame s id).2.1]
  apply List.mem_append_left
  unfold dropConnection
  dsimp only
  rw [key]
  split <;> simp

theorem focusEffects_off (typist before : Bool) (s : State)
    (h : s.vt.getModes.focusEvents = false) : focusEffects typist before s = [] := by
  unfold focusEffects
  rw [h]
  simp

theorem freshen_found {s : State} {c c' : Peer} (hc : s.client? c.id = some c)
    (same : c'.id = c.id) : (freshen s c').1.client? c.id = some { c' with seq := s.nextSeq } := by
  rw [freshen_client?]
  have found :=
    client?_setClient (s := s) (c := { c' with seq := s.nextSeq }) (by simpa [same] using hc)
  simpa [same] using found

theorem onMsg_sender (s : State) (c : Peer) (m : Msg) (hc : s.client? c.id = some c) :
    ∃ c', (onMsg s c m).1.client? c.id = some c' := by
  cases m with
  | attach mode cols rows =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc⟩
    · let c' : Peer :=
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
      have h1 : (s.setClient c').client? c.id = some c' := client?_setClient (c := c') hc
      refine ⟨c', ?_⟩
      split
      · exact h1
      · unfold resizeOwned
        split
        · simp only [State.client?, resize_clients]; exact h1
        · exact h1
  | typed =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨_, freshen_found hc rfl⟩
    · exact ⟨c, hc⟩
  | resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · split
      · exact
          ⟨_,
            client?_setClient (c :=
              { c with
                cols, rows })
              hc⟩
      · exact ⟨c, hc⟩
    · split
      · exact ⟨_, freshen_found hc rfl⟩
      · unfold controlResize
        split
        · exact ⟨c, hc⟩
        · split
          · exact ⟨c, hc⟩
          · exact
              ⟨c, by
                simp only [State.client?, resize_clients]; exact hc⟩
  | wait =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc⟩
    · exact ⟨{ c with waiting := true }, client?_setClient (c := { c with waiting := true }) hc⟩
  | detachAll =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc⟩
    · refine ⟨{ c with attached := false }, ?_⟩
      show (detachEvery s).client? c.id = _
      rw [detachEvery_client?, hc]
      rfl
  | _ =>
    refine ⟨c, ?_⟩
    unfold onMsg
    dsimp only
    repeat' split
    all_goals exact hc

theorem utf8s_no_frame (cs : List Char) : ∀ b ∈ Render.utf8s cs, b ≠ 0x09 ∧ b ≠ 0x0A := by
  intro b hb
  obtain ⟨hge, -⟩ := Render.utf8s_no_ctl cs b hb
  exact
    ⟨fun he => by
      rw [he] at hge; exact absurd hge (by decide), fun he => by
      rw [he] at hge; exact absurd hge (by decide)⟩

theorem infoText_framing (s : State) :
    ∀ b ∈ infoText s, b = 0x09 ∨ b = 0x0A ∨ (0x20 ≤ b ∧ b ≠ 0x7F) := by
  intro b hb
  simp only [infoText, List.mem_flatMap, List.mem_append, List.mem_singleton] at hb
  grind [Render.utf8s_no_ctl]

theorem infoText_text (s : State) :
    ∃ cs : List Char,
      infoText s = cs.flatMap Render.utf8 ∧
        ∀ c ∈ cs,
          c = '\t' ∨
            c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  refine
    ⟨(infoFields s).flatMap fun (k, v) =>
        (k.toList.map Render.textChar).map Render.safeChar ++ ['\t'] ++
          (v.toList.map Render.textChar).map Render.safeChar ++
          ['\n'],
      ?_, ?_⟩
  · simp only [infoText, Render.utf8s_eq_flatMap, List.flatMap_assoc, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  · intro c hc
    obtain ⟨⟨k, v⟩, -, hmem⟩ := List.mem_flatMap.mp hc
    have safe (d : Char) :
      Render.safeChar (Render.textChar d) = Render.textChar d ∧
        (0x20 ≤ (Render.textChar d).toNat ∧
          (Render.textChar d).toNat ≠ 0x7F ∧
          ¬(0x80 ≤ (Render.textChar d).toNat ∧ (Render.textChar d).toNat < 0xA0)) :=
      ⟨Render.safeChar_eq_self (Render.textChar_safe d), Render.textChar_safe d⟩
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ((⟨e, ⟨d, -, rfl⟩, rfl⟩ | rfl) | ⟨e, ⟨d, -, rfl⟩, rfl⟩) | rfl
    · rw [(safe d).1]; exact Or.inr (Or.inr (safe d).2)
    · exact Or.inl rfl
    · rw [(safe d).1]; exact Or.inr (Or.inr (safe d).2)
    · exact Or.inr (Or.inl rfl)

theorem utf8s_textChar (cs : List Char) :
    Render.utf8s (cs.map Render.textChar) =
      (cs.map Render.scrub).flatMap String.utf8EncodeChar := by
  have scrubbed : Render.safeChar ∘ Render.textChar = Render.scrub := by
    funext c
    have h := Render.textChar_safe c
    show Render.safeChar (Render.textChar c) = Render.scrub c
    rw [Render.safeChar_eq_self h, Render.textChar_eq_scrub]
  rw [Render.utf8s_eq_flatMap, List.map_map, scrubbed]
  exact congrArg ((cs.map Render.scrub).flatMap ·) (funext Render.utf8_eq_utf8EncodeChar)

theorem infoText_eq_text (s : State) : infoText s = Info.text (infoFields s) := by
  unfold infoText Info.text
  induction infoFields s with
  | nil => rfl
  | cons kv rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
    obtain ⟨k, v⟩ := kv
    have tab : String.utf8EncodeChar '\t' = [0x09] := by decide
    have newline : String.utf8EncodeChar '\n' = [0x0A] := by decide
    simp only [Info.line, utf8s_textChar, tab, newline, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append]

theorem count_utf8s_frame (cs : List Char) (b : UInt8) (hb : b = 0x09 ∨ b = 0x0A) :
    (Render.utf8s cs).count b = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  obtain ⟨h9, h10⟩ := utf8s_no_frame cs b hmem
  rcases hb with h | h
  · exact h9 h
  · exact h10 h

theorem count_frame :
    ∀ (l : List (String × String)) (b : UInt8),
      b = 0x09 ∨ b = 0x0A →
        (l.flatMap
                (fun kv =>
                  Render.utf8s (kv.1.toList.map Render.textChar) ++ [0x09] ++
                    Render.utf8s (kv.2.toList.map Render.textChar) ++
                    [0x0A])).count
            b =
          l.length
  | [], _, _ => rfl
  | kv :: t, b, hb => by
    have hz : ∀ cs : List Char, (Render.utf8s cs).count b = 0 := fun cs => count_utf8s_frame cs b hb
    rw [List.flatMap_cons, List.count_append, count_frame t b hb]
    simp only [List.count_append, hz]
    rcases hb with h | h <;> subst h <;> simp <;> omega

theorem infoText_records (s : State) :
    (infoText s).count 0x0A = (infoFields s).length ∧
      (infoText s).count 0x09 = (infoFields s).length := by
  unfold infoText
  exact ⟨count_frame (infoFields s) 0x0A (Or.inr rfl), count_frame (infoFields s) 0x09 (Or.inl rfl)⟩

theorem chunksOf_flatten {α : Type} (n : Nat) (l : List α) : (chunksOf n l).flatten = l := by
  induction l using chunksOf.induct n with
  | case1 l h =>
    rw [chunksOf]; simp [h]
  | case2 l h ih =>
    rw [chunksOf]; simp [h, ih, List.take_append_drop]

theorem chunksOf_le {α : Type} (n : Nat) (hn : 0 < n) (l : List α) :
    ∀ c ∈ chunksOf n l, c.length ≤ n := by
  induction l using chunksOf.induct n with
  | case1 l h =>
    rw [chunksOf]
    simpa [h] using (h.resolve_right (by omega) : l.length ≤ n)
  | case2 l h ih =>
    rw [chunksOf]
    simp only [h, ↓reduceDIte, List.mem_cons]
    intro c hc
    rcases hc with rfl | hc
    · simpa only [List.length_take] using Nat.min_le_left n l.length
    · exact ih c hc

theorem chunksOf_ne_nil {α : Type} (n : Nat) (l : List α) (hl : l ≠ []) :
    ∀ c ∈ chunksOf n l, c ≠ [] := by
  induction l using chunksOf.induct n with
  | case1 l h =>
    rw [chunksOf]
    simpa [h] using hl
  | case2 l h ih =>
    rw [chunksOf]
    simp only [h, ↓reduceDIte, List.mem_cons]
    have hlen : n < l.length := by omega
    intro c hc
    rcases hc with rfl | hc
    · simp only [ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨by omega, hl⟩
    · have hrest : l.drop n ≠ [] := by
        simp only [ne_eq, List.drop_eq_nil_iff]
        omega
      exact ih hrest c hc

theorem outputMsgs_payloads (id : Nat) (bs : List UInt8) :
    (outputMsgs id bs).filterMap
        (fun e =>
          match e with
          | .send _ (.output c) => some c
          | _ => none) =
      frames bs := by
  simp [outputMsgs, List.filterMap_map, Function.comp_def]

theorem outputMsgs_faithful (id : Nat) (bs : List UInt8) :
    ((outputMsgs id bs).filterMap
          (fun e =>
            match e with
            | .send _ (.output c) => some c
            | _ => none)).flatten =
      bs := by
  rw [outputMsgs_payloads id bs]
  exact Frames.frames_flatten bs

theorem outputMsgs_bounded (id : Nat) (bs : List UInt8) :
    ∀
      c ∈
        (outputMsgs id bs).filterMap
          (fun e =>
            match e with
            | .send _ (.output c) => some c
            | _ => none),
      c.length ≤ outputChunk := by
  rw [outputMsgs_payloads id bs]
  exact Frames.frames_le bs

theorem outFrames_frames (bytes : List UInt8) : Output.Frames bytes (outFrames bytes) := by
  unfold outFrames
  refine ⟨?_, ?_, ?_⟩
  · cases hv : bytes.isEmpty
    · simpa using Frames.frames_flatten bytes
    · simp [List.isEmpty_iff.mp hv]
  · intro frame hframe
    cases hv : bytes.isEmpty
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hframe
      have hne : bytes ≠ [] := fun he => by simp [he] at hv
      exact Frames.frames_fit hne frame hframe
    · simp [hv] at hframe
  · cases hv : bytes.isEmpty
    · intro n hn hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      exact Frames.frames_whole bytes n hn hlt
    · intro n _ hlt
      simp at hlt

theorem broadcast_unjoined (s : State) (bytes after after' : List UInt8)
    (h : ¬(s.clients.any (·.joined)) = true) :
    broadcast s bytes after = broadcast s bytes after' := by
  unfold broadcast
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro c hc
  have unjoined : c.joined = false := by
    cases hj : c.joined
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, (List.mem_filter.mp hc).1, hj⟩) h
  simp [unjoined]

theorem step_ptyOut_delivered (s : State) (chunk : List UInt8) (unended : s.ended = none) :
    (step s (.ptyOut chunk)).1.terminal = s.terminal.feed chunk ∧
      ∃ answers frames joined : List (List UInt8),
        (step s (.ptyOut chunk)).2 =
            answers.map Effect.writePty ++
              (s.peers.filter (·.attached)).flatMap
                (fun c =>
                  (if c.joined then joined else frames).map fun frame =>
                    Effect.send c.id (.output frame)) ∧
          answers.flatten = (Mediation.feed s.terminal s.scanner chunk).replies ∧
          Output.Frames (Mediation.feed s.terminal s.scanner chunk).visible frames ∧
          Output.Frames (Mediation.feed s.terminal (Output.outside s.scanner) chunk).visible
            joined := by
  refine ⟨step_ptyOut_vt s chunk, ?_⟩
  rw [step_ptyOut_effects]
  simp only [State.terminal, State.scanner, State.peers, unended, Option.isSome_none, Bool.or_false]
  refine
    ⟨if (Mediation.feed s.vt s.scan chunk).replies.isEmpty then []
      else [(Mediation.feed s.vt s.scan chunk).replies],
      outFrames (Mediation.feed s.vt s.scan chunk).visible,
      outFrames (Mediation.feed s.vt (Output.outside s.scan) chunk).visible, ?_, ?_,
      outFrames_frames _, outFrames_frames _⟩
  · have answers :
      (if (Mediation.feed s.vt s.scan chunk).replies.isEmpty then ([] : List (Effect Plan))
        else [Effect.writePty (Mediation.feed s.vt s.scan chunk).replies]) =
        (if (Mediation.feed s.vt s.scan chunk).replies.isEmpty then []
            else [(Mediation.feed s.vt s.scan chunk).replies]).map
          Effect.writePty := by
      split <;> rfl
    rw [answers]
    congr 1
    split
    · rfl
    · rename_i unjoined
      exact broadcast_unjoined s _ _ _ unjoined
  · cases hr : (Mediation.feed s.vt s.scan chunk).replies.isEmpty
    · simp
    · simp [List.isEmpty_iff.mp hr]

theorem infoMsgs_accepted (id : Nat) (bs : List UInt8) (h : bs.length ≤ infoReplyCap) :
    infoMsgs id bs =
      (chunksOf outputChunk bs).map (fun c => .send id (.infoReply c)) ++ [.send id .done] := by
  simp only [infoMsgs, Nat.not_lt.mpr h, ite_false]

theorem infoMsgs_refused (id : Nat) (bs : List UInt8) (h : infoReplyCap < bs.length) :
    infoMsgs id bs = [.send id (.err Wire.infoRefusal)] := by simp only [infoMsgs, h, ite_true]

theorem infoRefusal_length : Wire.infoRefusal.length ≤ outputChunk := by
  rw [Wire.infoRefusal, Wire.toUTF8_length]
  decide

theorem infoMsgs_payloads (id : Nat) (bs : List UInt8) (h : bs.length ≤ infoReplyCap) :
    (infoMsgs id bs).filterMap
        (fun e =>
          match e with
          | .send _ (.infoReply c) => some c
          | _ => none) =
      chunksOf outputChunk bs := by
  rw [infoMsgs_accepted id bs h]
  simp [List.filterMap_map, Function.comp_def]

theorem infoMsgs_faithful (id : Nat) (bs : List UInt8) (h : bs.length ≤ infoReplyCap) :
    ((infoMsgs id bs).filterMap
          (fun e =>
            match e with
            | .send _ (.infoReply c) => some c
            | _ => none)).flatten =
      bs := by
  rw [infoMsgs_payloads id bs h]
  exact chunksOf_flatten outputChunk bs

theorem infoMsgs_bounded (id : Nat) (bs : List UInt8) (dest : Nat) (m : Msg)
    (h : Effect.send dest m ∈ infoMsgs id bs) :
    dest = id ∧ m.payload.length ≤ outputChunk ∧ m.WF := by
  have hcap : outputChunk ≤ Wire.maxPayload := by decide
  unfold infoMsgs at h
  split at h
  · simp only [List.mem_singleton, Effect.send.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, infoRefusal_length, Nat.le_trans infoRefusal_length hcap, trivial⟩
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨chunk, hc, he⟩ := List.mem_map.mp h
      simp only [Effect.send.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hc := chunksOf_le outputChunk (by decide) bs chunk hc
      exact ⟨rfl, hc, Nat.le_trans hc hcap, trivial⟩
    · simp only [List.mem_singleton, Effect.send.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, trivial⟩

theorem onMsg_info_bounded (s : State) (c : Peer) (dest : Nat) (m : Msg)
    (h : Effect.send dest m ∈ (onMsg s c .info).2) :
    dest = c.id ∧ m.payload.length ≤ outputChunk ∧ m.WF := by
  rw [onMsg_info s c] at h
  generalize infoText s = bytes at h
  exact infoMsgs_bounded c.id bytes dest m h

theorem onMsg_info_faithful (s : State) (c : Peer) (h : (infoText s).length ≤ infoReplyCap) :
    (((onMsg s c .info).2).filterMap
          (fun e =>
            match e with
            | .send _ (.infoReply chunk) => some chunk
            | _ => none)).flatten =
      infoText s := by
  rw [onMsg_info s c]
  generalize infoText s = bytes at h ⊢
  exact infoMsgs_faithful c.id bytes h

theorem boot_observed (vt : Vt.Vt) (fields metaKv : List (String × String)) :
    bootVt none = Vt.Vt.init 80 24 ∧
      bootVt (some vt) = renewed Terminal.ops vt ∧
      (State.boot vt fields metaKv).terminal = vt ∧
      (State.boot vt fields metaKv).peers = [] ∧
      (State.boot vt fields metaKv).fieldList = (fields.filter (recordField ·.1)).take maxFields ∧
      (State.boot vt fields metaKv).scanner = .ground := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem run_observed (s : State) (ev : Event) (evs : List Event) (id : Nat) :
    run s [] = (s, []) ∧
      run s (ev :: evs) =
        ((run (run s [ev]).1 evs).1, (run s [ev]).2 ++ (run (run s [ev]).1 evs).2) ∧
      s.client? id = s.peers.find? (·.id == id) := by
  refine ⟨rfl, ?_, rfl⟩
  simp [run]

theorem trace_step (s : State) (evs : List Event) : trace step s evs = run s evs := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih => simp only [trace, run, ih]

theorem trace_unended_from (s : State) (unended : s.ended = none) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) : (trace step s evs).1.ended = none := by
  rw [trace_step]
  exact
    run_preserves _ evs (P := (·.ended = none))
      (fun s ev member h => step_unended s ev h (quiet ev member)) unended

theorem trace_unended (vt : Vt.Vt) (fields metadata : List (String × String)) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) :
    (trace step (State.boot vt fields metadata) evs).1.ended = none :=
  trace_unended_from _ rfl evs quiet

theorem connected_client_witness :
    (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1.client? 1 = some { id := 1 } ∧
      (State.boot (Vt.Vt.init 1 1) [] []).client? 1 = none := ⟨rfl, rfl⟩

theorem closeClient_clients (s : State) (id : Nat) :
    (closeClient s id).1.clients = s.clients.filter (·.id != id) := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

theorem closeClient_client? (s : State) (id : Nat) : (closeClient s id).1.client? id = none := by
  simp only [State.client?, closeClient_clients, List.find?_eq_none, List.mem_filter]
  intro c hc
  simpa using hc.2

theorem events_observed (s : State) (id : Nat) (chunk : List UInt8) :
    (s.client? id = none → (run s [.connected id]).1.peers = s.peers ++ [({ id } : Peer)]) ∧
      ((s.client? id).isSome = true → run s [.connected id] = (s, [])) ∧
      (run s [.closed id]).1.client? id = none ∧
      (run s [.ptyOut chunk]).1.terminal = s.terminal.feed chunk ∧
      (s.scanner = .ground → (run s [.ptyOut [0x1B]]).1.scanner = .esc) := by
  refine ⟨fun fresh => ?_, fun h => ?_, ?_, ?_, fun h => ?_⟩
  · simp [run, State.peers, step_connected_admitted s id fresh]
  · simp [run, step_connected_open s id h]
  · simpa [run, step] using closeClient_client? s id
  · simp [run, State.terminal, step_ptyOut_vt]
  · simp only [State.scanner] at h
    simp [run, State.scanner, step_ptyOut_scan, Mediation.feed, h, Mediation.Scan.advance,
      Mediation.Scan.resumed, Mediation.Scan.step, Mediation.Scan.folds, Mediation.Scan.stepLow,
      Mediation.groundStep, Mediation.ESC]

def Gated (s : State) : Prop := Output.passes s.scan = false → ∀ c ∈ s.clients, c.joined = false

theorem boot_gated (vt : Vt.Vt) (fields metaKv : List (String × String)) :
    Gated (State.boot vt fields metaKv) := fun _ _ => nofun

theorem closeClient_scan (s : State) (id : Nat) : (closeClient s id).1.scan = s.scan := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

theorem closeClient_gated (s : State) (id : Nat) (g : Gated s) : Gated (closeClient s id).1 := by
  intro quiet c mem
  rw [closeClient_scan] at quiet
  rw [closeClient_clients, List.mem_filter] at mem
  exact g quiet c mem.1

theorem setClient_unjoined {s : State} {c : Peer} (h : ∀ r ∈ s.clients, r.joined = false)
    (hc : c.joined = false) : ∀ r ∈ (s.setClient c).clients, r.joined = false := by
  intro r mem
  simp only [State.setClient, List.mem_map] at mem
  obtain ⟨r, mem, rfl⟩ := mem
  split
  · exact hc
  · exact h r mem

theorem onMsg_unjoined (s : State) (c : Peer) (m : Msg) (h : ∀ r ∈ s.clients, r.joined = false)
    (hc : c.joined = false) (quiet : Output.passes s.scan = false) :
    ∀ r ∈ (onMsg s c m).1.clients, r.joined = false := by
  unfold onMsg detachEvery freshen controlResize resizeOwned resize
  dsimp only
  repeat' split
  all_goals
    first
    | exact h
    | exact setClient_unjoined h (by exact hc)
    | exact setClient_unjoined h (by exact quiet)
    |
      exact fun r mem => by
        obtain ⟨r0, mem0, rfl⟩ := List.mem_map.mp mem
        exact h r0 mem0

theorem step_gated (s : State) (ev : Event) (g : Gated s) : Gated (step s ev).1 := by
  unfold step
  split
  · split
    · exact g
    · intro quiet c mem
      rcases List.mem_append.mp mem with mem | mem
      · exact g quiet c mem
      · rw [List.mem_singleton.mp mem]
  · split
    · exact g
    · rename_i c hfind
      intro quiet
      rw [onMsg_scan] at quiet
      exact onMsg_unjoined s c _ (g quiet) (g quiet c (client?_mem hfind)) quiet
  · split
    · exact g
    · exact closeClient_gated s _ g
  · exact closeClient_gated s _ g
  · intro quiet r mem
    dsimp only at quiet mem
    split at mem
    · rename_i gated
      obtain ⟨r0, -, rfl⟩ := List.mem_map.mp mem
      show (r0.joined && _) = false
      rw [Outside.feed_outside_quiet _ _ _ quiet]
      simp
    · rename_i unjoined
      cases hj : r.joined
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨r, mem, hj⟩) unjoined
  · exact fun _ r mem => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
      rfl
  · exact fun _ r mem => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
      rfl
  · exact fun _ r mem => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
      rfl
  · split
    · exact g
    · exact g
  · exact g
  · exact g
  · exact g
  · exact g
  · exact g

theorem run_gated (s : State) (evs : List Event) (g : Gated s) : Gated (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_gated s ev hs) g

def watcherEffect (id : Nat) : Effect Plan → Bool
  | .send to _ | .close to => to == id
  | .checkpoint => true
  | _ => false

def Watches (s : State) (id : Nat) : Prop :=
  ∀ c, s.client? id = some c → c.attached = true ∧ c.mode = .readOnly

theorem watches_of_client? {s : State} {c : Peer} (hc : s.client? c.id = some c)
    (ha : c.attached = true) (hs : c.mode = .readOnly) : Watches s c.id := by
  intro c' h
  rw [hc] at h
  cases h
  exact ⟨ha, hs⟩

theorem watches_setClient {s : State} {c c0 : Peer} {id : Nat} (hid : c.id = id)
    (hc : s.client? id = some c0) (ha : c.attached = true) (hs : c.mode = .readOnly) :
    Watches (s.setClient c) id := by
  subst hid
  exact watches_of_client? (client?_setClient hc) ha hs

theorem onMsg_watcher_record (s : State) (c : Peer) (m : Msg) (hc : s.client? c.id = some c)
    (ha : c.attached = true) (hs : c.mode = .readOnly) :
    ∃ c', (onMsg s c m).1.client? c.id = some c' ∧ c'.attached = c.attached ∧ c'.mode = c.mode := by
  cases m with
  | attach mode cols rows =>
    exact
      ⟨c, by
        rw [onMsg_attach_already s c mode cols rows ha]; exact hc, rfl, rfl⟩
  | typed =>
    rw [onMsg_typed_idle s c (.inl hs)]
    exact ⟨c, hc, rfl, rfl⟩
  | resize cols rows =>
    unfold onMsg
    dsimp only
    split
    · split
      · exact
          ⟨_,
            client?_setClient (c :=
              { c with
                cols, rows })
              hc,
            rfl, rfl⟩
      · rename_i hna
        exact absurd ha hna
    · split
      · exact ⟨_, freshen_found hc rfl, rfl, rfl⟩
      · rename_i hna
        exact absurd ha hna
  | wait =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · exact
        ⟨{ c with waiting := true }, client?_setClient (c := { c with waiting := true }) hc, rfl,
          rfl⟩
  | detachAll =>
    refine ⟨c, ?_, rfl, rfl⟩
    have e : (onMsg s c .detachAll).1 = s := by
      unfold onMsg
      simp [hs]
    rw [e]
    exact hc
  | _ =>
    refine ⟨c, ?_, rfl, rfl⟩
    unfold onMsg
    dsimp only
    repeat' split
    all_goals exact hc

theorem onMsg_watcher_own (s : State) (c : Peer) (m : Msg) (ha : c.attached = true)
    (hs : c.mode = .readOnly) : (onMsg s c m).2.all (watcherEffect c.id) = true := by
  cases m
  all_goals
    unfold onMsg freshen resizeOwned resize controlResize infoMsgs
    dsimp only
    repeat' split
  all_goals simp_all [watcherEffect, Peer.sizes]

theorem onMsg_watcher_vt (s : State) (c : Peer) (m : Msg) (ha : c.attached = true)
    (hs : c.mode = .readOnly) : (onMsg s c m).1.vt = s.vt := by
  cases m
  all_goals
    unfold onMsg freshen resizeOwned resize
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient, Peer.sizes]

theorem onMsg_watcher_labels (s : State) (c : Peer) (m : Msg) (ha : c.attached = true)
    (hs : c.mode = .readOnly) : (onMsg s c m).1.fields = s.fields := by
  cases m
  all_goals
    unfold onMsg freshen resizeOwned resize
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient, Peer.sizes]

theorem feedMsgs_watcher (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (hw : Watches acc.1 id) (hq : acc.2.all (watcherEffect id) = true) :
    Watches (feedMsgs id msgs acc).1 id ∧
      (feedMsgs id msgs acc).1.vt = acc.1.vt ∧
      (feedMsgs id msgs acc).1.fields = acc.1.fields ∧
      (feedMsgs id msgs acc).2.all (watcherEffect id) = true := by
  apply
    feedMsgs_induct id msgs acc (P := fun r =>
      Watches r.1 id ∧
        r.1.vt = acc.1.vt ∧ r.1.fields = acc.1.fields ∧ r.2.all (watcherEffect id) = true)
      ?_ ⟨hw, rfl, rfl, hq⟩
  intro r c m _ _ _ hc ⟨hw', hvt, hlb, hq'⟩
  have hid : c.id = id := client?_id hc
  subst hid
  obtain ⟨ha, hs⟩ := hw' c hc
  obtain ⟨c', hc', ha', hs'⟩ := onMsg_watcher_record r.1 c m hc ha hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c'' h''
    rw [hc'] at h''
    cases h''
    exact ⟨ha'.trans ha, hs'.trans hs⟩
  · rw [onMsg_watcher_vt r.1 c m ha hs, hvt]
  · rw [onMsg_watcher_labels r.1 c m ha hs, hlb]
  · simp [List.all_append, hq', onMsg_watcher_own r.1 c m ha hs]

theorem run_msgs_watcher (s : State) (id : Nat) (msgs : List Msg) (hw : Watches s id) :
    (run s (msgs.map (Event.msg id))).1.vt = s.vt ∧
      (run s (msgs.map (Event.msg id))).1.fields = s.fields ∧
      (run s (msgs.map (Event.msg id))).2.all (watcherEffect id) = true := by
  induction msgs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons m rest ih =>
    obtain ⟨hw', hvt, hlb, hq⟩ := feedMsgs_watcher id [m] (s, []) hw rfl
    rw [← step_msg] at hw' hvt hlb hq
    obtain ⟨hvt', hlb', hq'⟩ := ih (step s (.msg id m)).1 hw'
    simp only [List.map_cons, run]
    exact ⟨hvt'.trans hvt, hlb'.trans hlb, by simp [List.all_append, hq, hq']⟩

theorem run_readonly (s : State) (id : Nat) (msgs : List Msg) {c : Peer}
    (hc : s.client? id = some c) (attached : c.attached = true) (watcher : c.mode = .readOnly) :
    (run s (msgs.map (Event.msg id))).1.terminal = s.terminal ∧
      (run s (msgs.map (Event.msg id))).1.fieldList = s.fieldList ∧
      ∀ eff ∈ (run s (msgs.map (Event.msg id))).2,
        (∃ m, eff = .send id m) ∨ eff = .close id ∨ eff = .checkpoint := by
  have hw : Watches s id := by
    intro c' h
    rw [hc] at h
    cases h
    exact ⟨attached, watcher⟩
  obtain ⟨hvt, hlb, hq⟩ := run_msgs_watcher s id msgs hw
  refine ⟨hvt, hlb, fun eff he => ?_⟩
  have own := List.all_eq_true.mp hq eff he
  cases eff with
  | send to m => exact .inl ⟨m, by simp_all [watcherEffect]⟩
  | close to => exact .inr (.inl (by simp_all [watcherEffect]))
  | checkpoint => exact .inr (.inr rfl)
  | _ => simp [watcherEffect] at own

theorem resizeOwned_effects (s : State) (c : Peer) :
    ∀ e ∈ (resizeOwned s c).2, e.resizes = true ∨ e.restarts = true := by
  unfold resizeOwned resize
  repeat' split
  all_goals intro e mem
  all_goals simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_nil_iff] at mem
  all_goals rcases mem with rfl | ⟨_, _, rfl⟩ <;> simp [Effect.resizes, Effect.restarts]

theorem focused_setClient_unattached (s : State) (c : Peer) (ha : c.attached = false) :
    (s.setClient c).focused =
      s.clients.any (fun x => x.id != c.id && (x.attached && x.mode == .writable)) := by
  unfold State.focused State.setClient
  dsimp only
  generalize s.clients = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.any_cons, ih]
    by_cases hx : x.id = c.id
    · simp [hx, ha]
    · have hne : (x.id != c.id) = true := bne_iff_ne.mpr hx
      have hbeq : (x.id == c.id) = false := by simpa using hx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hne, Bool.true_and]

theorem onMsg_attach_writePty (t : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (bytes : List UInt8) (unended : t.ended = none) :
    Effect.writePty bytes ∈ (onMsg t c (.attach mode cols rows)).2 ↔
      c.attached = false ∧
        Effect.writePty bytes ∈
          focusEffects (mode == .writable) t.focused
            (resizeOwned
                {
                  t.setClient
                    { c with
                      attached := true, mode, seq := t.nextSeq, cols, rows,
                      joined := Output.passes t.scan } with
                  attachSeq := t.nextSeq + 1, lookSeq := t.outSeq, asking := false, notice := none,
                  finished := none, unseenLines := false }
                { c with
                  attached := true, mode, seq := t.nextSeq, cols, rows,
                  joined := Output.passes t.scan }).1 := by
  let c' : Peer :=
    { c with
      attached := true, mode, seq := t.nextSeq, cols, rows, joined := Output.passes t.scan }
  let t1 : State :=
    { t.setClient c' with
      attachSeq := t.nextSeq + 1, lookSeq := t.outSeq, asking := false, notice := none,
      finished := none, unseenLines := false }
  have hro := resizeOwned_effects t1 c'
  unfold onMsg freshen
  dsimp only
  cases ha : c.attached
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    split
    · next _ he => simp [setClient_ended, unended] at he
    · show
        Effect.writePty bytes ∈
            (resizeOwned t1 c').2 ++
              focusEffects (mode == .writable) t.focused (resizeOwned t1 c').1 ++
              _ ↔
          _
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, reduceCtorEq, or_false]
      constructor
      · rintro (hm | hm)
        · exact absurd (hro _ hm) (by simp [Effect.resizes, Effect.restarts])
        · exact hm
      · intro hm
        exact Or.inr hm
  · simp

theorem step_closed_focus (s : State) (id : Nat) (bytes : List UInt8) (unended : s.ended = none) :
    Effect.writePty bytes ∈ (step s (.closed id)).2 ↔
      bytes = [0x1B, 0x5B, 0x4F] ∧
        s.terminal.getModes.focusEvents = true ∧
        (s.client? id).any (·.mode == .writable) = true ∧
        s.peers.any (fun c => c.attached && c.mode == .writable) = true ∧
        (step s (.closed id)).1.peers.any (fun c => c.attached && c.mode == .writable) = false := by
  have hroster : (step s (.closed id)).1.peers = s.clients.filter (·.id != id) :=
    closeClient_clients s id
  rw [hroster]
  have hsub :
    (s.clients.filter (·.id != id)).any (fun c => c.attached && c.mode == .writable) = true →
      s.clients.any (fun c => c.attached && c.mode == .writable) = true := by
    simp only [List.any_eq_true, List.mem_filter]
    rintro ⟨x, ⟨hx, -⟩, h⟩
    exact ⟨x, hx, h⟩
  have hfx :
    Effect.writePty bytes ∈ (step s (.closed id)).2 ↔
      Effect.writePty bytes ∈
        focusEffects ((s.client? id).any (·.mode == .writable)) s.focused (s.dropClient id) := by
    simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, effects, resizes⟩ := closeClient_frame s id
    have heir : Effect.writePty bytes ∉ (inherit s (dropConnection s id).1 id).2 := fun h => by
      rcases resizes _ h with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
    rw [effects, List.mem_append]
    simp only [heir, or_false]
    unfold dropConnection
    dsimp only
    split <;> simp
  rw [hfx]
  have hsub' : (s.dropClient id).focused = true → s.focused = true := hsub
  unfold focusEffects
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    obtain ⟨⟨htyp, hne⟩, hmode⟩ := hcond
    have hafter : (s.dropClient id).focused = false := by
      cases h : (s.dropClient id).focused
      · rfl
      · exact absurd (by rw [h, hsub' h]) hne
    have hbefore : s.focused = true := by
      cases h : s.focused
      · exact absurd (by rw [h, hafter]) hne
      · rfl
    rw [List.mem_singleton, Effect.writePty.injEq, hafter]
    exact ⟨fun hb => ⟨hb, hmode, htyp, hbefore, hafter⟩, fun h => h.1⟩
  · rename_i hcond
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨-, hmode, htyp, hbefore, hafter⟩
    apply hcond
    have hb : s.focused = true := hbefore
    have ha : (s.dropClient id).focused = false := hafter
    have hm : (s.dropClient id).vt.getModes.focusEvents = true := hmode
    rw [htyp, hb, ha, hm]
    rfl

theorem onMsg_no_exit (s : State) (c : Peer) (m : Msg) : Effect.exit ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp

theorem step_exit_ends (s : State) (ev : Event) (seen : Bool) :
    Effect.exit ∈ (step s ev).2 → (ev.ends seen).isSome := by
  intro h
  cases ev with
  | childExited o => rfl
  | stopped o => rfl
  | signal n => rfl
  | msg id m =>
    simp only [step] at h
    split at h
    · simp at h
    · exact absurd h (onMsg_no_exit s _ m)
  | malformed id =>
    simp only [step] at h
    split at h
    · simp at h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · rcases closed_effects s id _ (by simpa only [step] using h) with h | h | ⟨_, _, h⟩ |
            ⟨_, _, h⟩ <;>
          cases h
  | closed id => rcases closed_effects s id _ h with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | connected id =>
    simp only [step] at h
    split at h <;> (try split at h) <;> simp at h
  | ptyOut chunk =>
    rw [step_ptyOut_effects] at h
    dsimp only at h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp at h
    · exact absurd h (broadcast_no_exit _ _ _)
  | tick now =>
    simp only [step] at h
    split at h <;> simp at h
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ h
    cases h
  | observed o => simp [step] at h
  | notified d => simp [step] at h

theorem step_exit_iff (s : State) (ev : Event) (seen : Bool) (unended : s.ended = none) :
    Effect.exit ∈ (step s ev).2 ↔ (ev.ends seen).isSome := by
  refine ⟨step_exit_ends s ev seen, fun h => ?_⟩
  cases ev with
  | childExited o => simp [step_childExited_effects s o unended, conclude_effects]
  | stopped o => simp [step_stopped_effects s o unended, conclude_effects]
  | signal n => simp [step_signal_effects s n unended, conclude_effects]
  | _ => simp [Event.ends] at h

theorem step_ended_reports (s : State) (ev : Event) (unended : s.ended = none) :
    (Effect.exit ∈ (step s ev).2 ↔ (ev.ends (seenBy s.peers)).isSome) ∧
      ∀ e keep,
        ev.ends (seenBy s.peers) = some (e, keep) →
          ∃ front,
            (step s ev).2 =
                front ++
                  [.record e.record, if keep then Effect.checkpoint else Effect.dropCheckpoint,
                    .exit] ∧
              Effect.checkpoint ∉ front ∧
              Effect.dropCheckpoint ∉ front ∧
              (∀ c ∈ s.peers,
                c.attached = true ∨ c.waiting = true → e.told.map (Effect.send c.id) <:+: front) ∧
              (step s ev).1.terminal = s.terminal := by
  refine ⟨step_exit_iff s ev _ unended, fun e keep ends => ?_⟩
  have shaped (front : List (Effect Plan))
    (only : ∀ eff ∈ front, (∃ id m, eff = .send id m) ∨ ∃ id, eff = .close id) :
    Effect.checkpoint ∉ front ∧ Effect.dropCheckpoint ∉ front :=
    ⟨(front_quiet only).1, (front_quiet only).2.1⟩
  cases ev with
  | childExited o =>
    simp only [Event.ends, Option.some.injEq, Prod.mk.injEq] at ends
    obtain ⟨rfl, rfl⟩ := ends
    obtain ⟨front, effects, only, heard⟩ :=
      conclude_shape s (.program o) (!seenBy s.peers || o.interrupts)
    refine ⟨.finalScreen :: front, ?_, ?_, ?_, fun c hc listening => ?_, rfl⟩
    · rw [step_childExited_effects s o unended, effects]
      rfl
    · simpa using (shaped front only).1
    · simpa using (shaped front only).2
    · exact (heard c hc listening).trans (List.suffix_cons _ _).isInfix
  | stopped o =>
    simp only [Event.ends, Option.some.injEq, Prod.mk.injEq] at ends
    obtain ⟨rfl, rfl⟩ := ends
    obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.program o) false
    exact
      ⟨front, (step_stopped_effects s o unended).trans effects, (shaped front only).1,
        (shaped front only).2, heard, rfl⟩
  | signal n =>
    simp only [Event.ends, Option.some.injEq, Prod.mk.injEq] at ends
    obtain ⟨rfl, rfl⟩ := ends
    obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.saved n) true
    refine ⟨.hangUp :: front, ?_, ?_, ?_, fun c hc listening => ?_, rfl⟩
    · rw [step_signal_effects s n unended, effects]
      rfl
    · simpa using (shaped front only).1
    · simpa using (shaped front only).2
    · exact (heard c hc listening).trans (List.suffix_cons _ _).isInfix
  | _ => simp [Event.ends] at ends

theorem onMsg_rendered_run (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).2.all (!·.rendered) ∨
      ∃ frames, (onMsg s c m).2 = frames ++ [.send c.id .done] ∧ frames.all (·.rendered) := by
  cases m
  case info =>
    unfold onMsg freshen infoMsgs
    dsimp only
    split
    · exact Or.inl (by simp [Effect.rendered])
    · exact Or.inr ⟨_, rfl, by simp [Effect.rendered]⟩
  case history =>
    unfold onMsg freshen outputMsgs
    dsimp only
    split
    · exact Or.inl (by simp [Effect.rendered])
    · exact Or.inr ⟨_, rfl, by simp [Effect.rendered]⟩
  case screen =>
    unfold onMsg freshen outputMsgs
    dsimp only
    split
    · exact Or.inl (by simp [Effect.rendered])
    · exact Or.inr ⟨_, rfl, by simp [Effect.rendered]⟩
  all_goals
    left
    unfold onMsg freshen controlResize resizeOwned resize focusEffects
    dsimp only
    repeat' split
  all_goals simp_all [Effect.rendered, Outbox.sized]
  all_goals
    intro m told
    rcases told_mem told with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem filter_false_nil {α : Type} (l : List α) : l.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.mpr (by simp)

theorem onMsg_resizes_le (s : State) (c : Peer) (m : Msg) :
    ((onMsg s c m).2.filter (·.resizes)).length ≤ 1 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals
    simp_all [Effect.resizes, List.filter_append, List.filter_map, List.filter_flatMap,
      List.map_const', Function.comp_def, filter_false_nil]

theorem step_msg_one_reply (s : State) (id : Nat) (m : Msg) :
    Effect.OneReply id (step s (.msg id m)).2 ∧
      ((step s (.msg id m)).2.filter (·.resizes)).length ≤ 1 := by
  cases hc : s.client? id with
  | none => exact ⟨Or.inl (by simp [step, hc]), by simp [step, hc]⟩
  | some c =>
    have hid := client?_id hc
    simp only [step, hc]
    refine ⟨?_, onMsg_resizes_le s c m⟩
    rcases onMsg_rendered_run s c m with h | ⟨frames, hfr, hall⟩
    · exact Or.inl h
    · exact
        Or.inr
          ⟨[], frames, [], by
            rw [hfr, hid]; simp, hall, rfl⟩

theorem not_oneReply_of_last_rendered {Plan : Type} {id : Nat} {effs : List (Effect Plan)}
    (last : effs.getLast?.map Effect.rendered = some true) : ¬Effect.OneReply id effs := by
  obtain ⟨e, he, rendered⟩ := Option.map_eq_some_iff.mp last
  rintro (none | ⟨pre, frames, post, rfl, -, quiet⟩)
  · have := List.all_eq_true.mp none e (List.mem_of_getLast? he)
    simp [rendered] at this
  · rw [List.getLast?_append] at he
    cases tail : (Effect.send id .done :: post).getLast? with
    | none => simp at tail
    | some x =>
      rw [tail, Option.some_or] at he
      cases he
      rcases List.mem_cons.mp (List.mem_of_getLast? tail) with rfl | inPost
      · simp [Effect.rendered] at rendered
      · have := List.all_eq_true.mp quiet _ (List.mem_append_right _ inPost)
        simp [rendered] at this

theorem eq_of_id_eq {l : List Peer} (nodup : (l.map (·.id)).Nodup) {a b : Peer} (ha : a ∈ l)
    (hb : b ∈ l) (same : a.id = b.id) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', same.symm⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', same⟩) nodup.1
    · exact ih nodup.2 ha' hb'

theorem setClient_found {s : State} {id : Nat} {c : Peer} (nodup : (s.clients.map (·.id)).Nodup)
    (hc : s.client? id = some c) : s.setClient c = s := by
  have mem := client?_mem hc
  have keep : ∀ b ∈ s.clients, (if b.id == c.id then c else b) = b := by
    intro b hb
    split
    · rename_i same
      exact eq_of_id_eq nodup mem hb (beq_iff_eq.mp same).symm
    · rfl
  have kept : s.clients.map (fun b => if b.id == c.id then c else b) = s.clients := by
    conv =>
      rhs; rw [← List.map_id s.clients]
    exact List.map_congr_left keep
  simp only [State.setClient, kept]

theorem closeClient_watcher (s : State) (id : Nat) {c : Peer} (hc : s.client? id = some c)
    (hs : c.mode = .readOnly) (nodup : (s.clients.map (·.id)).Nodup) :
    ∀ e ∈ (closeClient s id).2, e = .checkpoint := by
  have unowned : (sizeOwner s).any (·.id == id) = false := by
    cases owner : sizeOwner s with
    | none => rfl
    | some o =>
      obtain ⟨mem, sized⟩ := sizeOwner_mem owner
      simp only [Option.any_some, beq_eq_false_iff_ne, ne_eq]
      intro same
      have := eq_of_id_eq nodup mem (client?_mem hc) (same.trans (client?_id hc).symm)
      subst this
      simp [Peer.sizes, hs] at sized
  obtain ⟨-, effects, -⟩ := closeClient_frame s id
  rw [effects, inherit_none s (dropConnection s id).1 id (.inl unowned)]
  unfold dropConnection focusEffects
  simp only [hc, Option.any_some, hs, mode_beq, reduceCtorEq, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  split <;> simp

theorem onMsg_fields (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.fields = s.fields := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem step_fields_kept (s : State) (ev : Event) : (step s ev).1.fieldList = s.fieldList := by
  simp only [State.fieldList]
  cases ev with
  | msg id m =>
    dsimp only [step]
    split
    · rfl
    · exact onMsg_fields _ _ m
  | malformed id =>
    dsimp only [step]
    split
    · rfl
    · simp
  | connected id =>
    dsimp only [step]
    split <;> (try split) <;> rfl
  | closed id => simp [step]
  | tick now =>
    dsimp only [step]
    split <;> rfl
  | _ => rfl

theorem closeClient_metaKv (s : State) (id : Nat) : (closeClient s id).1.metaKv = s.metaKv := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

theorem onMsg_metaKv (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.metaKv = s.metaKv := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem step_metaKv (s : State) (ev : Event) : (step s ev).1.metaKv = s.metaKv := by
  cases ev with
  | msg id m =>
    dsimp only [step]
    split
    · rfl
    · exact onMsg_metaKv _ _ m
  | malformed id =>
    dsimp only [step]
    split
    · rfl
    · simp [closeClient_metaKv]
  | connected id =>
    dsimp only [step]
    split <;> (try split) <;> rfl
  | closed id => simp [step, closeClient_metaKv]
  | tick now =>
    dsimp only [step]
    split <;> rfl
  | _ => rfl

theorem boot_metaKv (vt : Vt.Vt) (labels metaKv : List (String × String)) :
    (State.boot vt labels metaKv).metaKv = metaKv := rfl

theorem trace_metaKv (s : State) (evs : List Event) : (trace step s evs).1.metaKv = s.metaKv := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih => exact (ih _).trans (step_metaKv s ev)

theorem closeClient_told (s : State) (id : Nat) : (closeClient s id).1.told = s.told := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

theorem onMsg_told (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.told = s.told := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem step_saves (s : State) (ev : Event) : (step s ev).1.saves = s.saves.hear ev := by
  simp only [State.saves]
  cases ev with
  | msg id m =>
    dsimp only [step]
    split
    · rfl
    · exact onMsg_told _ _ m
  | malformed id =>
    dsimp only [step]
    split
    · rfl
    · simp [closeClient_told, Saves.hear]
  | connected id =>
    dsimp only [step]
    split <;> (try split) <;> rfl
  | closed id => simp [step, closeClient_told, Saves.hear]
  | tick now =>
    dsimp only [step]
    split <;> rfl
  | _ => rfl

theorem boot_saves (vt : Vt.Vt) (labels metaKv : List (String × String)) :
    (State.boot vt labels metaKv).saves = {} := rfl

theorem recordField_saves {key : String} (h : Saves.keys.contains key = true) :
    recordField key = false := by
  simp only [Saves.keys, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with rfl | rfl | rfl <;> simp [recordField]

theorem infoFields_saves (s : State) :
    ∃ rest,
      infoFields s = s.metadata ++ rest ∧
        rest.filter (fun kv => Saves.keys.contains kv.1) = s.saves.fields := by
  refine ⟨(infoFields s).drop s.metaKv.length, ?_, ?_⟩
  · simp only [infoFields, State.metadata, List.append_assoc, List.drop_left]
  have hfields :
    (s.fields.filter (recordField ·.1)).filter (fun kv => Saves.keys.contains kv.1) = [] :=
    List.filter_eq_nil_iff.mpr fun kv hkv => by
      simp only [List.mem_filter] at hkv
      cases hk : Saves.keys.contains kv.1
      · simp
      · simp [recordField_saves hk] at hkv
  have htold : s.told.fields.filter (fun kv => Saves.keys.contains kv.1) = s.told.fields := by
    cases hl : s.told.landed <;> simp [Saves.fields, Saves.keys, hl]
  have htitle (t : String) : (titleFields t).filter (fun kv => Saves.keys.contains kv.1) = [] := by
    unfold titleFields
    split <;> simp [Saves.keys]
  have hnotice (n : Option (List UInt8)) :
    (noticeFields n).filter (fun kv => Saves.keys.contains kv.1) = [] := by
    unfold noticeFields
    split
    · split <;> simp [Saves.keys]
    · rfl
  have hfinished (f : Option Finished) :
    (finishedFields f).filter (fun kv => Saves.keys.contains kv.1) = [] := by
    cases f with
    | none => rfl
    | some f =>
      cases h1 : cmdlineText f.cmdline <;> cases h2 : f.status <;>
        simp [finishedFields, h1, h2, Saves.keys]
  have hpresent (observed : Option Observation) (lastOutMs : Option Nat) :
    (presentFields observed lastOutMs).filter (fun kv => Saves.keys.contains kv.1) = [] := by
    cases observed with
    | none => cases lastOutMs <;> simp [presentFields, Saves.keys]
    | some o =>
      cases lastOutMs <;> cases hl : o.login <;> cases hf : o.foreground <;> cases he : o.echo <;>
        simp [presentFields, hl, hf, he, Saves.keys]
  have hnotified (ready : Bool) (status : Option (List UInt8)) :
    (notifiedFields ready status).filter (fun kv => Saves.keys.contains kv.1) = [] := by
    unfold notifiedFields
    split
    · split <;> simp [Saves.keys]
    · simp [Saves.keys]
  have hending (e : Ending) :
    (endingFields e).filter (fun kv => Saves.keys.contains kv.1) = [] := by
    cases e with
    | program o => cases o <;> simp [endingFields, outcomeFields, Saves.keys]
    | saved n => simp [endingFields, Saves.keys]
    | dismissed => rfl
  simp only [infoFields, List.append_assoc, List.drop_left]
  cases StateRec.ended s with
  | none =>
    simp only [List.filter_append, htold, hfields, htitle, hnotice, hfinished, hpresent, hnotified,
      State.saves]
    simp [Saves.keys]
  | some
    e =>
    simp only [List.filter_append, htold, hfields, htitle, hnotice, hfinished, hpresent, hnotified,
      hending, State.saves]
    simp [Saves.keys]

theorem snapshot_cwd (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event) :
    (snapshot (trace step (State.boot vt labels metaKv) evs).1).cwd =
      (metaKv.lookup "start_dir").getD "" := by
  simp only [snapshot, trace_metaKv, boot_metaKv]

theorem infoFields_metaKv (s : State) :
    ∃ rest,
      infoFields s =
        s.metaKv ++ ("clients", toString (s.peers.filter (·.attached)).length) :: rest := by
  refine ⟨?rest, ?eq⟩
  case eq =>
    simp only [infoFields, List.append_assoc, List.cons_append, List.nil_append]
    rfl

theorem step_vt_sources (s : State) (ev : Event) :
    (∃ chunk, ev = .ptyOut chunk ∧ (step s ev).1.vt = s.vt.feed chunk) ∨
      ∃ sizes : List (Nat × Nat),
        (step s ev).1.vt =
          sizes.foldl (fun v (size : Nat × Nat) => v.resize size.1 size.2) s.vt := by
  let Sized : Vt.Vt → Prop := fun vt =>
    ∃ sizes : List (Nat × Nat),
      vt = sizes.foldl (fun v (size : Nat × Nat) => v.resize size.1 size.2) s.vt
  have hresize : ∀ vt cols rows, Sized vt → Sized (vt.resize cols rows) := by
    rintro vt cols rows ⟨sizes, rfl⟩
    exact ⟨sizes ++ [(cols, rows)], by simp⟩
  have kept : Sized s.vt := ⟨[], rfl⟩
  cases ev with
  | ptyOut chunk => exact .inl ⟨chunk, rfl, step_ptyOut_vt s chunk⟩
  | msg id m =>
    right
    show Sized (step s (.msg id m)).1.vt
    dsimp only [step]
    split
    · exact kept
    · exact onMsg_vt_preserves hresize m kept
  | malformed id =>
    right
    show Sized (step s (.malformed id)).1.vt
    dsimp only [step]
    split
    · exact kept
    · exact closeClient_vt_preserves hresize s id kept
  | connected id =>
    right
    show Sized (step s (.connected id)).1.vt
    dsimp only [step]
    split <;> (try split) <;> exact kept
  | closed id =>
    right
    show Sized (step s (.closed id)).1.vt
    exact closeClient_vt_preserves hresize s id kept
  | childExited o => exact .inr kept
  | stopped o => exact .inr kept
  | signal n => exact .inr kept
  | tick now =>
    right
    show Sized (step s (.tick now)).1.vt
    dsimp only [step]
    split <;> exact kept
  | checkpointFailed => exact .inr kept
  | observed o => exact .inr kept
  | notified d => exact .inr kept
  | checkpointSaved w => exact .inr kept
  | checkpointLate => exact .inr kept

theorem onMsg_attach_record (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (hc : s.client? c.id = some c) (fresh : c.attached = false) :
    (onMsg s c (.attach mode cols rows)).1.client? c.id =
      some
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows,
          joined := Output.passes s.scan } := by
  let c' : Peer :=
    { c with
      attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
  have h1 : (s.setClient c').client? c.id = some c' := client?_setClient (c := c') hc
  unfold onMsg freshen
  dsimp only
  simp only [fresh, Bool.false_eq_true, ↓reduceIte]
  split
  · exact h1
  · unfold resizeOwned
    split
    · simp only [State.client?, resize_clients]; exact h1
    · exact h1

theorem resize_source (s : State) (cols rows ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (resize s cols rows).2) :
    ec.toNat = Vt.clampDim cols.toNat ∧ er.toNat = Vt.clampDim rows.toNat := by
  have agrees := resize_agrees s cols rows ec er h
  revert h agrees
  unfold resize
  split
  · simp
  · intro _ agrees
    obtain ⟨hdc, hdr⟩ := Vt.resize_dims s.vt cols.toNat rows.toNat
    exact ⟨agrees.1.trans hdc, agrees.2.trans hdr⟩

theorem resizeOwned_source (s : State) (c : Peer) (ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (resizeOwned s c).2) :
    c.cols ≠ 0 ∧
      c.rows ≠ 0 ∧ ec.toNat = Vt.clampDim c.cols.toNat ∧ er.toNat = Vt.clampDim c.rows.toNat := by
  unfold resizeOwned at h
  split at h
  · rename_i owner
    obtain ⟨hc, hr⟩ := resize_source s c.cols c.rows ec er h
    refine ⟨fun zero => ?_, fun zero => ?_, hc, hr⟩ <;> simp [Peer.sizes, zero] at owner
  · simp at h

theorem controlResize_source (s : State) (c : Peer) (cols rows ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (controlResize s c cols rows).2) :
    cols ≠ 0 ∧
      rows ≠ 0 ∧ ec.toNat = Vt.clampDim cols.toNat ∧ er.toNat = Vt.clampDim rows.toNat := by
  unfold controlResize at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i real
      dsimp only at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨hc, hr⟩ := resize_source s cols rows ec er h
        refine ⟨fun zero => ?_, fun zero => ?_, hc, hr⟩ <;> simp [zero] at real
      · simp at h

theorem freshen_source (s : State) (c : Peer) (ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (freshen s c).2.2) :
    c.cols ≠ 0 ∧
      c.rows ≠ 0 ∧ ec.toNat = Vt.clampDim c.cols.toNat ∧ er.toNat = Vt.clampDim c.rows.toNat := by
  unfold freshen at h
  dsimp only at h
  split at h
  · rename_i sized
    obtain ⟨hc, hr⟩ := resize_source _ c.cols c.rows ec er h
    refine ⟨fun zero => ?_, fun zero => ?_, hc, hr⟩ <;> simp [Peer.sizes, zero] at sized
  · simp at h

theorem onMsg_resizePty_source (s : State) (c : Peer) (m : Msg) (ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (onMsg s c m).2) :
    ∃ mode width height,
      (m = .attach mode width height ∨
          m = .resize width height ∨ m = .typed ∧ width = c.cols ∧ height = c.rows) ∧
        width ≠ 0 ∧
        height ≠ 0 ∧ ec.toNat = Vt.clampDim width.toNat ∧ er.toNat = Vt.clampDim height.toNat := by
  cases m with
  | attach mode cols
    rows =>
    let c' : Peer :=
      { c with
        attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan }
    let s1 : State :=
      { s.setClient c' with
        attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
        finished := none, unseenLines := false }
    revert h
    unfold onMsg
    dsimp only
    cases ha : c.attached
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · intro h
        simp at h
      · show
          Effect.resizePty ec er ∈
              (resizeOwned s1 c').2 ++
                focusEffects (mode == .writable) s.focused (resizeOwned s1 c').1 ++
                _ →
            _
        intro h
        simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · obtain ⟨hc, hr, hec, her⟩ := resizeOwned_source s1 c' ec er h
          exact ⟨mode, cols, rows, .inl rfl, hc, hr, hec, her⟩
        · unfold focusEffects at h
          split at h <;> simp at h
        · simp at h
    · simp
  | typed =>
    revert h
    unfold onMsg
    dsimp only
    split
    · intro h
      obtain ⟨hc, hr, hec, her⟩ := freshen_source s c ec er h
      exact ⟨.writable, c.cols, c.rows, .inr (.inr ⟨rfl, rfl, rfl⟩), hc, hr, hec, her⟩
    · simp
  | resize cols rows =>
    revert h
    unfold onMsg
    dsimp only
    split
    · intro h
      split at h <;> simp at h
    · split
      · intro h
        obtain ⟨hc, hr, hec, her⟩ := freshen_source _ _ ec er h
        exact ⟨.writable, cols, rows, .inr (.inl rfl), hc, hr, hec, her⟩
      · intro h
        obtain ⟨hc, hr, hec, her⟩ := controlResize_source _ _ cols rows ec er h
        exact ⟨.writable, cols, rows, .inr (.inl rfl), hc, hr, hec, her⟩
  | _ =>
    revert h
    unfold onMsg outputMsgs focusEffects
    dsimp only
    repeat' split
    all_goals simp

theorem conclude_no_resize (s : State) (ending : Ending) (keep : Bool) (cols rows : UInt32) :
    Effect.resizePty cols rows ∉ (conclude s ending keep).2 := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s ending keep
  rw [effects]
  intro h
  rcases List.mem_append.mp h with h | h
  · exact (front_quiet only).2.2.2.2.2 cols rows h
  · cases keep <;> simp at h

theorem closeClient_resizePty_source (s : State) (id : Nat) (cols rows : UInt32)
    (h : Effect.resizePty cols rows ∈ (closeClient s id).2) :
    s.ended = none ∧
      ∃ o ∈ s.clients,
        o.id ≠ id ∧
          o.sizes = true ∧
          cols.toNat = Vt.clampDim o.cols.toNat ∧ rows.toNat = Vt.clampDim o.rows.toNat := by
  rw [(closeClient_frame s id).2.1, List.mem_append] at h
  rcases h with h | h
  · rcases dropConnection_effects s id _ h with h | h <;> cases h
  · rcases inherit_eq s (dropConnection s id).1 id with e | ⟨ended, -, o, owner, e⟩
    · rw [e] at h
      cases h
    · rw [e] at h
      obtain ⟨mem, sized⟩ := sizeOwner_mem owner
      rw [dropConnection_clients, List.mem_filter, bne_iff_ne] at mem
      exact ⟨ended, o, mem.1, mem.2, sized, resize_source _ _ _ _ _ h⟩

theorem step_resizePty_source (s : State) (ev : Event) (cols rows : UInt32)
    (resized : Effect.resizePty cols rows ∈ (step s ev).2) :
    (∃ id c,
        s.client? id = some c ∧
          ∃ m,
            ev = .msg id m ∧
              ∃ mode width height,
                (m = .attach mode width height ∨
                    m = .resize width height ∨ m = .typed ∧ width = c.cols ∧ height = c.rows) ∧
                  width ≠ 0 ∧
                  height ≠ 0 ∧
                  cols.toNat = Vt.clampDim width.toNat ∧ rows.toNat = Vt.clampDim height.toNat) ∨
      s.ended = none ∧
        ∃ id,
          (ev = .malformed id ∨ ev = .closed id) ∧
            ∃ o ∈ s.clients,
              o.id ≠ id ∧
                o.sizes = true ∧
                cols.toNat = Vt.clampDim o.cols.toNat ∧ rows.toNat = Vt.clampDim o.rows.toNat := by
  cases ev with
  | msg id m =>
    left
    cases hc : s.client? id with
    | none => simp [step, hc] at resized
    | some c =>
      simp only [step, hc] at resized
      exact ⟨id, c, hc, m, rfl, onMsg_resizePty_source s c m cols rows resized⟩
  | malformed id =>
    right
    cases hc : s.client? id with
    | none => simp [step, hc] at resized
    | some c =>
      simp only [step, hc] at resized
      rcases List.mem_cons.mp resized with h | h
      · cases h
      · split at h
        · cases h
        · obtain ⟨ended, rest⟩ := closeClient_resizePty_source s id cols rows h
          exact ⟨ended, id, .inl rfl, rest⟩
  | connected id =>
    simp only [step] at resized
    split at resized <;> (try split at resized) <;> simp at resized
  | closed id =>
    right
    simp only [step] at resized
    split at resized
    · cases resized
    · obtain ⟨ended, rest⟩ := closeClient_resizePty_source s id cols rows resized
      exact ⟨ended, id, .inr rfl, rest⟩
  | ptyOut chunk =>
    rw [step_ptyOut_effects] at resized
    dsimp only at resized
    rcases List.mem_append.mp resized with h | h
    · split at h <;> simp at h
    · obtain ⟨_, _, he⟩ := broadcast_sends _ _ _ _ h
      cases he
  | childExited o =>
    replace resized := step_childExited_sub s o resized
    rcases List.mem_cons.mp resized with h | h
    · cases h
    · exact absurd h (conclude_no_resize s _ _ cols rows)
  | stopped o => exact absurd (step_stopped_sub s o resized) (conclude_no_resize s _ _ cols rows)
  | signal n =>
    replace resized := step_signal_sub s n resized
    rcases List.mem_cons.mp resized with h | h
    · cases h
    · exact absurd h (conclude_no_resize s _ _ cols rows)
  | tick now =>
    simp only [step] at resized
    split at resized <;> simp at resized
  | checkpointFailed
  | checkpointSaved _
  | checkpointLate =>
    obtain ⟨-, _, -, -, h⟩ := step_saves_sends s _ (by simp) _ resized
    cases h
  | observed o => simp [step] at resized
  | notified d => simp [step] at resized

theorem step_resizes_sized (s : State) (ev : Event) (cols rows : UInt32)
    (resized : Effect.resizePty cols rows ∈ (step s ev).2) :
    0 < cols ∧
      0 < rows ∧
      ((∃ id c,
          s.client? id = some c ∧
            ∃ m,
              ev = .msg id m ∧
                ∃ mode width height,
                  (m = .attach mode width height ∨
                      m = .resize width height ∨ m = .typed ∧ width = c.cols ∧ height = c.rows) ∧
                    width ≠ 0 ∧
                    height ≠ 0 ∧
                    cols.toNat = Vt.clampDim width.toNat ∧ rows.toNat = Vt.clampDim height.toNat) ∨
        s.ended = none ∧
          ∃ id,
            (ev = .malformed id ∨ ev = .closed id) ∧
              ∃ o ∈ s.clients,
                o.id ≠ id ∧
                  o.sizes = true ∧
                  cols.toNat = Vt.clampDim o.cols.toNat ∧
                  rows.toNat = Vt.clampDim o.rows.toNat) := by
  have source := step_resizePty_source s ev cols rows resized
  have sized : 0 < cols ∧ 0 < rows := by
    obtain ⟨wc, wr, hcols, hrows⟩ :
      ∃ wc wr : Nat, cols.toNat = Vt.clampDim wc ∧ rows.toNat = Vt.clampDim wr := by
      rcases source with ⟨_, _, _, _, _, _, _, _, _, _, _, hcols, hrows⟩ |
        ⟨-, _, -, _, -, -, -, hcols, hrows⟩
      · exact ⟨_, _, hcols, hrows⟩
      · exact ⟨_, _, hcols, hrows⟩
    have lc := (Vt.clampDim_range wc).1
    have lr := (Vt.clampDim_range wr).1
    constructor <;> rw [UInt32.lt_iff_toNat_lt] <;> simp only [UInt32.toNat_zero] <;> omega
  exact ⟨sized.1, sized.2, source⟩

theorem attached_client_witness :
    (trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24)]).1.client?
        1 =
      some { id := 1, attached := true, cols := 80, rows := 24, seq := 1 } := by
  change
    (step (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1
            (.msg 1 (.attach .writable 80 24))).1.client?
        1 =
      _
  simp only [step, connected_client_witness.1]
  exact onMsg_attach_record _ _ .writable 80 24 connected_client_witness.1 rfl

theorem attached_witness_ground :
    (trace step (State.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 80 24)]).1.scanner =
      .ground := by
  change
    (step (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1
          (.msg 1 (.attach .writable 80 24))).1.scan =
      .ground
  simp only [step, connected_client_witness.1]
  rw [onMsg_scan]
  rfl

theorem attached_output_witness :
    let s :=
      (trace step (State.boot (Vt.Vt.init 1 1) [] [])
          [.connected 1, .msg 1 (.attach .writable 80 24)]).1
    (∃ c ∈ s.peers, c.attached = true ∧ c.joined = false) ∧
      (Mediation.feed s.terminal s.scanner [0x41]).visible = [0x41] := by
  intro s
  have attached :
    s.client? 1 =
      some
        { ({ id := 1 } : Peer) with
          attached := true, mode := .writable,
          seq := (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1.nextSeq,
          cols := 80, rows := 24 } := by
    change
      (step (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1
              (.msg 1 (.attach .writable 80 24))).1.client?
          1 =
        _
    simp only [step, connected_client_witness.1]
    exact onMsg_attach_record _ _ .writable 80 24 connected_client_witness.1 rfl
  refine ⟨⟨_, client?_mem attached, rfl, rfl⟩, ?_⟩
  have hscan : s.scanner = .ground := attached_witness_ground
  rw [hscan]
  simp [Mediation.feed, Mediation.Scan.advance, Mediation.Scan.resumed, Mediation.Scan.step,
    Mediation.Scan.folds, Mediation.Scan.stepLow, Mediation.groundStep, Mediation.ESC]

theorem attached_alone :
    ∃ c,
      (trace step (State.boot (Vt.Vt.init 1 1) [] [])
              [.connected 1, .msg 1 (.attach .writable 80 24)]).1.peers =
          [c] ∧
        c.attached = true ∧ c.joined = false := by
  have roster :
    ((trace step (State.boot (Vt.Vt.init 1 1) [] [])
            [.connected 1, .msg 1 (.attach .writable 80 24)]).1.peers.map
        fun c => (c.id, c.attached, c.joined)) =
      [(1, true, false)] := by
    decide +kernel
  generalize
    (trace step (State.boot (Vt.Vt.init 1 1) [] [])
        [.connected 1, .msg 1 (.attach .writable 80 24)]).1.peers =
    peers at roster ⊢
  cases peers with
  | nil => simp at roster
  | cons c rest =>
    cases rest with
    | nil =>
      simp at roster
      exact ⟨c, rfl, roster.2.1, roster.2.2⟩
    | cons _ _ => simp at roster

theorem askOf_signal (killed : Bool) : (Stop.askOf killed).signal = if killed then 9 else 1 := by
  cases killed <;> rfl

theorem pollTimeout_eq (now : Nat) (deadlines : List Nat) :
    pollTimeout now deadlines =
      (deadlines.min?.map fun due => Int32.ofNat (min (due - now) 2147483647)).getD (-1) := rfl

theorem run_ask_running {R W : Type} (start : W → R) (o : Offloop R W) (w : W)
    (h : o.running.isSome = true) :
    Offloop.run Offloop.ask start o w = { o with waiting := some w } := by
  simp [Offloop.run, Offloop.ask, h]

theorem foldl_ask_running {R W : Type} (start : W → R) (o : Offloop R W)
    (h : o.running.isSome = true) (ws : List W) :
    (ws.foldl (Offloop.run Offloop.ask start) o).running = o.running ∧
      (ws.foldl (Offloop.run Offloop.ask start) o).waiting =
        ws.getLast?.orElse fun _ => o.waiting := by
  induction ws generalizing o with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [run_ask_running start o w h]
    have rest := ih { o with waiting := some w } h
    refine ⟨rest.1, ?_⟩
    rw [rest.2]
    cases ws with
    | nil => simp
    | cons x xs => simp [List.getLast?_cons]

theorem offloop_coalesces {R W : Type} (start : W → R) (ws : List W) :
    (ws.foldl (Offloop.run Offloop.ask start) {}).running = ws.head?.map start ∧
      (ws.foldl (Offloop.run Offloop.ask start) {}).waiting =
        if ws.length ≤ 1 then none else ws.getLast? := by
  cases ws with
  | nil => simp
  | cons w ws =>
    simp only [List.foldl_cons]
    have first : Offloop.run Offloop.ask start {} w = { running := some (start w) } := by
      simp [Offloop.run, Offloop.ask]
    rw [first]
    have rest := foldl_ask_running start { running := some (start w) } rfl ws
    refine ⟨by simpa using rest.1, ?_⟩
    rw [rest.2]
    cases ws with
    | nil => simp
    | cons x xs => simp [List.getLast?_cons]

theorem onMsg_unsaved_kept (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.lastCkptMs = s.lastCkptMs ∧
      (Effect.checkpoint ∉ (onMsg s c m).2 → s.dirty = true → (onMsg s c m).1.dirty = true) := by
  cases m
  case detachAll =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨rfl, fun _ d => d⟩
    · refine ⟨rfl, fun kept dirty => ?_⟩
      cases saves : s.detachSaves
      · simp [dirty]
      · simp [saves] at kept
  all_goals
    unfold onMsg freshen
    grind

theorem onMsg_vt_changed_dirty (s : State) (c : Peer) (m : Msg) (h : (onMsg s c m).1.vt ≠ s.vt) :
    (onMsg s c m).1.dirty = true := by
  unfold onMsg detachEvery freshen at *
  grind

theorem step_changed_dirty (s : State) (ev : Event)
    (h : (step s ev).1.vt ≠ s.vt ∨ (step s ev).1.fields ≠ s.fields) :
    (step s ev).1.dirty = true := by
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc] at h
    | some c =>
      rw [step_msg_some hc] at h ⊢
      rcases h with h | h
      · exact onMsg_vt_changed_dirty s c m h
      · exact onMsg_labels_changed_dirty s c m h
  | malformed id =>
    cases hc : s.client? id with
    | none =>
      rw [step_malformed_none s id hc] at h
      simp at h
    | some c =>
      rw [step_malformed s id c hc] at h ⊢
      rcases h with h | h
      · exact closeClient_vt_changed_dirty s id h
      · exact absurd (closeClient_labels s id) h
  | ptyOut chunk => rfl
  | checkpointFailed => rfl
  | observed o => simp [step] at h
  | notified d => simp [step] at h
  | checkpointSaved w => simp [step] at h
  | checkpointLate => simp [step] at h
  | connected id =>
    simp only [step] at h ⊢
    split at h <;> (try split at h) <;> simp_all
  | closed id =>
    rcases h with h | h
    · exact closeClient_vt_changed_dirty s id h
    · exact absurd (closeClient_labels s id) h
  | childExited o =>
    simp only [step, conclude] at h
    simp at h
  | stopped o =>
    simp only [step, conclude] at h
    simp at h
  | signal n =>
    simp only [step, conclude] at h
    simp at h
  | tick now =>
    simp only [step] at h
    split at h <;> simp [State.ticked] at h

theorem step_unsaved_kept (s : State) (ev : Event) (unended : s.ended = none)
    (h : Effect.checkpoint ∉ (step s ev).2) :
    (step s ev).1.lastCkptMs = s.lastCkptMs ∧ (s.dirty = true → (step s ev).1.dirty = true) := by
  cases ev with
  | msg i m =>
    cases hc : s.client? i with
    | none => simp [step, hc]
    | some c =>
      rw [step_msg_some hc] at h ⊢
      exact ⟨(onMsg_unsaved_kept s c m).1, (onMsg_unsaved_kept s c m).2 h⟩
  | malformed i =>
    cases hc : s.client? i with
    | none =>
      rw [step_malformed_none s i hc]
      exact ⟨rfl, fun d => d⟩
    | some c =>
      rw [step_malformed_unended s i c hc unended] at h ⊢
      exact closeClient_unsaved_kept s i fun m => h (List.mem_cons_of_mem _ m)
  | ptyOut chunk => exact ⟨rfl, fun _ => rfl⟩
  | checkpointFailed => exact ⟨rfl, fun _ => rfl⟩
  | observed o => exact ⟨rfl, fun d => d⟩
  | notified d => exact ⟨rfl, fun d => d⟩
  | checkpointSaved w => exact ⟨rfl, fun d => d⟩
  | checkpointLate => exact ⟨rfl, fun d => d⟩
  | connected i =>
    simp only [step]
    split <;> (try split) <;> exact ⟨rfl, fun d => d⟩
  | childExited o => exact ⟨rfl, fun d => d⟩
  | stopped o => exact ⟨rfl, fun d => d⟩
  | signal n => exact ⟨rfl, fun d => d⟩
  | tick now =>
    simp only [step] at h ⊢
    split <;> simp_all [State.ticked]
  | closed
    i =>
    simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    exact closeClient_unsaved_kept s i h

theorem step_lastCkptMs (s : State) (ev : Event) :
    (step s ev).1.lastCkptMs = s.lastCkptMs ∨
      ∃ now, ev = .tick now ∧ (step s ev).1.lastCkptMs = now := by
  cases ev with
  | msg i m =>
    left
    cases hc : s.client? i with
    | none => simp [step, hc]
    | some c =>
      rw [step_msg_some hc]
      exact (onMsg_unsaved_kept s c m).1
  | malformed i =>
    left
    cases hc : s.client? i with
    | none => rw [step_malformed_none s i hc]
    | some c =>
      rw [step_malformed s i c hc]
      exact closeClient_lastCkptMs s i
  | tick now =>
    simp only [step]
    split
    · exact .inr ⟨now, rfl, rfl⟩
    · exact .inl rfl
  | connected i =>
    left
    simp only [step]
    split <;> (try split) <;> rfl
  | closed i =>
    left
    exact closeClient_lastCkptMs s i
  | ptyOut chunk => exact .inl rfl
  | childExited o => exact .inl rfl
  | stopped o => exact .inl rfl
  | signal n => exact .inl rfl
  | checkpointFailed => exact .inl rfl
  | observed o => exact .inl rfl
  | notified d => exact .inl rfl
  | checkpointSaved w => exact .inl rfl
  | checkpointLate => exact .inl rfl

theorem trace_lastCkptMs_le (s : State) (evs : List Event) :
    (trace step s evs).1.lastCkptMs ≤ max s.lastCkptMs (clock evs) := by
  induction evs generalizing s with
  | nil => exact Nat.le_max_left _ _
  | cons ev evs ih =>
    have next := ih (step s ev).1
    simp only [trace]
    have tail : clock evs ≤ clock (ev :: evs) := by cases ev <;> simp [clock, Nat.le_max_right]
    rcases step_lastCkptMs s ev with kept | ⟨now, rfl, moved⟩
    · rw [kept] at next
      omega
    · rw [moved] at next
      simp only [clock] at tail ⊢
      omega

theorem boot_lastCkptMs_le (vt : Vt.Vt) (labels metaKv : List (String × String))
    (evs : List Event) :
    (trace step (State.boot vt labels metaKv) evs).1.lastCkptMs ≤ clock evs := by
  have := trace_lastCkptMs_le (State.boot vt labels metaKv) evs
  simpa [State.boot] using this

theorem trace_unsaved_kept (s : State) (evs : List Event) (unended : s.ended = none)
    (quiet : Trace.unended evs = true) (h : Effect.checkpoint ∉ (trace step s evs).2) :
    (trace step s evs).1.lastCkptMs = s.lastCkptMs ∧
      (s.dirty = true → (trace step s evs).1.dirty = true) := by
  induction evs generalizing s with
  | nil => exact ⟨rfl, id⟩
  | cons ev evs ih =>
    simp only [Trace.unended, List.all_cons, Bool.and_eq_true] at quiet
    simp only [trace, List.mem_append, not_or] at h ⊢
    obtain ⟨first, rest⟩ := h
    obtain ⟨clock, mark⟩ := step_unsaved_kept s ev unended first
    obtain ⟨clock', mark'⟩ := ih (step s ev).1 (step_unended s ev unended quiet.1) quiet.2 rest
    exact ⟨clock'.trans clock, fun dirty => mark' (mark dirty)⟩

theorem unsaved_due (s : State) (ev : Event) (post : List Event) {t : Nat}
    (clocked : s.lastCkptMs ≤ t) (unended : s.ended = none)
    (quiet : Trace.unended (ev :: post) = true)
    (changed : (step s ev).1.vt ≠ s.vt ∨ (step s ev).1.fields ≠ s.fields)
    (unsaved : Effect.checkpoint ∉ (trace step s (ev :: post)).2) :
    ∃ due,
      due ≤ t + ckptIntervalMs ∧
        (∃ wake, (trace step s (ev :: post)).1.nextTick = some wake ∧ wake ≤ due) ∧
        ∀ now,
          due ≤ now → Effect.checkpoint ∈ (step (trace step s (ev :: post)).1 (.tick now)).2 := by
  obtain ⟨kept, -⟩ := trace_unsaved_kept s (ev :: post) unended quiet unsaved
  have last : (trace step s (ev :: post)).1.ended = none :=
    trace_unended_from s unended (ev :: post) (List.all_eq_true.mp quiet)
  simp only [Trace.unended, List.all_cons, Bool.and_eq_true] at quiet
  simp only [trace, List.mem_append, not_or] at unsaved kept last ⊢
  have marked :=
    (trace_unsaved_kept (step s ev).1 post (step_unended s ev unended quiet.1) quiet.2 unsaved.2).2
      (step_changed_dirty s ev changed)
  refine
    ⟨(trace step (step s ev).1 post).1.lastCkptMs + ckptIntervalMs, by omega,
      ⟨_, nextTick_save _ marked, Nat.le_refl _⟩, fun now due => ?_⟩
  rw [(step_tick_checkpoint _ now last
        (by
          simp [marked]; omega)).1]
  exact List.mem_singleton.mpr rfl

theorem failed_due (s : State) (post : List Event) {t : Nat} (clocked : s.lastCkptMs ≤ t)
    (unended : s.ended = none) (quiet : Trace.unended (.checkpointFailed :: post) = true)
    (unsaved : Effect.checkpoint ∉ (trace step s (.checkpointFailed :: post)).2) :
    ∃ due,
      due ≤ t + ckptIntervalMs ∧
        (∃ wake, (trace step s (.checkpointFailed :: post)).1.nextTick = some wake ∧ wake ≤ due) ∧
        ∀ now,
          due ≤ now →
            Effect.checkpoint ∈
              (step (trace step s (.checkpointFailed :: post)).1 (.tick now)).2 := by
  obtain ⟨kept, -⟩ := trace_unsaved_kept s (.checkpointFailed :: post) unended quiet unsaved
  have last : (trace step s (.checkpointFailed :: post)).1.ended = none :=
    trace_unended_from s unended _ (List.all_eq_true.mp quiet)
  simp only [Trace.unended, List.all_cons, Bool.and_eq_true] at quiet
  simp only [trace, List.mem_append, not_or] at unsaved kept last ⊢
  have marked :=
    (trace_unsaved_kept (step s .checkpointFailed).1 post unended quiet.2 unsaved.2).2 rfl
  refine
    ⟨(trace step (step s .checkpointFailed).1 post).1.lastCkptMs + ckptIntervalMs, by omega,
      ⟨_, nextTick_save _ marked, Nat.le_refl _⟩, fun now due => ?_⟩
  rw [(step_tick_checkpoint _ now last
        (by
          simp [marked]; omega)).1]
  exact List.mem_singleton.mpr rfl

theorem boot_due (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (quiet : Trace.unended evs = true)
    (unsaved : Effect.checkpoint ∉ (trace step (State.boot vt labels metaKv) evs).2) :
    ∃ due,
      due ≤ ckptIntervalMs ∧
        (∃ wake,
          (trace step (State.boot vt labels metaKv) evs).1.nextTick = some wake ∧ wake ≤ due) ∧
        ∀ now,
          due ≤ now →
            Effect.checkpoint ∈
              (step (trace step (State.boot vt labels metaKv) evs).1 (.tick now)).2 := by
  obtain ⟨kept, mark⟩ := trace_unsaved_kept (State.boot vt labels metaKv) evs rfl quiet unsaved
  have marked := mark rfl
  have clock : (trace step (State.boot vt labels metaKv) evs).1.lastCkptMs = 0 := kept
  have last := trace_unended vt labels metaKv evs (List.all_eq_true.mp quiet)
  refine ⟨ckptIntervalMs, Nat.le_refl _, ⟨_, nextTick_save _ marked, by omega⟩, fun now due => ?_⟩
  rw [(step_tick_checkpoint _ now last
        (by
          simp [marked]; omega)).1]
  exact List.mem_singleton.mpr rfl

theorem feed_bel_asks (v : Terminal.Vt.Vt) :
    (Terminal.Mediation.feed v .ground [0x07]).asks = true :=
  Terminal.Mediation.feed_bell v [] [] (by simp)

theorem step_ptyOut_asking (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.seen.asks =
      (!seenBy s.peers &&
        ((Terminal.Mediation.feed s.terminal s.scanner chunk).asks || s.seen.asks)) := by
  simp only [step, State.seen, seenBy, State.peers, State.terminal, State.scanner]
  cases s.clients.any (·.attached) <;> simp [Bool.or_comm]

theorem resizeOwned_asking (s : State) (c : Peer) :
    (resizeOwned s c).1.asking = s.asking ∧ (resizeOwned s c).1.notice = s.notice := by
  unfold resizeOwned resize
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem onMsg_asking_kept (s : State) (c : Peer) (m : Msg) (h : ¬m.Looks) :
    (onMsg s c m).1.asking = s.asking ∧ (onMsg s c m).1.notice = s.notice := by
  cases m
  all_goals simp only [Msg.Looks, not_true_eq_false] at h
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem onMsg_asking (s : State) (c : Peer) (m : Msg) :
    ((onMsg s c m).1.asking = s.asking ∧ (onMsg s c m).1.notice = s.notice) ∨
      ((onMsg s c m).1.asking = false ∧ (onMsg s c m).1.notice = none) := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem onMsg_asking_le (s : State) (c : Peer) (m : Msg) (h : (onMsg s c m).1.asking = true) :
    s.asking = true := by
  rcases onMsg_asking s c m with ⟨ha, -⟩ | ⟨ha, -⟩
  · rwa [ha] at h
  · rw [ha] at h
    exact absurd h (by decide)

theorem onMsg_notice_le (s : State) (c : Peer) (m : Msg) (text : List UInt8)
    (h : (onMsg s c m).1.notice = some text) : s.notice = some text := by
  rcases onMsg_asking s c m with ⟨-, hn⟩ | ⟨-, hn⟩
  · rwa [hn] at h
  · rw [hn] at h
    cases h

theorem feedMsgs_asking_le (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : (feedMsgs id msgs acc).1.asking = true) : acc.1.asking = true :=
  feedMsgs_induct id msgs acc (P := fun r => r.1.asking = true → acc.1.asking = true)
    (fun current c m _ _ _ _ hs hr => hs (onMsg_asking_le current.1 c m hr)) (fun h => h) h

theorem feedMsgs_notice_le (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (text : List UInt8) (h : (feedMsgs id msgs acc).1.notice = some text) :
    acc.1.notice = some text :=
  feedMsgs_induct id msgs acc (P := fun r => r.1.notice = some text → acc.1.notice = some text)
    (fun current c m _ _ _ _ hs hr => hs (onMsg_notice_le current.1 c m text hr)) (fun h => h) h

theorem step_asking_raised (s : State) (ev : Event) (h : (step s ev).1.seen.asks = true) :
    s.seen.asks = true ∨ ∃ chunk, ev = .ptyOut chunk := by
  simp only [State.seen] at h ⊢
  cases ev with
  | msg id m =>
    left
    rw [step_msg] at h
    exact feedMsgs_asking_le id _ _ h
  | malformed id =>
    left
    cases hc : s.client? id with
    | none => rwa [step_malformed_none s id hc] at h
    | some c =>
      rw [step_malformed s id c hc] at h
      exact (closeClient_heard s id).1.symm.trans h
  | ptyOut chunk => exact .inr ⟨chunk, rfl⟩
  | closed id =>
    left
    exact (closeClient_heard s id).1.symm.trans h
  | connected id =>
    left
    revert h
    unfold step
    dsimp only
    split <;> (try split) <;> exact fun h => h
  | childExited o => exact .inl h
  | stopped o => exact .inl h
  | signal n => exact .inl h
  | tick now =>
    left
    revert h
    unfold step
    dsimp only
    split <;> exact fun h => h
  | observed o => exact .inl h
  | notified d => exact .inl h
  | checkpointFailed => exact .inl h
  | checkpointSaved w => exact .inl h
  | checkpointLate => exact .inl h

theorem feedMsgs_asking (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (none : ∀ m ∈ msgs, ¬m.Looks) : (feedMsgs id msgs acc).1.asking = acc.1.asking := by
  exact
    feedMsgs_induct id msgs acc (P := fun r => r.1.asking = acc.1.asking)
      (fun current c m hm _ _ _ hs => (onMsg_asking_kept current.1 c m (none m hm)).1.trans hs) rfl

theorem step_asking_cleared (s : State) (ev : Event) (was : s.seen.asks = true)
    (cleared : (step s ev).1.seen.asks = false) :
    (∃ chunk, ev = .ptyOut chunk) ∨ ∃ id m c, ev = .msg id m ∧ s.client? id = some c ∧ m.Looks := by
  simp only [State.seen] at was cleared
  have kept : (step s ev).1.asking = s.asking → False := fun h => by simp_all
  cases ev with
  | ptyOut chunk => exact .inl ⟨chunk, rfl⟩
  | msg id m =>
    right
    cases hc : s.client? id with
    | none => exact absurd (by simp [step, hc]) kept
    | some c =>
      refine ⟨id, m, c, rfl, hc, ?_⟩
      apply Classical.byContradiction
      intro hnone
      apply kept
      simp only [step, hc]
      exact (onMsg_asking_kept s c m hnone).1
  | malformed id =>
    refine absurd ?_ kept
    cases hc : s.client? id with
    | none => rw [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      exact (closeClient_heard s id).1
  | closed id =>
    refine absurd ?_ kept
    exact (closeClient_heard s id).1
  | connected id =>
    refine absurd ?_ kept
    dsimp only [step]
    split <;> (try split) <;> rfl
  | childExited o => exact absurd rfl kept
  | stopped o => exact absurd rfl kept
  | signal n => exact absurd rfl kept
  | tick now =>
    refine absurd ?_ kept
    dsimp only [step]
    split <;> rfl
  | observed o => exact absurd rfl kept
  | notified d => exact absurd rfl kept
  | checkpointFailed => exact absurd rfl kept
  | checkpointSaved w => exact absurd rfl kept
  | checkpointLate => exact absurd rfl kept

theorem step_notice_le (s : State) (ev : Event) (hs : s.scan.Bounded)
    (hn : ∀ text, s.notice = some text → text.length ≤ Terminal.Mediation.oscCap) :
    ∀ text, (step s ev).1.notice = some text → text.length ≤ Terminal.Mediation.oscCap := by
  cases ev with
  | msg id m =>
    intro text h
    rw [step_msg] at h
    exact hn text (feedMsgs_notice_le id _ _ text h)
  | malformed id =>
    cases hc : s.client? id with
    | none =>
      rw [step_malformed_none s id hc]
      exact hn
    | some c =>
      rw [step_malformed s id c hc]
      exact fun text h => hn text ((closeClient_heard s id).2.1.symm.trans h)
  | ptyOut chunk =>
    intro text h
    simp only [step] at h
    split at h
    · simp at h
    · cases hr : (Terminal.Mediation.feed s.vt s.scan chunk).notice with
      | some t =>
        rw [hr, Option.some_or] at h
        cases h
        exact Terminal.Mediation.feed_notice_le s.vt s.scan chunk hs _ hr
      | none =>
        rw [hr, Option.none_or] at h
        exact hn text h
  | closed id => exact fun text h => hn text ((closeClient_heard s id).2.1.symm.trans h)
  | connected id =>
    dsimp only [step]
    split <;> (try split) <;> exact hn
  | childExited o => exact hn
  | stopped o => exact hn
  | signal n => exact hn
  | tick now =>
    dsimp only [step]
    split <;> exact hn
  | observed o => exact hn
  | notified d => exact hn
  | checkpointFailed => exact hn
  | checkpointSaved w => exact hn
  | checkpointLate => exact hn

theorem feed_mark_runs (v : Terminal.Vt.Vt) :
    (Terminal.Mediation.feed v .ground [0x1B, 0x5D, 0x31, 0x33, 0x33, 0x3B, 0x43, 0x07]).marks =
      [.runs {}] :=
  Terminal.Mediation.feed_osc_mark v [0x31, 0x33, 0x33, 0x3B, 0x43]
    (by
      unfold Terminal.Mediation.Plain; decide)
    (by decide) [0x07] (.inl rfl)

theorem hearMark_hear (c : Commands) (m : Terminal.Mediation.Mark) :
    hearMark (c.running, c.finished) m = ((c.hear m).running, (c.hear m).finished) := by
  cases m with
  | finished status => cases h : c.running <;> simp [hearMark, Commands.hear, h]
  | _ => rfl

theorem foldl_hearMark (marks : List Terminal.Mediation.Mark) (c : Commands) :
    marks.foldl hearMark (c.running, c.finished) =
      ((marks.foldl Commands.hear c).running, (marks.foldl Commands.hear c).finished) := by
  induction marks generalizing c with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, hearMark_hear, ih]

theorem step_ptyOut_commands (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.commands.running =
        ((Terminal.Mediation.feed s.terminal s.scanner chunk).marks.foldl Commands.hear
            s.commands).running ∧
      (step s (.ptyOut chunk)).1.commands.finished =
        if seenBy s.peers then none
        else
          ((Terminal.Mediation.feed s.terminal s.scanner chunk).marks.foldl Commands.hear
              s.commands).finished := by
  have h := foldl_hearMark (Terminal.Mediation.feed s.vt s.scan chunk).marks s.commands
  simp only [State.commands] at h
  constructor
  · simp only [step, State.commands, State.terminal, State.scanner, h]
  · simp only [step, State.commands, seenBy, State.peers, State.terminal, State.scanner, h]
    rfl

theorem resizeOwned_commands (s : State) (c : Peer) :
    (resizeOwned s c).1.running = s.running ∧ (resizeOwned s c).1.finished = s.finished := by
  unfold resizeOwned resize
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem onMsg_commands_kept (s : State) (c : Peer) (m : Msg) (h : ¬m.Looks) :
    (onMsg s c m).1.running = s.running ∧ (onMsg s c m).1.finished = s.finished := by
  cases m
  all_goals simp only [Msg.Looks, not_true_eq_false] at h
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem onMsg_commands (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.running = s.running ∧
      ((onMsg s c m).1.finished = s.finished ∨ (onMsg s c m).1.finished = none) := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem feedMsgs_commands (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan)) :
    (feedMsgs id msgs acc).1.running = acc.1.running ∧
      ((feedMsgs id msgs acc).1.finished = acc.1.finished ∨
        (feedMsgs id msgs acc).1.finished = none) :=
  feedMsgs_induct id msgs acc (P := fun r =>
    r.1.running = acc.1.running ∧ (r.1.finished = acc.1.finished ∨ r.1.finished = none))
    (fun current c m _ _ _ _ hs => by
      obtain ⟨hr, hf⟩ := onMsg_commands current.1 c m
      refine ⟨hr.trans hs.1, ?_⟩
      rcases hf with hf | hf
      · rw [hf]
        exact hs.2
      · exact .inr hf)
    ⟨rfl, .inl rfl⟩

theorem feedMsgs_finished (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (none : ∀ m ∈ msgs, ¬m.Looks) : (feedMsgs id msgs acc).1.finished = acc.1.finished :=
  feedMsgs_induct id msgs acc (P := fun r => r.1.finished = acc.1.finished)
    (fun current c m hm _ _ _ hs => (onMsg_commands_kept current.1 c m (none m hm)).2.trans hs) rfl

theorem step_running_kept (s : State) (ev : Event) (h : ∀ chunk, ev ≠ .ptyOut chunk) :
    (step s ev).1.commands.running = s.commands.running := by
  simp only [State.commands]
  cases ev with
  | msg id m =>
    rw [step_msg]
    exact (feedMsgs_commands id _ _).1
  | malformed id =>
    cases hc : s.client? id with
    | none => rw [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      exact (closeClient_heard s id).2.2.1
  | ptyOut chunk => exact absurd rfl (h chunk)
  | closed id => exact (closeClient_heard s id).2.2.1
  | connected id =>
    dsimp only [step]
    split <;> (try split) <;> rfl
  | childExited o => rfl
  | stopped o => rfl
  | signal n => rfl
  | tick now =>
    dsimp only [step]
    split <;> rfl
  | observed o => rfl
  | notified d => rfl
  | checkpointFailed => rfl
  | checkpointSaved w => rfl
  | checkpointLate => rfl

theorem step_finished_changed (s : State) (ev : Event)
    (changed : (step s ev).1.commands.finished ≠ s.commands.finished) :
    (∃ chunk, ev = .ptyOut chunk) ∨
      (step s ev).1.commands.finished = none ∧
        ∃ id m c, ev = .msg id m ∧ s.client? id = some c ∧ m.Looks := by
  simp only [State.commands] at changed ⊢
  cases ev with
  | ptyOut chunk => exact .inl ⟨chunk, rfl⟩
  | msg id m =>
    right
    cases hc : s.client? id with
    | none => exact absurd (by simp [step, hc]) changed
    | some c =>
      simp only [step, hc] at changed ⊢
      refine ⟨?_, id, m, c, rfl, hc, ?_⟩
      · rcases (onMsg_commands s c m).2 with hf | hf
        · exact absurd hf changed
        · exact hf
      · apply Classical.byContradiction
        intro hnone
        exact changed (onMsg_commands_kept s c m hnone).2
  | malformed id =>
    refine absurd ?_ changed
    cases hc : s.client? id with
    | none => rw [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      exact (closeClient_heard s id).2.2.2
  | closed id =>
    refine absurd ?_ changed
    exact (closeClient_heard s id).2.2.2
  | connected id =>
    refine absurd ?_ changed
    dsimp only [step]
    split <;> (try split) <;> rfl
  | childExited o => exact absurd rfl changed
  | stopped o => exact absurd rfl changed
  | signal n => exact absurd rfl changed
  | tick now =>
    refine absurd ?_ changed
    dsimp only [step]
    split <;> rfl
  | observed o => exact absurd rfl changed
  | notified d => exact absurd rfl changed
  | checkpointFailed => exact absurd rfl changed
  | checkpointSaved w => exact absurd rfl changed
  | checkpointLate => exact absurd rfl changed

theorem foldl_hearMark_le (marks : List Terminal.Mediation.Mark)
    (heard : Option Terminal.Mediation.Cmdline × Option Finished)
    (hm : ∀ c, .runs c ∈ marks → c.bytes.length ≤ Terminal.Mediation.oscCap)
    (hr : ∀ c, heard.1 = some c → c.bytes.length ≤ Terminal.Mediation.oscCap)
    (hf : ∀ f, heard.2 = some f → f.cmdline.bytes.length ≤ Terminal.Mediation.oscCap) :
    (∀ c, (marks.foldl hearMark heard).1 = some c → c.bytes.length ≤ Terminal.Mediation.oscCap) ∧
      ∀ f,
        (marks.foldl hearMark heard).2 = some f →
          f.cmdline.bytes.length ≤ Terminal.Mediation.oscCap := by
  induction marks generalizing heard with
  | nil => exact ⟨hr, hf⟩
  | cons m ms ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun c hc => hm c (List.mem_cons_of_mem m hc))
    · cases m with
      | prompt => simp [hearMark]
      | input => exact hr
      | runs cmdline =>
        intro c hc
        simp only [hearMark, Option.some.injEq] at hc
        subst hc
        exact hm cmdline List.mem_cons_self
      | finished status =>
        intro c hc
        cases h : heard.1 with
        | none =>
          simp only [hearMark, h] at hc;
          exact
            hr c
              (by
                rw [h]; exact hc)
        | some d => simp [hearMark, h] at hc
    · cases m with
      | prompt => exact hf
      | input => exact hf
      | runs cmdline => simp [hearMark]
      | finished status =>
        intro f hfin
        cases h : heard.1 with
        | none =>
          simp only [hearMark, h] at hfin; exact hf f hfin
        | some d =>
          simp only [hearMark, h, Option.some.injEq] at hfin
          subst hfin
          exact hr d h

theorem step_cmdline_le (s : State) (ev : Event) (hs : s.scan.Bounded)
    (hr : ∀ c, s.running = some c → c.bytes.length ≤ Terminal.Mediation.oscCap)
    (hf : ∀ f, s.finished = some f → f.cmdline.bytes.length ≤ Terminal.Mediation.oscCap) :
    (∀ c, (step s ev).1.running = some c → c.bytes.length ≤ Terminal.Mediation.oscCap) ∧
      ∀ f,
        (step s ev).1.finished = some f → f.cmdline.bytes.length ≤ Terminal.Mediation.oscCap := by
  by_cases hout : ∃ chunk, ev = .ptyOut chunk
  · obtain ⟨chunk, rfl⟩ := hout
    have bounded :=
      foldl_hearMark_le (Terminal.Mediation.feed s.vt s.scan chunk).marks (s.running, s.finished)
        (fun c hc => Terminal.Mediation.feed_cmdline_le s.vt s.scan chunk hs c hc) hr hf
    refine ⟨fun c hc => bounded.1 c hc, fun f hfin => ?_⟩
    simp only [step] at hfin
    split at hfin
    · cases hfin
    · exact bounded.2 f hfin
  · have kept := step_running_kept s ev fun chunk he => hout ⟨chunk, he⟩
    simp only [State.commands] at kept
    refine ⟨fun c hc => hr c (kept ▸ hc), fun f hfin => ?_⟩
    by_cases same : (step s ev).1.finished = s.finished
    · exact hf f (same ▸ hfin)
    · rcases step_finished_changed s ev (by simpa [State.commands] using same) with hev | ⟨hnone, -⟩
      · exact absurd hev hout
      · simp only [State.commands] at hnone
        rw [hnone] at hfin
        cases hfin

theorem windowTitle_resize (v : Vt.Vt) (cols rows : Nat) :
    (v.resize cols rows).windowTitle = v.windowTitle := by
  unfold Vt.Vt.resize
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem owned_setClient (s : State) (c : Peer) : (s.setClient c).owned = s.owned := rfl

theorem onMsg_title (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.vt.windowTitle = s.vt.windowTitle :=
  onMsg_vt_preserves (P := fun vt => vt.windowTitle = s.vt.windowTitle)
    (fun v cols rows h => (windowTitle_resize v cols rows).trans h) m rfl

theorem onMsg_observed (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.observed = s.observed := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem onMsg_progress (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.progress = s.progress := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem resizeOwned_owned (s : State) (c : Peer) : (resizeOwned s c).1.owned = s.owned := by
  unfold resizeOwned resize
  repeat' split
  all_goals
    first
    | rfl
    | simp only [State.owned, State.commands, windowTitle_resize]

theorem onMsg_notified (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.ready = s.ready ∧ (onMsg s c m).1.status = s.status := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

theorem onMsg_owned_kept (s : State) (c : Peer) (m : Msg) (h : ¬m.Looks) :
    (onMsg s c m).1.owned = s.owned := by
  obtain ⟨ha, hn⟩ := onMsg_asking_kept s c m h
  obtain ⟨hr, hf⟩ := onMsg_commands_kept s c m h
  simp only [State.owned, State.commands, ha, hn, hr, hf, onMsg_title, onMsg_observed,
    (onMsg_notified s c m).1, (onMsg_notified s c m).2, onMsg_progress]

theorem onMsg_owned (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.owned = s.owned ∨ ((onMsg s c m).1.owned = s.owned.look ∧ m.Looks) := by
  by_cases hl : m.Looks
  · cases m <;> simp only [Msg.Looks] at hl
    · by_cases ha : c.attached = true
      · left
        unfold onMsg freshen
        simp only [ha, ↓reduceIte]
      · right
        refine ⟨?_, trivial⟩
        unfold onMsg freshen
        simp only [ha, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · exact (resizeOwned_owned _ _).trans rfl
    · by_cases ha : c.attached = true
      · left
        unfold onMsg
        simp only [ha, ↓reduceIte]
      · right
        rw [onMsg_screen s c (by simpa using ha)]
        exact ⟨rfl, trivial⟩
  · exact .inl (onMsg_owned_kept s c m hl)

theorem Owned.look_look (o : Owned) : o.look.look = o.look := rfl

theorem closeClient_owned (s : State) (id : Nat) : (closeClient s id).1.owned = s.owned := by
  obtain ⟨vt, dirty, e⟩ := closeClient_fst s id
  have title : vt.windowTitle = s.vt.windowTitle := by
    have v := closeClient_vt s id
    rw [e] at v
    rcases v with v | ⟨-, cols, rows, v, -⟩
    · rw [show vt = s.vt from v]
    · rw [show vt = s.vt.resize cols rows from v, windowTitle_resize]
  rw [e]
  unfold State.owned
  rw [title]
  rfl

theorem step_msg_owned (s : State) (id : Nat) (m : Msg) :
    (step s (.msg id m)).1.owned = s.owned ∨
      (step s (.msg id m)).1.owned = s.owned.look ∧ (∃ c, s.client? id = some c) ∧ m.Looks := by
  cases hc : s.client? id with
  | none => exact .inl (by simp [step, hc])
  | some c =>
    simp only [step, hc]
    rcases onMsg_owned s c m with h | ⟨h, hl⟩
    · exact .inl h
    · exact .inr ⟨h, ⟨c, rfl⟩, hl⟩

theorem step_msg_look_owned (s : State) (id : Nat) {m : Msg} {c : Peer} (hc : s.client? id = some c)
    (fresh : c.attached = false) (looks : m.Looks) :
    (step s (.msg id m)).1.owned = s.owned.look := by
  simp only [step, hc]
  cases m <;> simp only [Msg.Looks] at looks
  · unfold onMsg freshen
    simp only [fresh, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · exact (resizeOwned_owned _ _).trans rfl
  · rw [onMsg_screen s c fresh]
    rfl

theorem step_ptyOut_owned (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.owned =
      s.owned.hear (Terminal.Mediation.feed s.terminal s.scanner chunk).vt.windowTitle
        (Terminal.Mediation.feed s.terminal s.scanner chunk).asks
        (Terminal.Mediation.feed s.terminal s.scanner chunk).notice
        (Terminal.Mediation.feed s.terminal s.scanner chunk).progress
        (Terminal.Mediation.feed s.terminal s.scanner chunk).marks (seenBy s.peers) := by
  have h := foldl_hearMark (Terminal.Mediation.feed s.vt s.scan chunk).marks s.commands
  simp only [State.commands] at h
  simp only [step, State.owned, Owned.hear, State.commands, seenBy, State.peers, State.terminal,
    State.scanner, h]
  rfl

theorem step_notified_owned (s : State) (d : List UInt8) :
    (step s (.notified d)).1.owned = s.owned.notify d := rfl

theorem step_observed_owned (s : State) (o : Observation) :
    (step s (.observed o)).1.owned = s.owned.observe o := rfl

theorem step_owned_kept (s : State) (ev : Event) (out : ∀ chunk, ev ≠ .ptyOut chunk)
    (seen : ∀ o, ev ≠ .observed o) (message : ∀ id m, ev ≠ .msg id m)
    (heard : ∀ d, ev ≠ .notified d) : (step s ev).1.owned = s.owned := by
  cases ev with
  | msg id m => exact absurd rfl (message id m)
  | malformed id =>
    cases hc : s.client? id with
    | none => rw [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      exact closeClient_owned s id
  | ptyOut chunk => exact absurd rfl (out chunk)
  | observed o => exact absurd rfl (seen o)
  | notified d => exact absurd rfl (heard d)
  | connected id =>
    unfold step
    dsimp only
    split <;> (try split) <;> rfl
  | closed id => exact closeClient_owned s id
  | childExited o => rfl
  | stopped o => rfl
  | signal n => rfl
  | tick now =>
    unfold step
    dsimp only
    split <;> rfl
  | checkpointFailed => rfl
  | checkpointSaved w => rfl
  | checkpointLate => rfl

theorem rung_asks :
    (step (State.boot (Vt.Vt.init 80 24) [] []) (.ptyOut [0x07])).1.owned.asks = true := by
  have := step_ptyOut_asking (State.boot (Vt.Vt.init 80 24) [] []) [0x07]
  simp only [State.seen] at this
  simp only [State.owned, this]
  rw [show State.terminal (State.boot (Vt.Vt.init 80 24) [] []) = Vt.Vt.init 80 24 from rfl,
    show State.scanner (State.boot (Vt.Vt.init 80 24) [] []) = .ground from rfl, feed_bel_asks]
  rfl

end Linger.Session
