module

import all Linger.Session.CoreCode
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Linger.Session.CoreCode.Wire
import all Terminal.CoreCode.Render
-- The `Vt` seal makes the proof layer module-private, so the rungs this file
-- composes arrive through `import all`.
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Render
import all Linger.Session.Proofs.Wire
-- `Linger.Session.Proofs.Checkpoint` is here for the decoder's door: `Checkpoint.load_live` and
-- `Checkpoint.loadBytes_live` make `LiveVt` provable for a *resumed* daemon (the section
-- "Resume at the daemon", below), and `Checkpoint.loadBytes_saveBytes_live` gives a resumed
-- session's checkpoint round trip (`run_resume_load_save`).
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Frames
import all Linger.Session.Proofs.Outside
import Std.Data.String.ToNat
public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong

/-! # The daemon state machine theorems

**Friend module**: `import all Linger.Session` is
what lets these statements name `State`'s private bookkeeping fields — the
`outSeq`/`lookSeq` pair, `dirty` — and its private helpers, which no plain
importer, the daemon included, can reach; a plain importer reads `clients` and `scan` but
can never poke or forge a state. No blanket
`public section`, for the Buf-friend reasons: statements naming private fields
cannot be public, `Linger/Session/Proofs/Driver.lean` and `Theorems/Solution.lean` import
them with `import all`, and module-private is what keeps the `:= rfl`
proofs elaborating in the private scope.

Proved here:
* Sessions outlive clients. A session with zero clients still
  advances (output is never gated on attachment); a client detaching
  (or `detach-all`) cannot change the screen; attach touches only the
  dimensions, never the scrollback.
* The session bounds — the session layer adds three bounded components on top of
  Vt's: the client list (≤ `maxClients`), the label table
  (≤ `maxFields`) and the terminal scanner (`Bounded.scanOk`). A state holds no part of a
  frame, which each connection's framer holds, and a malformed peer is closed, not buffered.
  `step` preserves all three against any event stream; `bounded` (`Challenge.lean`, part 7)
  states the first two at every state a daemon runs (`bounds_holds`).
* An `unknown` wire message is refused with an error reply and produces no state change
  (`onMsg_unknown`; `writers_only`, part 2).
-/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

attribute [local grind] controlResize resizeOwned resize freshen State.setClient

/-! ## Unknown messages and other exact-shape facts -/

/-- A message this version does not know is a request it cannot serve: the session refuses it
and changes nothing. -/
theorem onMsg_unknown (s : State) (c : Peer) (t : UInt8) (p : List UInt8) :
    onMsg s c (.unknown t p) = (s, [.send c.id (.err "unknown message".toUTF8.toList)]) := rfl

/-- Every `info` reply reports the wire protocol level and the version the daemon runs. -/
theorem infoFields_wire (s : State) :
    ("wire", toString Wire.protocol) ∈ infoFields s ∧
      ("version", Terminal.Mediation.versionNumber) ∈ infoFields s := by
  simp [infoFields]

/-- What the name's end record publishes is what `info` reports: a summary that reads the record
sees the daemon's own `progress`, `running`, `unseen` and `asks`. -/
theorem infoFields_seen (s : State) :
    ("progress", progressText s.seen.progress) ∈ infoFields s ∧
      ("running", toString s.seen.running) ∈ infoFields s ∧
      ("unseen", toString s.seen.unseen) ∈ infoFields s ∧
      ("asks", toString s.seen.asks) ∈ infoFields s := by
  simp [infoFields, State.seen]

/-- Distinct numbers print differently. -/
theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have digits : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    rw [← Nat.toList_repr, ← Nat.toList_repr, ← Nat.toString_eq_repr, ← Nat.toString_eq_repr, h]
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), digits]

/-- **Two endings never read the same in `info`**: an exit code, a signal and an ending linger
did not see each give different fields, whatever their numbers. -/
theorem outcomeFields_injective {o₁ o₂ : Outcome} (h : outcomeFields o₁ = outcomeFields o₂) :
    o₁ = o₂ := by
  cases o₁ <;> cases o₂ <;> simp only [outcomeFields, List.cons.injEq, Prod.mk.injEq] at h
  all_goals
    first
    | rfl
    | exact congrArg _ (UInt8.toNat_inj.mp (toString_nat_inj h.1.2))
    | exact congrArg _ (UInt8.toNat_inj.mp (toString_nat_inj h.2.1.2))
    | exact absurd h (by simp)

/-- **Two session endings never read the same in `info`**: a saved session's fields have no
`exit`, which every ending of a program has, and name the signal that stopped its daemon. -/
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

/-- A program's ending reads in `info` as its outcome does in a listing of end records: one
report of how a program ended, whichever reads it. -/
theorem endingFields_program (o : Outcome) : endingFields (.program o) = outcomeFields o := rfl

/-- Every outcome reports its `exit`, so no ending of a program reads as nothing. -/
theorem outcomeFields_ne_nil (o : Outcome) : outcomeFields o ≠ [] := by
  cases o <;> simp [outcomeFields]

/-- What an ending tells a client is how its program ended, the status a shell would report, or
the signal that stopped the daemon: no rendered frame, and nothing a daemon serves. -/
theorem told_mem {e : Ending} {m : Msg} (h : m ∈ e.told) :
    (∃ o, m = .ended o) ∨ (∃ status, m = .exited status) ∨ ∃ signal, m = .saved signal := by
  cases e with
  | program o =>
    simp only [Ending.told] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl ⟨_, rfl⟩
    · rcases List.mem_singleton.mp h with rfl
      exact .inr (.inl ⟨_, rfl⟩)
  | saved n =>
    simp only [Ending.told] at h
    rcases List.mem_singleton.mp h with rfl
    exact .inr (.inr ⟨_, rfl⟩)
  | dismissed => simp [Ending.told] at h

/-- Wrong-direction messages are no request, and are dropped. -/
theorem onMsg_wrong_direction (s : State) (c : Peer) (bs : List UInt8) :
    onMsg s c (.output bs) = (s, []) ∧
      onMsg s c (.infoReply bs) = (s, []) ∧
      onMsg s c (.err bs) = (s, []) ∧ onMsg s c .done = (s, []) := ⟨rfl, rfl, rfl, rfl⟩

/-- Info answers every request, leaves the state alone and uses the bounded reply producer. -/
theorem onMsg_info (s : State) (c : Peer) :
    onMsg s c .info = (s, infoMsgs c.id (infoText s) c.dropped) := rfl

@[simp]
theorem infoMsgs_no_resize (id : Nat) (bs : List UInt8) (dropped : Nat) (cols rows : UInt32) :
    Effect.resizePty cols rows ∉ infoMsgs id bs dropped := by
  unfold infoMsgs Effect.dropsTold
  split <;> split <;> simp

/-! ## Detach: sessions outlive their clients -/

/-- What a leaving owes the pty is nothing, or, before the session ended and when the leaver's
record owned the size, the resize to the size of the record that owns it among those left. -/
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

/-- A leaving owes the pty nothing when the leaver's record did not own the size, when the session
ended, or when no record left sizes it. -/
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

/-- What a leaving owes the pty changes the terminal and whether the session is unsaved alone, and
asks the pty's resize alone. -/
theorem inherit_frame (s t : State) (id : Nat) :
    (∃ vt dirty,
        (inherit s t id).1 =
          { t with
            vt, dirty }) ∧
      ∀ e ∈ (inherit s t id).2, ∃ cols rows, e = .resizePty cols rows := by
  rcases inherit_eq s t id with e | ⟨-, -, o, -, e⟩ <;> rw [e]
  · exact ⟨⟨t.vt, t.dirty, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
  · unfold resize
    split
    · exact ⟨⟨t.vt, t.dirty, rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
    · exact ⟨⟨_, _, rfl⟩, fun _ h => ⟨_, _, List.mem_singleton.mp h⟩⟩

/-- What a leaving owes the pty is nothing, or, before the session ended, a resize of the terminal
that marks the session unsaved and asks the pty that resize. -/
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

/-- No record sizes a session none of whose records is attached. -/
theorem sizeOwner_unattached {t : State} (h : t.clients.all (fun c => !c.attached) = true) :
    sizeOwner t = none := by
  have empty : t.clients.filter (·.sizes) = [] :=
    List.filter_eq_nil_iff.mpr fun c mem => by
      have hc := List.all_eq_true.mp h c mem
      cases ha : c.attached <;> simp_all [Peer.sizes]
  unfold sizeOwner
  simp only [empty, List.foldl_nil]

/-- The record that owns the session's size is one of its records, and sizes it. -/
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

/-- A disconnect is the record's removal and what it owes the program and the store
(`dropConnection`), then what the leaving owes the pty (`inherit`), which changes the terminal and
whether the session is unsaved alone and asks the pty's resize alone. -/
theorem closeClient_frame (s : State) (id : Nat) :
    (∃ vt dirty,
        (closeClient s id).1 =
          { (dropConnection s id).1 with
            vt, dirty }) ∧
      (closeClient s id).2 = (dropConnection s id).2 ++ (inherit s (dropConnection s id).1 id).2 ∧
      ∀ e ∈ (inherit s (dropConnection s id).1 id).2, ∃ cols rows, e = .resizePty cols rows :=
  ⟨(inherit_frame s (dropConnection s id).1 id).1, rfl, (inherit_frame s _ id).2⟩

/-- A disconnect removes every record of the connection and changes nothing else but the terminal
and whether the session is unsaved. -/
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

/-- Last-attacher detection uses the old roster; dirty state is saved exactly
once even when the bytes handler removes a malformed peer immediately, after any focus report
the leaver owes the program. -/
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

/-- Every effect of a record's removal is a checkpoint or the focus report that tells the program
nobody can type into it any more. -/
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

/-- Every effect of a disconnect is a checkpoint, the focus report that tells the program nobody
can type into it any more, or the pty's resize its leaving owes. -/
theorem closeClient_effects (s : State) (id : Nat) :
    ∀ e ∈ (closeClient s id).2,
      e = .checkpoint ∨
        e = .writePty (focusReport false) ∨ ∃ cols rows, e = .resizePty cols rows := by
  obtain ⟨-, effects, resizes⟩ := closeClient_frame s id
  intro eff h
  rw [effects] at h
  rcases List.mem_append.mp h with h | h
  · rcases dropConnection_effects s id eff h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (resizes eff h))

/-- A record's removal removes every record of the connection. -/
theorem dropConnection_clients (s : State) (id : Nat) :
    (dropConnection s id).1.clients = s.clients.filter (·.id != id) := by
  unfold dropConnection
  dsimp only
  split <;> rfl

/-- Comparing two modes with `==` decides whether they are equal. -/
@[simp]
theorem mode_beq (a b : Mode) : (a == b) = decide (a = b) := rfl

/-- A disconnect leaves the terminal as it was, or, before the session ended, resizes it to the size
its leaving owes, marks the session unsaved and asks the pty that resize. -/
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

/-- A disconnect keeps every property of the terminal that a resize keeps. -/
theorem closeClient_vt_preserves {P : Vt.Vt → Prop}
    (hresize : ∀ vt cols rows, P vt → P (vt.resize cols rows)) (s : State) (id : Nat) (h : P s.vt) :
    P (closeClient s id).1.vt := by
  rcases closeClient_vt s id with e | ⟨-, cols, rows, e, -⟩
  · rw [e]
    exact h
  · rw [e]
    exact hresize _ _ _ h

/-- A disconnect that changes the terminal marks the session unsaved. -/
theorem closeClient_vt_changed_dirty (s : State) (id : Nat) (h : (closeClient s id).1.vt ≠ s.vt) :
    (closeClient s id).1.dirty = true := by
  rcases closeClient_vt s id with e | ⟨-, -, -, -, dirty, -⟩
  · exact absurd e h
  · exact dirty

/-- Closing a connection leaves the labels alone. -/
@[simp]
theorem closeClient_labels (s : State) (id : Nat) : (closeClient s id).1.fields = s.fields := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

/-- A disconnect keeps the read mark and the output counter. -/
theorem closeClient_seqs (s : State) (id : Nat) :
    (closeClient s id).1.lookSeq = s.lookSeq ∧ (closeClient s id).1.outSeq = s.outSeq := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨rfl, rfl⟩

/-- A disconnect keeps the save clock. -/
theorem closeClient_lastCkptMs (s : State) (id : Nat) :
    (closeClient s id).1.lastCkptMs = s.lastCkptMs := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

/-- A disconnect that asks no save keeps the save clock and does not clear the unsaved mark. -/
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

/-- A disconnect keeps what the session heard and tells: whether it asks, its notification, the
command running and the last ending nobody saw. -/
theorem closeClient_heard (s : State) (id : Nat) :
    (closeClient s id).1.asking = s.asking ∧
      (closeClient s id).1.notice = s.notice ∧
      (closeClient s id).1.running = s.running ∧ (closeClient s id).1.finished = s.finished := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A disconnect keeps the progress the session heard and whether lines arrived unseen. -/
theorem closeClient_unseen (s : State) (id : Nat) :
    (closeClient s id).1.progress = s.progress ∧
      (closeClient s id).1.unseenLines = s.unseenLines := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨rfl, rfl⟩

/-- Replacing a client's record leaves the session's ending as it was. -/
theorem setClient_ended (s : State) (c : Peer) : (s.setClient c).ended = s.ended := rfl

/-- The next place a fold of records gives is at least the one it starts from. -/
theorem foldl_seq_ge (l : List Peer) (n : Nat) : n ≤ l.foldl (fun n c => max n (c.seq + 1)) n := by
  induction l generalizing n with
  | nil => exact Nat.le_refl n
  | cons c l ih => exact Nat.le_trans (Nat.le_max_left n (c.seq + 1)) (ih _)

/-- The next place a fold of records gives is above each record's. -/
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

/-- The place the connection made the one active last takes is at least the next the session
counts. -/
theorem nextSeq_ge (s : State) : s.attachSeq ≤ s.nextSeq := foldl_seq_ge _ _

/-- The place the connection made the one active last takes is above every record's. -/
theorem seq_lt_nextSeq {s : State} {c : Peer} (hc : c ∈ s.clients) : c.seq < s.nextSeq :=
  foldl_seq_lt hc _

/-- Making a connection the one active last rewrites its record alone, at the next place in the
activity order. -/
theorem freshen_clients (s : State) (c : Peer) :
    (freshen s c).1.clients = (s.setClient { c with seq := s.nextSeq }).clients := by
  unfold freshen resize
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- Making a connection the one active last advances the activity order past the place it
gives. -/
theorem freshen_attachSeq (s : State) (c : Peer) : (freshen s c).1.attachSeq = s.nextSeq + 1 := by
  unfold freshen resize
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- Making a connection the one active last gives its record the next place in the activity
order. -/
theorem freshen_peer (s : State) (c : Peer) : (freshen s c).2.1 = { c with seq := s.nextSeq } := rfl

/-- Making a connection the one active last finds every connection as rewriting its record alone
finds it. -/
theorem freshen_client? (s : State) (c : Peer) (id : Nat) :
    (freshen s c).1.client? id = (s.setClient { c with seq := s.nextSeq }).client? id := by
  simp only [State.client?, freshen_clients]

/-- Making a connection the one active last leaves the session's ending as it was. -/
theorem freshen_ended (s : State) (c : Peer) : (freshen s c).1.ended = s.ended := by
  unfold freshen resize
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- Making a connection whose record does not size the session the one active last leaves the
terminal as it was and asks nothing. -/
theorem freshen_unsized (s : State) (c : Peer)
    (h : Peer.sizes { c with seq := s.nextSeq } = false) :
    (freshen s c).1.vt = s.vt ∧ (freshen s c).2.2 = [] := by
  unfold freshen
  dsimp only
  rw [h]
  exact ⟨rfl, rfl⟩

/-- No message changes whether the session has ended: only an ending does. -/
theorem onMsg_ended (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.ended = s.ended := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals rfl

/-- A disconnect leaves the session's ending as it was. -/
theorem closeClient_ended (s : State) (id : Nat) : (closeClient s id).1.ended = s.ended := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

/-- One connection's messages, answered in order through `onMsg` from its record as each finds
it, threading state and effects, until one asks the connection's close or the daemon's exit,
after which none acts: the fold over a connection's messages that the models' functions of a list
of messages read (`Rights.read`, `Size.asks`, `Hears.msgs`, `Repaint.msgs`, `Kill.reached`), at
which a message steps as the fold of it alone (`step_msg`). -/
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

/-- A message steps as the fold of it alone, from no effects: as `onMsg` answers it from the
connection's record, and as nothing when the session holds no record of the connection. -/
theorem step_msg (s : State) (id : Nat) (m : Msg) :
    step s (.msg id m) = feedMsgs id [m] (s, []) := by
  simp only [step, feedMsgs, List.foldl_cons, List.foldl_nil, List.contains_nil, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

/-- A message from a connection the session holds a record of is answered as `onMsg` answers it,
from that record. -/
theorem step_msg_some {s : State} {id : Nat} {c : Peer} (hc : s.client? id = some c) (m : Msg) :
    step s (.msg id m) = onMsg s c m := by simp [step, hc]

/-- Bytes a connection's framer cannot read close the connection: the close first, then what the
connection's close asks, which, once the session ended, is nothing. -/
theorem step_malformed (s : State) (id : Nat) (c : Peer) (hc : s.client? id = some c) :
    step s (.malformed id) =
      ((closeClient s id).1, .close id :: if s.ended.isSome then [] else (closeClient s id).2) := by
  simp [step, hc]

/-- …and, before the session ended, what the connection's close asks. -/
theorem step_malformed_unended (s : State) (id : Nat) (c : Peer) (hc : s.client? id = some c)
    (unended : s.ended = none) :
    step s (.malformed id) = ((closeClient s id).1, .close id :: (closeClient s id).2) := by
  simp [step, hc, unended]

/-- Bytes from a connection the session holds no record of change nothing. -/
theorem step_malformed_none (s : State) (id : Nat) (hc : s.client? id = none) :
    step s (.malformed id) = (s, []) := by simp [step, hc]

/-- Closing a client preserves every field except its roster entry, the terminal and the
dirty flag. Before the session ended, its complete effect list is the focus report the leaver
owes the program, if any, then possibly one checkpoint, then the pty's resize its leaving owes,
if any. The runtime must deliver this event after intentional closes as well as after EOF; the IO
consumer is checked in `Linger.Session.Suites.Attach`. -/
theorem step_closed_frame (s : State) (id : Nat) (unended : s.ended = none) :
    (step s (.closed id)).1 =
        { s with
          clients := s.clients.filter (·.id != id), vt := (step s (.closed id)).1.vt,
          dirty := (step s (.closed id)).1.dirty } ∧
      ∃ heir : List (Effect Plan),
        (∀ e ∈ heir, ∃ cols rows, e = .resizePty cols rows) ∧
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

/-- With zero clients, before the session ended, the mediator still advances, and an owned query
still gets its one child-facing reply; only presentation broadcast disappears. -/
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

/-- With or without clients, the emulator advances identically to `Vt.feed`. -/
theorem step_ptyOut_vt (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.vt = s.vt.feed chunk := by
  simpa [step] using Terminal.Mediation.feed_vt s.vt s.scan chunk

/-- The one persistent scanner advances exactly once per pty-output event. -/
theorem step_ptyOut_scan (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.scan = (Terminal.Mediation.feed s.vt s.scan chunk).scan := rfl

/-- **No empty output frame.** A chunk that is entirely an owned query leaves no
visible bytes, and `frames [] = [[]]` — so without `broadcast`'s guard every
terminal query would push a zero-length `output` frame to every attached client.
Stated for an arbitrary roster, since that is where the frames would come from. -/
theorem broadcast_empty (s : State) : broadcast s [] [] = [] := by simp [broadcast, outFrames]

/-- A presentation broadcast is only output frames, each to an attached client. -/
theorem broadcast_mem (s : State) (bytes after : List UInt8) :
    ∀ eff ∈ broadcast s bytes after,
      ∃ c ∈ s.clients, c.attached = true ∧ ∃ frame, eff = .send c.id (.output frame) := by
  intro eff h
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  obtain ⟨frame, -, rfl⟩ := List.mem_map.mp h
  obtain ⟨hc, attached⟩ := List.mem_filter.mp hc
  exact ⟨c, hc, attached, frame, rfl⟩

/-- A presentation broadcast contains no child write, whatever the roster —
what makes the reply channel and the presentation channel separable. -/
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

/-- The reply prefix depends only on VT, scanner, bytes and whether the session ended; the roster
appears only in the following presentation broadcast. -/
theorem step_ptyOut_effects (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).2 =
      let r := Terminal.Mediation.feed s.vt s.scan chunk
      let outside :=
        if s.clients.any (·.joined) then Terminal.Mediation.feed s.vt (Output.outside s.scan) chunk
        else r
      (if r.replies.isEmpty || s.ended.isSome then [] else [Effect.writePty r.replies]) ++
        broadcast s r.visible outside.visible := rfl

/-- **The roster-independence claim, stated over `step` so it can fail.** Two
states that agree on the terminal state and on whether the session ended but have *arbitrarily
different client rosters* prescribe the same zero-or-one child write. Quantifying over `step`
rather than over `Mediation.feed` is the whole point: an earlier version of this
theorem mentioned only `feed`, whose result cannot depend on the roster by
construction, so it stayed true when `.ptyOut` was mutated to gate replies on
`s.clients` — the exact regression it was supposed to guard. -/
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
  -- the presentation broadcast contributes no child write, whatever the roster
  rw [List.filter_append, List.filter_append, broadcast_no_writePty, broadcast_no_writePty]

/-- Child exit resets the scanner; `finish`'s pending bytes are broadcast by
`step` before the ending's notifications and close effects. -/
theorem step_childExited_scan (s : State) (outcome : Outcome) :
    (step s (.childExited outcome)).1.scan = .ground := by
  simp [step, conclude, Terminal.Mediation.finish]

/-- However a session ends, the incomplete prefix is the first effect segment, before every
attached or waiting client hears how it ended, then the closes, the end record, the effect that
keeps or discards the session, and daemon exit. -/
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

/-- A program's own end, before the session ended, ends what of its group and terminal session
outlives it, saves the terminal it left as the name's final screen, then ends the session keeping
it, as its result, exactly when nobody attached sees it end. -/
theorem step_childExited_effects (s : State) (outcome : Outcome) (unended : s.ended = none) :
    (step s (.childExited outcome)).2 =
      .stopProgram :: .finalScreen :: (conclude s (.program outcome) (!seenBy s.peers)).2 := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
    State.peers]

/-- …in the state the first ending leaves, which an ending after it leaves as it was. -/
theorem step_childExited_state (s : State) (outcome : Outcome) :
    (step s (.childExited outcome)).1 =
      (conclude s (s.ended.getD (.program outcome)) (!seenBy s.peers)).1 := rfl

/-- A stopped session ends the same way, before the session ended, discarding itself where an
unseen ended one is kept. -/
theorem step_stopped_effects (s : State) (outcome : Outcome) (unended : s.ended = none) :
    (step s (.stopped outcome)).2 = (conclude s (.program outcome) false).2 := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]

/-- A stop signal, before the session ended, stops the program, then ends the session the same
way, saved. -/
theorem step_signal_effects (s : State) (signal : UInt8) (unended : s.ended = none) :
    (step s (.signal signal)).2 = .stopProgram :: (conclude s (.saved signal) true).2 := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]

/-- …in the state the first ending leaves. -/
theorem step_signal_state (s : State) (signal : UInt8) :
    (step s (.signal signal)).1 = (conclude s (s.ended.getD (.saved signal)) true).1 := rfl

/-- Once a session ended, an event that would end it asks only what every ending asks first: the
scanner's pending bytes, to the attached clients. -/
theorem flushOnly_prefix (s : State) (ending : Ending) (keep : Bool) :
    flushOnly s <+: (conclude s ending keep).2 := by
  rw [conclude_effects]
  simp only [List.append_assoc]
  exact List.prefix_append _ _

/-- Every effect a program's end asks is one its first ending asks, after the stop and the final
screen. -/
theorem step_childExited_sub (s : State) (o : Outcome) :
    (step s (.childExited o)).2 ⊆
      .stopProgram ::
        .finalScreen :: (conclude s (s.ended.getD (.program o)) (!seenBy s.peers)).2 := by
  intro eff h
  simp only [step] at h
  split at h
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((flushOnly_prefix _ _ _).subset h))
  · exact h

/-- Every effect a stopped program's end asks is one its first ending asks. -/
theorem step_stopped_sub (s : State) (o : Outcome) :
    (step s (.stopped o)).2 ⊆ (conclude s (s.ended.getD (.program o)) false).2 := by
  intro eff h
  simp only [step] at h
  split at h
  · exact (flushOnly_prefix _ _ _).subset h
  · exact h

/-- Every effect a stop signal asks is one its first ending asks, after the stop. -/
theorem step_signal_sub (s : State) (n : UInt8) :
    (step s (.signal n)).2 ⊆ .stopProgram :: (conclude s (s.ended.getD (.saved n)) true).2 := by
  intro eff h
  simp only [step] at h
  split at h
  · exact List.mem_cons_of_mem _ ((flushOnly_prefix _ _ _).subset h)
  · exact h

/-- An ending leaves the session's terminal as it was: what it saves is the screen it found. -/
theorem conclude_terminal (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).1.terminal = s.terminal := rfl

/-- An ending keeps every connection's record, none of them any longer attached during a string. -/
theorem conclude_clients (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).1.clients = s.clients.map fun c => { c with joined := false } := rfl

/-- A presentation broadcast is only messages to clients. -/
theorem broadcast_sends (s : State) (bytes after : List UInt8) :
    ∀ eff ∈ broadcast s bytes after, ∃ id m, eff = .send id m := by
  intro eff h
  obtain ⟨_, -, -, _, rfl⟩ := broadcast_mem s bytes after eff h
  exact ⟨_, _, rfl⟩

/-- A presentation broadcast deletes no checkpoint: it is only messages to clients. -/
theorem broadcast_no_dropCheckpoint (s : State) (bytes after : List UInt8) :
    Effect.dropCheckpoint ∉ broadcast s bytes after := by
  intro h
  obtain ⟨_, _, he⟩ := broadcast_sends s bytes after _ h
  cases he

/-- A presentation broadcast saves no checkpoint. -/
theorem broadcast_no_checkpoint (s : State) (bytes after : List UInt8) :
    Effect.checkpoint ∉ broadcast s bytes after := by
  intro h
  obtain ⟨_, _, he⟩ := broadcast_sends s bytes after _ h
  cases he

/-- A presentation broadcast does not stop the daemon. -/
theorem broadcast_no_exit (s : State) (bytes after : List UInt8) :
    Effect.exit ∉ broadcast s bytes after := by
  intro h
  obtain ⟨_, _, he⟩ := broadcast_sends s bytes after _ h
  cases he

/-- What a function makes of one member is a block of what it makes of the whole list. -/
theorem infix_flatMap_of_mem {α β : Type} {f : α → List β} {l : List α} {a : α} (h : a ∈ l) :
    f a <:+: l.flatMap f := by
  obtain ⟨front, back, rfl⟩ := List.append_of_mem h
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  exact List.infix_append _ _ _

/-- **One ending**: however a session ends, its effects are messages to clients and closes, among
which every client attached or waiting hears how it ended, and then one tail: the end record, the
save that keeps the session or the delete that discards it, as `keep` says, and the exit. -/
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

/-- Messages to clients and closes save, delete, record and stop nothing. -/
theorem front_quiet {front : List (Effect Plan)}
    (only : ∀ eff ∈ front, (∃ id m, eff = .send id m) ∨ ∃ id, eff = .close id) :
    Effect.checkpoint ∉ front ∧
      Effect.dropCheckpoint ∉ front ∧
      Effect.exit ∉ front ∧
      Effect.stopProgram ∉ front ∧ ∀ cols rows, Effect.resizePty cols rows ∉ front := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun cols rows h => ?_⟩ <;>
    rcases only _ h with ⟨_, _, he⟩ | ⟨_, he⟩ <;>
    cases he

/-- Nobody attached sees a session end. -/
theorem seenBy_false {roster : List Peer} (unseen : ∀ c ∈ roster, c.attached = false) :
    seenBy roster = false := by
  simp only [seenBy, List.any_eq_false]
  intro c hc
  simp [unseen c hc]

/-- An attached client sees a session end. -/
theorem seenBy_true {roster : List Peer} {c : Peer} (hc : c ∈ roster)
    (attached : c.attached = true) : seenBy roster = true := List.any_eq_true.mpr ⟨c, hc, attached⟩

/-- **An unseen ending is a result**: when the program ends with nobody attached, the daemon ends
what of its group and terminal session outlives it, then saves the session's last screen, as the
program left it, just before it exits, and deletes nothing. So the session stays listed with how
its program ended, and `capture` shows what it left, until the first attach shows it or `kill`
discards it; `kill` itself deletes the checkpoint (`onMsg_kill`). -/
theorem step_childExited_keeps (s : State) (o : Outcome) (unended : s.ended = none)
    (unseen : ∀ c ∈ s.peers, c.attached = false) :
    (∃ front,
        (step s (.childExited o)).2 = .stopProgram :: front ++ [.checkpoint, .exit] ∧
          Effect.dropCheckpoint ∉ front) ∧
      (step s (.childExited o)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s (.program o) true
  refine ⟨⟨.finalScreen :: (front ++ [.record (.ended o)]), ?_, ?_⟩, rfl⟩
  · rw [step_childExited_effects s o unended, seenBy_false unseen, Bool.not_false, effects]
    simp [Ending.record]
  · intro h
    rcases List.mem_cons.mp h with h | h
    · cases h
    rcases List.mem_append.mp h with h | h
    · exact (front_quiet only).2.1 h
    · simp at h

/-- **A seen ending leaves no checkpoint**: when the program ends while a client is attached, of
either mode, what of its group and terminal session outlives it ends, every client attached or
waiting is told how it ended, and then the session ends: its end record says how the program
ended, its checkpoint is deleted and nothing before that saves one. What stays of it is its end
record and its final screen (`step_final_screen`). -/
theorem step_childExited_seen (s : State) (o : Outcome) (unended : s.ended = none) {c : Peer}
    (hc : c ∈ s.peers) (attached : c.attached = true) :
    (∃ front,
        (step s (.childExited o)).2 =
            .stopProgram :: front ++ [.record (.ended o), .dropCheckpoint, .exit] ∧
          Effect.checkpoint ∉ front ∧
          ∀ c ∈ s.peers,
            c.attached = true ∨ c.waiting = true →
              (Ending.program o).told.map (Effect.send c.id) <:+: front) ∧
      (step s (.childExited o)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.program o) false
  refine
    ⟨⟨.finalScreen :: front, ?_, ?_, fun c hc listening =>
        (heard c hc listening).trans (List.suffix_cons _ _).isInfix⟩,
      rfl⟩
  · rw [step_childExited_effects s o unended, seenBy_true hc attached, Bool.not_true, effects]
    rfl
  · simpa using (front_quiet only).1

/-- **A killed session is discarded**: once the daemon has stopped its program, the session ends
as one whose program ended by itself, but its last effect before exit deletes its checkpoint, and
nothing before that saves one. -/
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

/-- **A stop signal saves the session**: the daemon stops the program, then every client attached
or waiting hears that the signal stopped the daemon, the end record says so, the screen the signal
found is saved and kept, and the daemon exits; nothing deletes the checkpoint. -/
theorem step_signal_saves (s : State) (signal : UInt8) (unended : s.ended = none) :
    ∃ front,
      (step s (.signal signal)).2 =
          .stopProgram :: front ++ [.record (.saved signal), .checkpoint, .exit] ∧
        Effect.dropCheckpoint ∉ front ∧
        (∀ c ∈ s.peers,
          c.attached = true ∨ c.waiting = true → Effect.send c.id (.saved signal) ∈ front) ∧
        (step s (.signal signal)).1.terminal = s.terminal := by
  obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.saved signal) true
  refine ⟨front, ?_, (front_quiet only).2.1, fun c hc listening => ?_, rfl⟩
  · rw [step_signal_effects s signal unended, effects]
    rfl
  · exact (heard c hc listening).subset (by simp [Ending.told])

/-- `kill` from a client that may send it, before the session ended, stops the program, whose end
then ends the session (`step_stopped_discards`), and closes its own connection, so nothing it sent
after the kill takes effect; a watcher's is refused and changes nothing. -/
theorem onMsg_kill (s : State) (c : Peer) (unended : s.ended = none) :
    onMsg s c .kill =
      if c.mode == .readOnly then (s, [.send c.id (.err "read-only".toUTF8.toList)])
      else (s, [.stopProgram, .close c.id]) := by
  simp only [onMsg, unended]

/-- However a session ends, the daemon's last effect is its exit. -/
theorem conclude_last (s : State) (ending : Ending) (keep : Bool) :
    (conclude s ending keep).2.getLast? = some .exit := by
  rw [conclude_effects]
  simp

/-- **`detach-all`'s whole purpose, as an equation.** The verb detaches every record at once, so
that the closes it asks for find none attached and owe the pty no size; before the session ended,
a program that asked for focus reports hears that nobody can type, and a change no save holds is
saved, as the last attached connection's leaving saves it; then one `.close` per
*attached* client — the filter is the claim, since a control connection (`linger send`,
`linger info`) must survive a detach-all it did not ask for — and a `.done` to the requester last,
after the closes, so the caller's own socket is not shut before its reply is queued. Dropping the
filter, reordering the `.done`, or closing the roster instead of the attached subset each break
it. -/
theorem onMsg_detachAll (s : State) (c : Peer) (control : c.mode = .writable) :
    onMsg s c .detachAll =
      ({ detachEvery s with dirty := s.dirty && !s.detachSaves },
        (if s.ended.isSome then [] else focusEffects true s.focused (detachEvery s)) ++
          (if s.detachSaves then [.checkpoint] else []) ++
          (s.clients.filter (·.attached) |>.map (fun c' => Effect.close c'.id)) ++
          [.send c.id .done]) := by
  simp only [onMsg, control]
  rfl

/-- The record `detachEvery` leaves of a connection is its own, detached. -/
theorem detachEvery_client? (s : State) (id : Nat) :
    (detachEvery s).client? id = (s.client? id).map fun c => { c with attached := false } := by
  simp only [detachEvery, State.client?, List.find?_map]
  rfl

/-- Detaching a record that is not attached leaves it as it is. -/
theorem Peer.detached_self (c : Peer) (h : c.attached = false) :
    { c with attached := false } = c := by
  cases c
  simp_all

/-- **A same-size reattach leaves the emulator untouched**, region and ruler included: the
attach handler resizes only on a genuine change, and `Vt.resize` is the identity at the same
size (`resize_same`), so a child's `DECSTBM` and custom tab stops survive a reattach, which
the kernel answers with no `SIGWINCH` at an unchanged winsize. -/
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

/-- A connection gets one replay. Refusing a second attach keeps a decoded
message batch from building a backlog of immutable snapshots. -/
theorem onMsg_attach_already (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = true) :
    onMsg s c (.attach mode cols rows) =
      (s, [.send c.id (.err "already attached".toUTF8.toList)]) := by
  simp [onMsg, h]

/-- Capture exactly the resulting attach snapshot, after any owned resize.
Later messages may change the runtime's state before it executes this plan. -/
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

/-- Keystrokes from a writable connection not attached that holds no text of a paste, before the
session ended, go to the pty as that connection's, not the emulator: echo is the shell's job, so
the machine's screen cannot drift. -/
theorem onMsg_input (s : State) (c : Peer) (bs : List UInt8) (h : c.mode = .writable)
    (unattached : c.attached = false) (unheld : c.held = "") (unended : s.ended = none) :
    onMsg s c (.input bs) = (s.setClient { c with held := "" }, [.typePty c.id bs]) := by
  unfold onMsg
  simp [h, unattached, unheld, unended]

/-- A watcher's keyboard goes nowhere, whatever its terminal's size, before the session ended:
neither state nor pty sees it. -/
theorem onMsg_input_readonly (s : State) (c : Peer) (bs : List UInt8) (h : c.mode = .readOnly)
    (unended : s.ended = none) : onMsg s c (.input bs) = (s, []) := by
  unfold onMsg freshen
  simp [h, unended]

/-! ## The session bounds -/

/-- The composite session bound: the connections and the fields within their caps, which the
session's bounds state (`Linger.Session.Bounds`, `bounds_holds`), and, internal, the scanner within
its caps. -/
structure Bounded (s : State) : Prop where
  clientsLe : s.clients.length ≤ maxClients
  fieldsLe : s.fields.length ≤ maxFields
  scanOk : s.scan.Bounded

/-! ### The roster cap at the door

`Bounded.clientsLe` names `maxClients`, and `step_bounded` preserves it — but both are
about the invariant *surviving*, and neither says the refusal happens. These do: an identifier
already open changes nothing, and a new one is refused at the cap and admitted below it. -/

/-- Whether an identifier is open is whether a record carries it, which the `.connected`
handler asks. -/
theorem client?_isSome (s : State) (id : Nat) :
    (s.client? id).isSome = s.clients.any (·.id == id) := List.isSome_find?

/-- **An open identifier stays one connection**: a second `.connected` under it changes nothing
and asks nothing, so no state holds two records under one identifier (`step_held`), and the
refusal at the cap, whose close would hang up the open connection, never meets it. -/
theorem step_connected_open (s : State) (id : Nat) (h : (s.client? id).isSome = true) :
    step s (.connected id) = (s, []) := by
  have h' : s.clients.any (·.id == id) = true := by
    rw [← client?_isSome]; exact h
  unfold step
  dsimp only
  rw [ite_eq_left h']

/-- **At the cap, a new client is refused loudly and disconnected** — an error frame *and* a
close. Not silently dropped, which would leave a peer waiting on a socket that will never
answer, and not admitted, which would break the cap. -/
theorem step_connected_refused (s : State) (id : Nat) (fresh : s.client? id = none)
    (h : maxClients ≤ s.clients.length) :
    step s (.connected id) =
      (s, [Effect.send id (.err "too many clients".toUTF8.toList), Effect.close id]) := by
  have h' : s.clients.any (·.id == id) = false := by
    rw [← client?_isSome, fresh]; rfl
  unfold step
  dsimp only
  rw [ite_eq_right (show ¬s.clients.any (·.id == id) = true by simp [h']),
    ite_eq_left (show s.clients.length ≥ maxClients from h)]

/-- **Below the cap a new client is admitted, and appended.** Append rather than prepend is the
whole of attach ordering: `attachSeq` hands out the size owner role by arrival, so a prepend
would silently make the newest client the oldest. -/
theorem step_connected_admitted (s : State) (id : Nat) (fresh : s.client? id = none)
    (h : s.clients.length < maxClients) :
    step s (.connected id) = ({ s with clients := s.clients ++ [{ id }] }, []) := by
  have h' : s.clients.any (·.id == id) = false := by
    rw [← client?_isSome, fresh]; rfl
  unfold step
  dsimp only
  rw [ite_eq_right (show ¬s.clients.any (·.id == id) = true by simp [h']),
    ite_eq_right (show ¬(s.clients.length ≥ maxClients) from by omega)]

/-! ### The checkpoint cadence

`ckptIntervalMs` gates the periodic save. The runtime supplies `now`, but the decision is
pure, so what the constant buys is statable here. -/

/-- Below the cadence, or with nothing dirty, a tick checkpoints nothing. -/
theorem step_tick_quiet (s : State) (now : Nat)
    (h : (s.dirty && decide (now ≥ s.lastCkptMs + ckptIntervalMs)) = false) :
    (step s (.tick now)).2 = [] := by simp [step, h]

/-- When it does fire, before the session ended: exactly one checkpoint, and **the clock re-arms
to `now`** — which is what makes the cadence a rate rather than a one-time threshold. -/
theorem step_tick_checkpoint (s : State) (now : Nat) (unended : s.ended = none)
    (h : (s.dirty && decide (now ≥ s.lastCkptMs + ckptIntervalMs)) = true) :
    (step s (.tick now)).2 = [Effect.checkpoint] ∧ (step s (.tick now)).1.lastCkptMs = now := by
  simp_all [step]

/-- Less than one interval of elapsed time preserves dirty state and the attempt
clock, with no save. This also covers a tick older than the previous attempt. -/
theorem step_tick_before_interval (s : State) (now : Nat)
    (h : now - s.lastCkptMs < ckptIntervalMs) :
    (step s (.tick now)).2 = [] ∧
      (step s (.tick now)).1.lastCkptMs = s.lastCkptMs ∧
      (step s (.tick now)).1.dirty = s.dirty := by
  have htime : ¬now ≥ s.lastCkptMs + ckptIntervalMs := by omega
  simp [step, htime, State.ticked]

/-- Every periodic save has at least one full interval since its previous
attempt, for arbitrary natural-number clocks. -/
theorem step_tick_checkpoint_elapsed (s : State) (now : Nat)
    (h : Effect.checkpoint ∈ (step s (.tick now)).2) : ckptIntervalMs ≤ now - s.lastCkptMs := by
  by_cases early : now - s.lastCkptMs < ckptIntervalMs
  · have quiet := (step_tick_before_interval s now early).1
    simp [quiet] at h
  · omega

/-- A failed save preserves the complete session and attempt clock while
making it retryable. No effect is emitted, so a storage failure cannot spin. -/
theorem step_checkpointFailed (s : State) :
    step s .checkpointFailed = ({ s with dirty := true }, []) := rfl

/-! ### Work follows events

A daemon sleeps until an event or its session's next tick (`State.nextTick`). These say when a
session needs a tick: only while it has unsaved changes or fresh output, and never later than
the cadence or the freshness window require. -/

/-- A tick records when the last output it saw arrived and whether that is still fresh, and
changes nothing else the session holds: its screen, roster, labels and unsaved changes. -/
theorem ticked_frame (s : State) (now : Nat) :
    (s.ticked now).vt = s.vt ∧
      (s.ticked now).clients = s.clients ∧
      (s.ticked now).fields = s.fields ∧
      (s.ticked now).dirty = s.dirty ∧
      (s.ticked now).lastOutMs = (if s.tickOutSeq < s.outSeq then some now else s.lastOutMs) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A session needs a tick exactly while it has unsaved changes: no status waits on a clock. -/
theorem nextTick_eq_none (s : State) : s.nextTick = none ↔ s.dirty = false := by
  unfold State.nextTick
  cases s.dirty <;> simp

/-- Unsaved changes get their tick when the cadence allows a save. -/
theorem nextTick_save (s : State) (h : s.dirty = true) :
    s.nextTick = some (s.lastCkptMs + ckptIntervalMs) := by simp [State.nextTick, h]

/-- **Idle is free**: a tick that finds nothing unsaved leaves the session needing no tick, so
its daemon sleeps until the next event. -/
theorem step_tick_sleeps (s : State) (now : Nat) (hd : s.dirty = false) :
    (step s (.tick now)).1.nextTick = none := by
  rw [nextTick_eq_none]
  simp [step, hd, State.ticked]

/-- What a tick leaves of the reasons to tick again: its unsaved changes outlive it only while
their save is not yet due. -/
theorem tick_facts (s : State) (now : Nat) :
    (step s (.tick now)).1.dirty = true →
      s.dirty = true ∧
        now < s.lastCkptMs + ckptIntervalMs ∧ (step s (.tick now)).1.lastCkptMs = s.lastCkptMs := by
  simp only [step, State.ticked]
  split <;> simp_all

/-- **After the last event, a daemon wakes at most twice on its own.** Ticking at the deadline
its session sets for its save, the session then needs no tick until the next event: a tick at
the deadline saves, and a tick before it leaves the deadline where it was. -/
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

theorem setClient_length (s : State) (c : Peer) :
    (s.setClient c).clients.length = s.clients.length := by simp [State.setClient]

theorem dropClient_length_le (s : State) (id : Nat) :
    (s.dropClient id).clients.length ≤ s.clients.length := List.length_filter_le _ _

theorem closeClient_bounded (s : State) (id : Nat) (h : Bounded s) :
    Bounded (closeClient s id).1 := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  exact ⟨Nat.le_trans (dropClient_length_le s id) h.clientsLe, h.fieldsLe, h.scanOk⟩

/-- `onMsg` never grows the client list. -/
theorem onMsg_clients_length_le (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.clients.length ≤ s.clients.length := by
  unfold onMsg detachEvery freshen
  grind

/-- `onMsg` keeps the record fields within the cap. -/
theorem onMsg_fields_le (s : State) (c : Peer) (m : Msg) (h : s.fields.length ≤ maxFields) :
    (onMsg s c m).1.fields.length ≤ maxFields := by
  unfold onMsg detachEvery freshen
  grind

theorem onMsg_scan (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.scan = s.scan := by
  unfold onMsg detachEvery freshen
  grind

/-- One message preserves the bound triple. -/
theorem onMsg_bounded {s : State} {c : Peer} (m : Msg) (h : Bounded s) : Bounded (onMsg s c m).1 :=
  ⟨Nat.le_trans (onMsg_clients_length_le s c m) h.clientsLe, onMsg_fields_le s c m h.fieldsLe, by
    rw [onMsg_scan]; exact h.scanOk⟩

theorem client?_mem {s : State} {id : Nat} {c : Peer} (h : s.client? id = some c) :
    c ∈ s.clients := List.mem_of_find?_eq_some h

/-- Induct over the actual batch accumulator, including its effects. A handler
needs to preserve the predicate only for messages in this batch, after the stop
guards and sender lookup succeed. Skipped messages keep the entire accumulator. -/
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

/-- Batch boundaries preserve the exact state and ordered effects, including
pending stops. Splitting decoded messages never grants a sender new authority. -/
theorem feedMsgs_append (id : Nat) (before after : List Msg) (acc : State × List (Effect Plan)) :
    feedMsgs id (before ++ after) acc = feedMsgs id after (feedMsgs id before acc) :=
  List.foldl_append

/-- Once any prefix requests this sender's close or exit, every suffix is
inert: the result is exactly the prefix's state and effects. -/
theorem feedMsgs_stopped_suffix (id : Nat) (before after : List Msg)
    (acc : State × List (Effect Plan))
    (h : Effect.close id ∈ (feedMsgs id before acc).2 ∨ Effect.exit ∈ (feedMsgs id before acc).2) :
    feedMsgs id (before ++ after) acc = feedMsgs id before acc := by
  rw [feedMsgs_append]
  apply feedMsgs_induct id after (feedMsgs id before acc) (P := (· = feedMsgs id before acc)) ?_ rfl
  intro current _ _ _ hclose hexit _ heq
  subst current
  exact (h.elim hclose hexit).elim

/-- Once this sender has a close pending, no remaining decoded message changes
the state or adds an effect. Transport draining does not extend its authority. -/
theorem feedMsgs_after_close (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : Effect.close id ∈ acc.2) : feedMsgs id msgs acc = acc :=
  feedMsgs_stopped_suffix id [] msgs acc (Or.inl h)

/-- Exit stops every remaining decoded command, regardless of sender. -/
theorem feedMsgs_after_exit (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : Effect.exit ∈ acc.2) : feedMsgs id msgs acc = acc :=
  feedMsgs_stopped_suffix id [] msgs acc (Or.inr h)

/-- Lift a state invariant through the actual message batch. The lookup witness
lets each invariant use the sender's membership and identity when needed. -/
theorem feedMsgs_preserves (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    {P : State → Prop} (pres : ∀ s c m, s.client? id = some c → P s → P (onMsg s c m).1)
    (h : P acc.1) : P (feedMsgs id msgs acc).1 :=
  feedMsgs_induct id msgs acc (P := fun r => P r.1)
    (fun current c m _ _ _ hc hs => pres current.1 c m hc hs) h

/-- Any state invariant preserved by the supplied events holds after their
trace. Membership permits restricted alphabets, such as one client's bytes.
The runtime instance uses its consumed trace, ending at exit. -/
theorem run_preserves (s : State) (evs : List Event) {P : State → Prop}
    (pres : ∀ s ev, ev ∈ evs → P s → P (step s ev).1) (h : P s) : P (run s evs).1 := by
  induction evs generalizing s with
  | nil => exact h
  | cons ev evs ih =>
    exact
      ih (step s ev).1 (fun s e he hs => pres s e (List.mem_cons_of_mem ev he) hs)
        (pres s ev List.mem_cons_self h)

/-- Before the session ends, an event that does not end it leaves it unended. -/
theorem step_unended (s : State) (ev : Event) (unended : s.ended = none)
    (quiet : (ev.ends true).isNone) : (step s ev).1.ended = none := by
  cases ev with
  | childExited o => simp [Event.ends] at quiet
  | stopped o => simp [Event.ends] at quiet
  | signal n => simp [Event.ends] at quiet
  | msg cid m =>
    rw [step_msg]
    exact
      feedMsgs_preserves _ _ _ (P := (·.ended = none))
        (fun s c m _ h => (onMsg_ended s c m).trans h) unended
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
  | dropped i n => exact unended

theorem feedMsgs_bounded (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : Bounded acc.1) : Bounded (feedMsgs id msgs acc).1 :=
  feedMsgs_preserves id msgs acc (fun _ _ m _ hs => onMsg_bounded m hs) h

/-- The bounds at the daemon level: no event stream can grow the client
list, label table or terminal scanner past their caps. -/
theorem step_bounded (s : State) (ev : Event) (h : Bounded s) : Bounded (step s ev).1 := by
  obtain ⟨hcl, hlb, hscan⟩ := h
  have h' : Bounded s := ⟨hcl, hlb, hscan⟩
  unfold step
  split
  · -- connected
    split
    · exact h'
    split
    · exact h'
    · rename_i hlt
      refine ⟨?_, hlb, hscan⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · -- msg: one message, answered as the connection's record stands
    split
    · exact h'
    · exact onMsg_bounded _ h'
  · -- malformed: the client is dropped
    split
    · exact h'
    · exact closeClient_bounded s _ h'
  · -- closed (may checkpoint; state shape identical either way)
    exact closeClient_bounded s _ h'
  · -- ptyOut: a joiner's mark changes, never the roster's length
    refine ⟨?_, hlb, Terminal.Mediation.feed_bounded _ _ _ hscan⟩
    dsimp only
    split <;> simpa using hcl
  · -- childExited: finish always returns ground
    exact ⟨by simpa [conclude_clients] using hcl, hlb, Terminal.Mediation.finish_bounded s.scan⟩
  · -- stopped: the same ending
    exact ⟨by simpa [conclude_clients] using hcl, hlb, Terminal.Mediation.finish_bounded s.scan⟩
  · -- signal: the same ending, after the stop
    exact ⟨by simpa [conclude_clients] using hcl, hlb, Terminal.Mediation.finish_bounded s.scan⟩
  · -- tick
    split
    · exact ⟨hcl, hlb, hscan⟩
    · exact ⟨hcl, hlb, hscan⟩
  · -- an observation changes only what `info` reports
    exact ⟨hcl, hlb, hscan⟩
  · -- failed checkpoint changes only persistence bookkeeping
    exact ⟨hcl, hlb, hscan⟩
  · -- a notification changes only what `info` reports
    exact ⟨hcl, hlb, hscan⟩
  · -- a drop changes only a record's count
    refine ⟨?_, hlb, hscan⟩
    simp only [State.countDrop, List.length_map]
    exact hcl

/-! ## Connections as a boot's trace holds them

A boot holds no connection and ranks its next attach 0; an attach, and a message that makes its
connection the one active last, rank the connection at the next attach's place, which they
advance; and `step` admits no second connection under an open identifier. So every state a boot's
trace reaches holds each identifier once and ranks each attached connection below the next attach
(`run_held`), which `Handoff.load` asks of a handoff. -/

/-- A connection's rank as a state whose next attach is `next` holds it: attached, it ranks below
that attach. -/
def Ranked (next : Nat) (c : Peer) : Prop := c.attached = true → c.seq < next

/-- How every state a boot's trace reaches holds its connections (`run_held`): one record under
each identifier, and each connection ranked as `Ranked` says. -/
def Held (s : State) : Prop := (s.clients.map (·.id)).Nodup ∧ ∀ c ∈ s.clients, Ranked s.attachSeq c

/-- A connection ranked below one attach is ranked below every later one. -/
theorem Ranked.mono {n m : Nat} {c : Peer} (h : Ranked n c) (le : n ≤ m) : Ranked m c := fun a =>
  Nat.lt_of_lt_of_le (h a) le

/-- A boot holds no connection. -/
theorem boot_held (vt : Vt.Vt) (fields metaKv : List (String × String)) :
    Held (State.boot vt fields metaKv) := ⟨List.nodup_nil, nofun⟩

/-- Rewriting a record keeps each identifier once, and keeps the roster held when the new record
is ranked as the rest are. -/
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

/-- Counting a drop keeps each identifier once and every connection ranked as it was. -/
theorem countDrop_held {s : State} (h : Held s) (id bytes : Nat) : Held (s.countDrop id bytes) := by
  refine ⟨?_, ?_⟩
  · have ids : (s.countDrop id bytes).clients.map (·.id) = s.clients.map (·.id) := by
      simp only [State.countDrop, List.map_map]
      apply List.map_congr_left
      intro c _
      by_cases e : c.id = id <;> simp [e]
    rw [ids]
    exact h.1
  · intro c' hc'
    simp only [State.countDrop, List.mem_map] at hc'
    obtain ⟨c, mem, rfl⟩ := hc'
    split <;> exact h.2 c mem

/-- An attach's rewrite, which advances the next attach past the rank it gives, keeps the roster
held. -/
theorem setClient_next_held {s : State} {c : Peer} (h : Held s) (next : Nat)
    (le : s.attachSeq ≤ next) (hc : Ranked next c) :
    Held { s.setClient c with attachSeq := next } := by
  have set :=
    setClient_held (s := { s with attachSeq := next }) (c := c)
      ⟨h.1, fun c' mem => (h.2 c' mem).mono le⟩ hc
  exact set

/-- A connection's leaving keeps the roster held. -/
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

/-- Detaching every record keeps each identifier once and every connection ranked. -/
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

/-- One message keeps the roster held: an attach, and a message that makes its connection the one
active last, rank the connection at the next attach, which they advance; a writer's `detachAll`
detaches every record; and every other message rewrites a record keeping its rank. -/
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
    | exact setClient_held (setClient_held h hc) hc
    | exact setClient_next_held h _ le (attach _ _ _ _)
    | exact setClient_next_held h _ le (by exact next _ rfl)
    | exact setClient_held (setClient_next_held h _ le (by exact next _ rfl)) (by exact next _ rfl)

/-- A roster that keeps each record's identifier and rank, marking at most whether each connection
attached during a string (`Peer.joined`), holds as the roster it replaces. -/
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

/-- Marking whether each connection attached during a string (`Peer.joined`) finds each connection
by its identifier as before, marked. -/
theorem client?_marks {s t : State} (f : Peer → Bool)
    (e : t.clients = s.clients.map fun c => { c with joined := f c }) (id : Nat) :
    t.client? id = (s.client? id).map fun c => { c with joined := f c } := by
  rw [State.client?, State.client?, e, List.find?_map]
  rfl

/-- A roster that marks at most whether each connection attached during a string answers what
does not read the mark (`Peer.joined`) of each connection as the roster it replaces. -/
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

/-- The pty's output marks at most whether each connection attached during a string. -/
theorem ptyOut_marks (s : State) (chunk : List UInt8) :
    ∃ f : Peer → Bool,
      (step s (.ptyOut chunk)).1.clients = s.clients ∨
        (step s (.ptyOut chunk)).1.clients = s.clients.map fun c => { c with joined := f c } := by
  simp only [step]
  split
  · exact ⟨_, .inr rfl⟩
  · exact ⟨fun _ => false, .inl rfl⟩

/-- An ending marks every connection as outside a string. -/
theorem childExited_marks (s : State) (o : Outcome) :
    (step s (.childExited o)).1.clients = s.clients.map fun c => { c with joined := false } := rfl

/-- A stop marks every connection as outside a string. -/
theorem stopped_marks (s : State) (o : Outcome) :
    (step s (.stopped o)).1.clients = s.clients.map fun c => { c with joined := false } := rfl

/-- A signal's ending marks every connection as outside a string. -/
theorem signal_marks (s : State) (n : UInt8) :
    (step s (.signal n)).1.clients = s.clients.map fun c => { c with joined := false } := rfl

/-- **Every state a boot's trace reaches holds its connections as a boot's trace does**, one
event at a time. -/
theorem step_held (s : State) (ev : Event) (h : Held s) : Held (step s ev).1 := by
  unfold step
  split
  · -- connected
    rename_i id
    split
    · exact h
    split
    · exact h
    · rename_i fresh _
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
  · -- msg
    split
    · exact h
    · rename_i c hfind
      exact onMsg_held s c _ h (h.2 c (client?_mem hfind))
  · -- malformed
    split
    · exact h
    · exact closeClient_held s _ h
  · exact closeClient_held s _ h
  · -- ptyOut: a joiner's mark changes, never an identifier or a rank
    refine marks_held h rfl ?_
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
  · exact countDrop_held h _ _

/-- …and so does every trace from a state that holds them. -/
theorem run_held (s : State) (evs : List Event) (h : Held s) : Held (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_held s ev hs) h

/-! ## VT preservation through the daemon -/

/-- Every message either retains the terminal or resizes it. Any predicate
closed under resize therefore survives, without restrictions on the message. -/
theorem onMsg_vt_preserves {P : Vt.Vt → Prop}
    (hresize : ∀ vt cols rows, P vt → P (vt.resize cols rows)) {s : State} {c : Peer} (m : Msg)
    (h : P s.vt) : P (onMsg s c m).1.vt := by
  unfold onMsg detachEvery freshen
  grind

/-- Resize and feed are the only terminal transitions a session performs.
This lifts either kind of terminal invariant through a message and the mediator. -/
theorem step_vt_preserves {P : Vt.Vt → Prop}
    (hresize : ∀ vt cols rows, P vt → P (vt.resize cols rows))
    (hfeed : ∀ vt bytes, P vt → P (vt.feed bytes)) (s : State) (ev : Event) (h : P s.vt) :
    P (step s ev).1.vt := by
  unfold step
  split
  · split
    · exact h
    split
    · exact h
    · exact h
  · split
    · exact h
    · exact onMsg_vt_preserves hresize _ h
  · split
    · exact h
    · exact closeClient_vt_preserves hresize s _ h
  · exact closeClient_vt_preserves hresize s _ h
  · -- ptyOut
    dsimp only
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

open Terminal.Vt (Good) in
/-- End to end: the screen state a daemon holds stays Good
whatever events arrive — adversarial clients and pty output included. -/
theorem step_vt_good (s : State) (ev : Event) (h : Good s.vt) : Good (step s ev).1.vt :=
  step_vt_preserves (fun _ cols rows hv => Terminal.Vt.Good.resize cols rows hv)
    (fun _ bytes hv => Terminal.Vt.Good.feed bytes hv) s ev h

/-! ## The unread counter

`unseen` is "output arrived while nobody was watching", and it is a property
of the **session**: `lookSeq` catches up on attach, on every output that
happens while somebody is attached, and on a capture (`.screen` — a capture is
a look), so a one-off connection from a stranger creates
no per-client state. A counter rather than a timestamp because it is
determined by the event list alone.

Two layers here: the exact claims about the events that *write* the counters,
and — since `.screen` made the read mark a two-writer field and `behind` an
agent-facing API — the general honesty pair over any traffic: no client
message moves `outSeq` (`onMsg_outSeq`: activity cannot be forged), and the
read mark never overtakes the counter (`run_lookSeq_le`), so
`behind = outSeq - lookSeq` is a real count over the daemon's whole life,
never a Nat-subtraction lie.
-/

/-- Pty output advances the counter by exactly one. -/
theorem outSeq_ptyOut (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.outSeq = s.outSeq + 1 := rfl

/-- Output while somebody is attached is seen as it happens; output with nobody attached that
adds lines to the history is not, and other output leaves what was unseen. This is the whole
mechanism behind the unread attention, `∙`. -/
theorem unseen_ptyOut (s : State) (chunk : List UInt8) :
    unseen (step s (.ptyOut chunk)).1 =
      (!(s.clients.any (·.attached)) &&
        (unseen s || (Terminal.Mediation.feed s.vt s.scan chunk).lines)) := by
  simp only [unseen, step]

/-- **A capture is a look.** The exact shape: the reply
is `Render.screenText` — the grid, never the ring — chunked and closed with
`.done`, and the ONLY state change is the read mark catching up, with what a look
clears. An exact equation, so any smuggled side effect (a vt touch, a label
change) breaks it. -/
theorem onMsg_screen (s : State) (c : Peer) :
    onMsg s c .screen =
      ({ s with
          lookSeq := s.outSeq, asking := false, notice := none, finished := none,
          unseenLines := false },
        outputMsgs c.id (Render.screenText s.vt) ++ [.send c.id .done]) := rfl

/-- …so after a capture nothing is unseen: "output arrived while nobody was
watching" is false of a session whose screen was just delivered. `.info`
deliberately has no such effect (`ls` polls every daemon), and `.history`
stays an export — the line is drawn at verbs that show the current screen. -/
theorem screen_marks_seen (s : State) (c : Peer) : unseen (onMsg s c .screen).1 = false := by
  simp [onMsg_screen s c, unseen]

/-- …and `behind` counts from the capture: zero at the moment of the look, so
what an agent reads later really is "output events since I captured". -/
theorem screen_behind_zero (s : State) (c : Peer) : behind (onMsg s c .screen).1 = 0 := by
  simp [onMsg_screen s c, behind]

/-- **No client message moves the output counter.** `outSeq` advances only on
`.ptyOut` — real child output — so no connection, whatever it sends, can
forge activity: `unseen`, `fresh` and `behind` can be *caught up* by a look
(attach, capture) but never inflated by traffic. -/
theorem onMsg_outSeq (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.outSeq = s.outSeq := by
  unfold onMsg detachEvery freshen
  grind

/-- The read mark never overtakes the counter through any message: every arm
leaves `lookSeq` alone or catches it up to `outSeq` (attach and capture — the
looks), and none touches `outSeq`. -/
theorem onMsg_lookSeq_le (s : State) (c : Peer) (m : Msg) (h : s.lookSeq ≤ s.outSeq) :
    (onMsg s c m).1.lookSeq ≤ (onMsg s c m).1.outSeq := by
  unfold onMsg detachEvery freshen
  grind

/-- One event keeps `behind` honest, whatever it is. -/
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

/-- **The unread counter over the daemon's whole life**: no event trace of any length —
adversarial clients, captures, attaches, hostile pty bytes, any interleaving —
makes the read mark overtake the output counter. `behind = outSeq - lookSeq`
is therefore a real count forever (a fresh daemon starts at `0 ≤ 0`), and the
agent loop "capture, then poll `behind`/`outseq`" rests on this rather than on
Nat subtraction clamping a lie to zero. -/
theorem run_lookSeq_le (s : State) (evs : List Event) (h : s.lookSeq ≤ s.outSeq) :
    (run s evs).1.lookSeq ≤ (run s evs).1.outSeq :=
  run_preserves s evs (P := fun s => s.lookSeq ≤ s.outSeq)
    (fun s ev _ hs => step_lookSeq_le s ev hs) h

/-! ## Isolation — one client cannot reach another client's state

The concurrency question, at the layer where it is answerable. The
daemon is single-threaded: `poll` reports several ready fds, the
runtime feeds each read to its connection's own framer, and `step` serializes
the `.msg` and `.malformed` events the framers release — so there are no data races by
construction. What remains is *interleaving*, and the hazard is cross-talk: could bytes from
client A corrupt client B's frame boundaries, or rewrite B's record?

It cannot: each connection's bytes feed its own framer, and `.msg id` and `.malformed id` touch
only client `id`'s record. Every other client's record is bit-identical afterwards, whatever
messages arrive (the framer's stream law, `Framer.run_stream`, supplies the per-connection half:
any split of A's stream yields the same messages in the same order).
-/

theorem client?_id {s : State} {id : Nat} {c : Peer} (h : s.client? id = some c) : c.id = id := by
  have hp := (List.find?_eq_some_iff_append.mp h).1
  simpa using hp

/-- Rewriting one element of a client list cannot change what a lookup
for a *different* id finds. -/
theorem find?_map_set (c : Peer) (other : Nat) (hne : other ≠ c.id) :
    ∀ (l : List Peer),
      (l.map (fun c' => if c'.id == c.id then c else c')).find? (·.id == other) =
        l.find? (·.id == other) := by
  intro l
  induction l <;> grind

/-- Dropping one client cannot change what a lookup for a different id
finds. -/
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

/-- One message from `c` other than a `detachAll`, which a writer's detaches every record, leaves
every other client's record alone. -/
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
    | exact Eq.trans (setClient_other h) (fresh _ rfl)

/-- …and so does a whole batch of them that holds no `detachAll`. -/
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

/-- Isolation: a message from one client other than a `detachAll`, which a writer's detaches
every record, cannot alter another client's record. Daemon-level concurrency safety is this, plus
the framer's per-connection ordering, plus single-threadedness. -/
theorem step_msg_isolates (s : State) (id : Nat) (m : Msg) {other : Nat} (h : other ≠ id)
    (kept : m ≠ .detachAll) : (step s (.msg id m)).1.client? other = s.client? other := by
  rw [step_msg, feedMsgs_other id _ _ h (by simpa using Ne.symm kept)]

/-- …nor can bytes its framer cannot read, which close its connection alone. -/
theorem step_malformed_isolates (s : State) (id : Nat) {other : Nat} (h : other ≠ id) :
    (step s (.malformed id)).1.client? other = s.client? other := by
  unfold step
  dsimp only
  split
  · rfl
  · obtain ⟨_, _, e⟩ := closeClient_fst s id
    rw [e]
    exact dropClient_other h

/-! ## Trace lift — the per-step theorems over the daemon's whole life

`run` folds the events actually consumed, including effect feedback; the runtime
pump chooses that trace and stops at exit. These theorems cover every such trace,
without asserting that queued events after exit are consumed. `run_preserves`
supplies the common induction; the exact fold law also pins state threading and
effect order.
-/

/-- `run` is exactly the effect-accumulating fold of `step` — state
threading and effect order both. Pins the definition: any deviation
(dropped effects, unthreaded state) breaks this. -/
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

/-- The daemon's composite invariant: everything the per-step theorems
preserve, as one predicate. -/
def WF (s : State) : Prop := Bounded s ∧ Terminal.Vt.Good s.vt

theorem step_wf (s : State) (ev : Event) (h : WF s) : WF (step s ev).1 :=
  ⟨step_bounded s ev h.1, step_vt_good s ev h.2⟩

/-- The bounds and the screen invariant over the daemon's whole life: no event trace of any
length — adversarial clients, hostile pty bytes, any interleaving — can
break the bounds or the screen invariant. -/
theorem run_wf (s : State) (evs : List Event) (h : WF s) : WF (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_wf s ev hs) h

/-- Isolation over a whole trace: one client's every message, however many, but a `detachAll`,
leaves every other client's record bit-identical. -/
theorem run_msgs_isolates (s : State) (id : Nat) (msgs : List Msg) {other : Nat} (h : other ≠ id)
    (kept : Msg.detachAll ∉ msgs) :
    (run s (msgs.map (Event.msg id))).1.client? other = s.client? other := by
  apply run_preserves _ _ (P := fun t => t.client? other = s.client? other) ?_ rfl
  intro t ev hev ht
  obtain ⟨m, mem, rfl⟩ := List.mem_map.mp hev
  rw [step_msg_isolates t id m h (fun e => kept (e ▸ mem))]
  exact ht

/-! ## Renderability lifted to the daemon's whole life

The emulator-level invariant is only useful if the *daemon's* terminal satisfies
it, for any event trace. A session does exactly three things to its `Vt`: feeds
it pty bytes (through the mediator, whose VT projection is `Vt.feed` —
`Mediation.feed_vt`), resizes it on attach or resize, and nothing else. Those are
precisely `LiveReachableVt`'s constructors, so the lift is an induction with no
new content — which is the point: the replay theorem may assume a *reachable*
grid without that assumption smuggling in a side condition.
-/

open Terminal.Vt (Live LiveReachableVt Renderable)

/-- The daemon's terminal is one a live session can hold. -/
def LiveVt (s : State) : Prop := LiveReachableVt s.vt

/-- `LiveVt` holds exactly when the terminal the state shows is one a live session can hold. -/
theorem liveVt_iff (s : State) : LiveVt s ↔ LiveReachableVt s.terminal := Iff.rfl

/-- One event keeps the terminal reachable. -/
theorem step_vt_live (s : State) (ev : Event) (h : LiveVt s) : LiveVt (step s ev).1 :=
  step_vt_preserves (P := LiveReachableVt) (fun _ cols rows hv => hv.resize cols rows)
    (fun _ bytes hv => hv.feed bytes) s ev h

/-- …and so does a trace of any length. -/
theorem run_vt_live (s : State) (evs : List Event) (h : LiveVt s) : LiveVt (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_vt_live s ev hs) h

/-- **The shape hypothesis, discharged at the daemon level.** Whatever a session
has been through — adversarial clients, hostile pty bytes, resizes, any
interleaving — the grid it holds is one `Render.restore` can express. -/
theorem run_vt_renderable (s : State) (evs : List Event) (h : LiveVt s) :
    Renderable (run s evs).1.vt := Terminal.Vt.renderable_of_liveReachable (run_vt_live s evs h)

/-- A fresh boot through `State.boot`, the one door the runtime walks through,
satisfies the hypothesis, so the statement above is not conditional in practice. -/
theorem liveVt_boot (cols rows : Nat) (ls mk : List (String × String)) :
    LiveVt (State.boot (Vt.Vt.init cols rows) ls mk) := Live.init cols rows

/-! ## Resume at the daemon — the other door into `State.boot`

`liveVt_boot` covers a *fresh* boot. `Linger/Session/WorldCode/Daemon.lean` has a second
source for the `vt0` it boots with:

```
let vt0 := Linger.Session.bootVt (restore.map (·.1))
```

where `restore` is what the daemon recovered, as `Linger.App.Recovery.decide` answers from the
name's checkpoint file — `ck.vt` for a
`Checkpoint.loadBytes bytes = some ck`, which `Checkpoint.loadBytes_eq` turns into
`Checkpoint.load bytes.data.toList = some ck`. The decoder's `ofDecoded` rung says `LiveVt`
of that half (`Checkpoint.loadBytes_live`), and the claims below carry it through the
daemon's life. The shape to mirror is `boot_wf`/`run_boot_wf`
in the next section: a door lemma per source, one hypothesised whole-life claim, and
then the hypothesis-free form over the term the daemon actually computes. -/

/-- **The resume door.** A daemon booting from any byte string that loads at all holds a
state a live session can hold. `Checkpoint.load_live` is the whole content; what this adds
is that `State.boot` does not disturb it — the `take maxFields` `boot` performs touches the
labels, never the `Vt`. -/
theorem liveVt_boot_of_load {l : List UInt8} {c : Checkpoint.Ckpt Vt.Vt}
    (h : Checkpoint.load l = some c) (ls mk : List (String × String)) :
    LiveVt (State.boot c.vt ls mk) := Checkpoint.load_live h

/-- **`Daemon.lean`'s `vt0`, as a pure function of the bytes on disk.** The runtime writes

```
let vt0 := Linger.Session.bootVt (restore.map (·.1))
```

with `restore` from the daemon's recovery (`Linger.App.Recovery.decide`), whose `some` case is
`(ck.vt, …)` for a `Checkpoint.loadBytes bytes = some ck`; it is `none` for a missing file when a
new session may start, bytes that do not decode (torn write, foreign tag, corrupt payload) start
nothing, and an existing file that cannot be read throws before the boot. So this is that
expression with the `IO` peeled off, and `b` ranges over every byte string that could be on
disk; for bytes that do not decode it is the fresh screen, though the daemon then boots none.

**Named rather than inlined**, for the reason `Vt.decodedOk` and `stripMagic` are named:
the two claims below repeat it six times between them and would be unreadable spelled out.
The daemon calls `bootVt` itself, so the model and the runtime share the fallback by
construction: `scripts/gates.sh` ties the daemon's call. -/
def resumeVt (b : ByteArray) : Vt.Vt := bootVt ((Checkpoint.loadBytes b).map (·.vt))

/-- **Both doors, in one step.** `bootVt`'s two branches are exactly the daemon's two
sources for `vt0`: `none` is a fresh `Vt.init 80 24`, `some` is a decoded checkpoint. This
is where the `ofDecoded` rung is load-bearing — the `some` branch has no other witness.
Stated over `bootVt` itself, the term `Daemon.lean` calls. -/
theorem liveReachableVt_resumeVt (b : ByteArray) :
    Terminal.Vt.LiveReachableVt (bootVt ((Checkpoint.loadBytes b).map (·.vt))) := by
  unfold bootVt
  rcases hl : Checkpoint.loadBytes b with - | c
  · exact Live.init 80 24
  · exact Checkpoint.loadBytes_live hl

/-- **A live terminal over the daemon's whole life, from either door.** The `LiveVt` analogue
of `run_boot_wf`: whatever a session has been through — adversarial clients, hostile pty
bytes, resizes, any interleaving — its terminal is still one a live session can hold,
whether it booted fresh (`liveVt_boot`) or resumed (`liveVt_boot_of_load`). -/
theorem run_boot_vt_live (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (h : Terminal.Vt.LiveReachableVt vt) :
    LiveVt (run (State.boot vt labels metaKv) evs).1 := run_vt_live _ _ h

/-- **The screen's shape, made structural.** Every state the daemon can *possess*
— every state reachable from any boot, which by the `State` seal is all of them — has a
grid `Render.restore` can express and a tab ruler the width of it.

Stated as one theorem rather than as a chain for a reader to assemble: `run_vt_renderable`
needs `LiveVt s`, which for a decoded `vt0` comes from the resume door. `TabsOk` rides along
because it is the second hypothesis `Render.restore_tabs_any` and `Resume.resume_tabs` ask
for and `Renderable` does not carry. -/
theorem run_boot_vt_shape (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (h : Terminal.Vt.LiveReachableVt vt) :
    Renderable (run (State.boot vt labels metaKv) evs).1.vt ∧
      Terminal.Vt.TabsOk (run (State.boot vt labels metaKv) evs).1.vt :=
  ⟨Terminal.Vt.renderable_of_liveReachable (run_boot_vt_live vt labels metaKv evs h),
    Terminal.Vt.tabsOk_of_liveReachable (run_boot_vt_live vt labels metaKv evs h)⟩

/-- **The same claim with no hypothesis at all, over the term the daemon computes.** `b` is
an arbitrary `ByteArray` — a corrupt file, a truncated one, a hostile one, or a real
checkpoint — and `resumeVt b` is `Daemon.lean`'s `vt0`. Both doors are the two branches of
`bootVt`, so this is the whole of "every screen the daemon can possess is one the emitter
can repaint, and every ruler is the width of its screen", quantified over every byte string
that could be on disk and every event trace.

The `some` branch rests on the `ofDecoded` rung, its only `LiveVt` witness. -/
theorem run_resume_vt_shape (b : ByteArray) (labels metaKv : List (String × String))
    (evs : List Event) :
    Renderable (run (State.boot (resumeVt b) labels metaKv) evs).1.vt ∧
      Terminal.Vt.TabsOk (run (State.boot (resumeVt b) labels metaKv) evs).1.vt :=
  run_boot_vt_shape _ labels metaKv evs (liveReachableVt_resumeVt b)

/-- **The checkpoint round trip across a *second* reboot.** The checkpoint a resumed session
writes loads back exactly, for any bytes it was resumed from and any trace it then ran.
`Checkpoint.load_save`'s three hypotheses are discharged in one step by the same reachability
(`Checkpoint.loadBytes_saveBytes_live`), which is the point: reboot-resume is idempotent
rather than one-shot.

The `.quiesce` on the right is content, not decoration — the round trip is exact *modulo*
the parser state a checkpoint deliberately forgets (`Checkpoint.wVt`). A poll boundary
can split an escape or UTF-8 sequence, so it does not establish parser quiescence. -/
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

/-! ## The bounds at the door — boot is well-formed, so every daemon state is

With the constructor private, `State.boot` is the only
way a `State` comes to exist outside this module's friends, and `step` the
only way forward — so `boot_wf ∘ run_wf` stops being "the invariant holds if
the runtime starts politely" and covers every state the daemon can possess.
The labels conjunct is what `boot`'s `take` buys: without it, a corrupt
checkpoint's label list would boot straight past `maxFields` and `Bounded` would
be false of a resumed daemon. The `Good vt`
hypothesis is honest: a fresh boot has `Good (Vt.init …)`, and the resume
path's decoded emulator carries it from the checkpoint theorems' side. -/

theorem boot_wf (vt : Vt.Vt) (labels metaKv : List (String × String)) (h : Terminal.Vt.Good vt) :
    WF (State.boot vt labels metaKv) := ⟨⟨Nat.zero_le _, List.length_take_le _ _, trivial⟩, h⟩

/-- **Well-formedness made structural**: every state reachable from any boot —
which, by the seal, is every state the daemon can possess — is well-formed,
whatever the trace: adversarial clients, hostile pty bytes, forged
checkpoints' label lists, any interleaving. -/
theorem run_boot_wf (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event)
    (h : Terminal.Vt.Good vt) :
    WF (run (State.boot vt labels metaKv) evs).1 := run_wf _ _ (boot_wf vt labels metaKv h)

/-- **Only the size owner resizes the pty** — as a theorem rather than a
convention. `resizeOwned` emits a `resizePty` only for the client the size-ownership
cascade (`sizeOwner`: the newest attached writable client whose terminal has a size) actually
selected — a watcher or an older mirror never moves the pty out from under the active
user. -/
theorem resizeOwned_owner_only (s : State) (c : Peer) :
    (resizeOwned s c).2 ≠ [] → (sizeOwner s).any (·.id == c.id) = true := by
  intro hne
  unfold resizeOwned at hne
  split at hne
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact h.2
  · exact (hne rfl).elim

/-- A resize emits at most one effect, using the resulting emulator dimensions. -/
theorem resize_snd_eq_nil_or (s : State) (cols rows : UInt32) :
    (resize s cols rows).2 = [] ∨
      (resize s cols rows).2 =
        [.resizePty (UInt32.ofNat (resize s cols rows).1.vt.colCount)
            (UInt32.ofNat (resize s cols rows).1.vt.rowCount)] := by
  unfold resize
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The conversion to the syscall's integer representation loses no geometry:
the effective dimensions are clamped before they become a pty effect. -/
theorem resize_agrees (s : State) (cols rows ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (resize s cols rows).2) :
    ec.toNat = (resize s cols rows).1.vt.colCount ∧
      er.toNat = (resize s cols rows).1.vt.rowCount := by
  revert h
  unfold resize
  split
  · simp
  · intro h
    simp only [List.mem_singleton, Effect.resizePty.injEq] at h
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

/-- The actual message handler preserves the geometry correspondence on every
path; restoration bytes and replies cannot introduce another resize effect. -/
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

/-- Equal effective dimensions preserve the entire state, including region,
tabs and the checkpoint's dirty bit. -/
theorem resize_same_effective (s : State) (cols rows : UInt32)
    (hsame :
      (s.vt.colCount == Vt.clampDim cols.toNat && s.vt.rowCount == Vt.clampDim rows.toNat) = true) :
    resize s cols rows = (s, []) := by simp only [resize, hsame, Bool.or_true, ite_true]

/-- Every actual geometry change schedules persistence, even in a quiet session. -/
theorem resize_changed_dirty (s : State) (cols rows : UInt32)
    (h : (resize s cols rows).1.vt ≠ s.vt) : (resize s cols rows).1.dirty = true := by
  unfold resize at *
  split <;> simp_all

/-- All successful label changes schedule persistence; rejected messages leave
the store alone and cannot satisfy the premise. -/
theorem onMsg_labels_changed_dirty (s : State) (c : Peer) (m : Msg)
    (h : (onMsg s c m).1.fields ≠ s.fields) : (onMsg s c m).1.dirty = true := by
  unfold onMsg detachEvery freshen at *
  grind

/-! ## Size ownership — a control resize never overrides an attached client that sizes it

`linger resize` lets an agent size a *detached* session
so wrap is deterministic before a capture. The size-owner rule extends rather than
bends: an attached client that sizes the session always wins, and the refusal is loud — an
agent must not believe a size it never got. -/

/-- **The invariant.** While anybody attached owns the size, a control resize
changes nothing — not the emulator, not the pty — and says so. -/
theorem controlResize_never_overrides (s : State) (c : Peer) (cols rows : UInt32)
    (h : (sizeOwner s).isSome = true) :
    controlResize s c cols rows =
      (s, [.send c.id (.err "an attached client owns the size".toUTF8.toList)]) := by
  unfold controlResize
  rw [ite_eq_left h]

/-- With nobody to fight, a genuine new size applies: exactly one `resizePty`
at the effective size, the emulator resized with it, then `.done`. -/
theorem controlResize_applies (s : State) (c : Peer) (cols rows : UInt32)
    (hown : (sizeOwner s).isSome = false) (hnz : (cols == 0 || rows == 0) = false)
    (hdiff :
      ((s.vt.colCount == cols.toNat && s.vt.rowCount == rows.toNat) ||
          (s.vt.colCount == Vt.clampDim cols.toNat && s.vt.rowCount == Vt.clampDim rows.toNat)) =
        false) :
    controlResize s c cols rows =
      ({ s with
          vt := s.vt.resize cols.toNat rows.toNat, dirty := true },
        [.resizePty (UInt32.ofNat (s.vt.resize cols.toNat rows.toNat).colCount)
            (UInt32.ofNat (s.vt.resize cols.toNat rows.toNat).rowCount),
          .send c.id .done]) := by
  unfold controlResize
  rw [ite_eq_right (by simp [hown]), ite_eq_right (by simp [hnz])]
  simp only [resize, hdiff, Bool.false_eq_true, ite_false]
  rfl

/-- The same-size branch is inert on purpose: the emulator — scroll region and
tab ruler included — is untouched, as `Vt.resize` leaves it at the same size, no pty
resize is sent, and the reply is still `.done`: idempotent success, the pty already IS that
size. -/
theorem controlResize_same_size (s : State) (c : Peer) (cols rows : UInt32)
    (hown : (sizeOwner s).isSome = false) (hnz : (cols == 0 || rows == 0) = false)
    (hsame : (s.vt.colCount == cols.toNat && s.vt.rowCount == rows.toNat) = true) :
    controlResize s c cols rows = (s, [.send c.id .done]) := by
  unfold controlResize
  rw [ite_eq_right (by simp [hown]), ite_eq_right (by simp [hnz])]
  simp only [resize, hsame, Bool.true_or, ite_true]
  rfl

/-- The `.resize` arm routes a non-attached connection's request, before the session ended, to the
stage above, its record kept as it was, so the three claims are about what the daemon actually
runs. -/
theorem onMsg_resize_control (s : State) (c : Peer) (cols rows : UInt32) (hc : c.attached = false)
    (unended : s.ended = none) : onMsg s c (.resize cols rows) = controlResize s c cols rows := by
  unfold onMsg
  simp [hc, unended]

/-- **Every control resize answers the requester** — `.done` or `.err`, never
silence. The three shape theorems above each show a reply *under their guard*;
this is the guard-free totality that makes the reply a contract: the branches
are exhaustive, so a future branch that silently drops (the attached path's
`(s, [])` shape) cannot appear here without failing this. It is the pure half
of the no-hang story — `Client.drainReplies` with `Client.replySilenceMs` owns
the other half, against daemons that predate the verb entirely. -/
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

/-! ## A sender's record

Rewriting a client's record makes it the record its identifier finds, and a resize keeps the
roster. -/

theorem find?_map_set_self (c : Peer) :
    ∀ (l : List Peer),
      (l.find? (·.id == c.id)).isSome →
        (l.map (fun c' => if c'.id == c.id then c else c')).find? (·.id == c.id) = some c := by
  intro l
  induction l <;> grind

/-- A rewrite of records that keeps their identifiers finds, under each identifier, the rewrite of
the record found before. -/
theorem find?_map_ids {f : Peer → Peer} (hf : ∀ c, (f c).id = c.id) (id : Nat) :
    ∀ l : List Peer, (l.map f).find? (·.id == id) = (l.find? (·.id == id)).map f
  | [] => rfl
  | c :: l => by cases h : c.id == id <;> simp [hf, h, find?_map_ids hf id l]

/-- Counting a drop rewrites only the count of the record its identifier finds. -/
theorem client?_countDrop (s : State) (i n id : Nat) :
    (s.countDrop i n).client? id =
      (s.client? id).map fun c =>
        if c.id == i then { c with dropped := min (c.dropped + n) Peer.droppedCap } else c :=
  find?_map_ids (fun c => by split <;> rfl) id s.clients

/-- Rewriting a client's record makes it the record its id finds. -/
theorem client?_setClient {s : State} {c c0 : Peer} (h : s.client? c.id = some c0) :
    (s.setClient c).client? c.id = some c := by
  unfold State.client? at h
  exact find?_map_set_self c s.clients (by simp [h])

theorem resize_clients (s : State) (cols rows : UInt32) :
    (resize s cols rows).1.clients = s.clients := by
  unfold resize; split <;> rfl

/-! ### Focus follows typing -/

/-- A resize by the size owner changes the terminal's geometry, never the roster or the modes
the program set but a synchronized update, which a change of size closes. -/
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

/-- Attaching a record that can type, under an identifier the roster holds, focuses the session. -/
theorem focused_setClient {s : State} {c c0 : Peer} (h : s.client? c.id = some c0)
    (ha : c.attached = true) (hs : c.mode = .writable) : (s.setClient c).focused = true := by
  have h1 := client?_setClient (c := c) h
  unfold State.client? at h1
  simp only [State.focused, List.any_eq_true]
  exact ⟨c, List.mem_of_find?_eq_some h1, by simp [ha, hs]⟩

/-- **Focus follows typing**: when a writable client attaches to a session nobody could type
into, before the session ended, whatever its terminal's size, a program that enabled focus
reporting hears that it gained focus. -/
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

/-- …and when the last client that could type leaves, the program hears that it lost focus. -/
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

/-- A program that did not enable focus reporting never hears a focus report, whoever attaches
or leaves. -/
theorem focusEffects_off (typist before : Bool) (s : State)
    (h : s.vt.getModes.focusEvents = false) : focusEffects typist before s = [] := by
  unfold focusEffects
  rw [h]
  simp

/-- Making a connection the one active last finds its record by its identifier, at its new place
in the activity order. -/
theorem freshen_found {s : State} {c c' : Peer} (hc : s.client? c.id = some c)
    (same : c'.id = c.id) : (freshen s c').1.client? c.id = some { c' with seq := s.nextSeq } := by
  rw [freshen_client?]
  have found :=
    client?_setClient (s := s) (c := { c' with seq := s.nextSeq }) (by simpa [same] using hc)
  simpa [same] using found

/-- Rewriting a record that a state finds by its identifier finds the rewrite. -/
theorem client?_setClient_of {t : State} {p c' : Peer} {id : Nat} (same : p.id = id)
    (found : t.client? id = some c') : (t.setClient p).client? id = some p := by
  subst same
  exact client?_setClient found

/-- The sender's record after one message: still a record its identifier finds. -/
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
  | input bytes =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc⟩
    · split
      · exact ⟨c, hc⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl)⟩
        · exact ⟨_, client?_setClient_of rfl hc⟩
  | keys ks =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc⟩
    · split
      · exact ⟨c, hc⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl)⟩
        · exact ⟨_, client?_setClient_of rfl hc⟩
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

/-! ## Listing integrity — a listing record cannot be forged

`Status.name_clean` proves the *status* column carries neither framing byte, which is
what lets the porcelain be tab-separated with no escaping pass. This is the same
promise for every **other** column.

`.labelSet` applies no filter and `linger set` passes a value through, so a label value
containing a newline, as `linger set s x=$'a\nstatus\tlive'` sets, would otherwise forge an
extra record: a `status`/`state` pair in the listing that `Status.classify`'s consumers would
read as the session's state. The guard is at the **emit site**, which is why the claims
below need no hypothesis about where a field came from.

`infoText` builds `List UInt8` directly, which is what makes them provable at all: a
`String` does not reduce in the kernel — the argument
`packages/terminal/Terminal/CoreCode/Render.lean`'s header makes, and the reason `Render.history`'s
`rowText` is built on `List UInt8`, which earns it `history_framing`/`history_lines`.
`Verify/Coverage.lean` classifies emitted streams. -/

/-- Scrubbed glyph bytes are ≥ 0x20, so neither framing byte can come out of a key or
a value. `Render.utf8s` maps a C0 control — tab and newline included — to U+FFFD. -/
theorem utf8s_no_frame (cs : List Char) : ∀ b ∈ Render.utf8s cs, b ≠ 0x09 ∧ b ≠ 0x0A := by
  intro b hb
  obtain ⟨hge, -⟩ := Render.utf8s_no_ctl cs b hb
  exact
    ⟨fun he => by
      rw [he] at hge; exact absurd hge (by decide), fun he => by
      rw [he] at hge; exact absurd hge (by decide)⟩

/-- **Every byte of a listing is a framing byte or printable content.** -/
theorem infoText_framing (s : State) :
    ∀ b ∈ infoText s, b = 0x09 ∨ b = 0x0A ∨ (0x20 ≤ b ∧ b ≠ 0x7F) := by
  intro b hb
  simp only [infoText, List.mem_flatMap, List.mem_append, List.mem_singleton] at hb
  grind [Render.utf8s_no_ctl]

/-- **`info` text, character by character**: every reply byte belongs to the UTF-8 encoding
of a field separator, a record terminator or a codepoint that is no C0 control, DEL or C1
control. `infoText_framing` is the byte-level half, which an encoded C1 control satisfies. -/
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

/-- The UTF-8 linger writes of a key's or a value's characters is that of each of them scrubbed
(`Render.scrub`). -/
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

/-- **A session's `info` text is its record's** (`Info.text`): a line of each field the answer
lists, in order, its key and value scrubbed, in UTF-8. -/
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

/-- **One record per field, structurally.** As many newlines as fields and as many tabs
as fields — so a field *cannot* forge a record, however it was set. This is the
anti-forgery claim: an injected newline would make the newline count exceed the field
count, and `Remote.parseRecord` reads one record per line. -/
theorem infoText_records (s : State) :
    (infoText s).count 0x0A = (infoFields s).length ∧
      (infoText s).count 0x09 = (infoFields s).length := by
  unfold infoText
  exact ⟨count_frame (infoFields s) 0x0A (Or.inr rfl), count_frame (infoFields s) 0x09 (Or.inl rfl)⟩

/-! ## Chunking at the session layer — what a client receives is what was sent

The wire's round trip composed with re-chunking invariance (`decode_encode_chunked`) says the
*transport* is invisible:
any re-chunking of an encoded stream decodes to exactly that stream. The session does its own
framing on top of that — `outputMsgs` splits a payload into ≤ 64 KiB `output` frames, with
`frames`, which cuts no UTF-8 character and no OSC that fits a frame
(`Linger/Session/Proofs/Frames.lean`).

Two claims, and they are the two properties the runtime depends on: the split loses
nothing (so program output, a capture and a history export arrive whole) and no frame exceeds
the cap (so `Msg.WF` holds of what the daemon actually sends). -/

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

/-- Cutting a nonempty list gives no empty piece. -/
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

/-- The payloads of the frames `outputMsgs` produces are exactly its bytes' `frames`.

Factored out because *both* claims below have to be stated about `outputMsgs` rather
than about its chunker, and the break-verify is what showed why: a bound stated on
the chunker does not notice `outputMsgs` changing its chunk size —
doubling it left such a claim green. That is the difference between a claim about the
code and a claim sitting next to it. -/
theorem outputMsgs_payloads (id : Nat) (bs : List UInt8) :
    (outputMsgs id bs).filterMap
        (fun e =>
          match e with
          | .send _ (.output c) => some c
          | _ => none) =
      frames bs := by
  simp [outputMsgs, List.filterMap_map, Function.comp_def]

/-- **The session's framing loses nothing.** Concatenating the payloads of the frames
`outputMsgs` produces gives back exactly the ordinary output bytes it was handed.
Replay has its own incremental cursor with the same exact concatenation promise. -/
theorem outputMsgs_faithful (id : Nat) (bs : List UInt8) :
    ((outputMsgs id bs).filterMap
          (fun e =>
            match e with
            | .send _ (.output c) => some c
            | _ => none)).flatten =
      bs := by
  rw [outputMsgs_payloads id bs]
  exact Frames.frames_flatten bs

/-- **…and no frame exceeds the cap**, which is what makes every `output` message the
daemon sends well-formed by `Msg.WF`'s payload bound. -/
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

/-- The frames presentation bytes are sent in are output frames of them (`Output.Frames`): their
payloads give the bytes, each nonempty and at most 64 KiB, with no cut within a UTF-8 character
or an OSC that fits one. -/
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

/-- With no connection attached during a string, a broadcast sends nobody what it would send a
joiner. -/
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

/-- **Output reaches the terminal and every attached client, exactly**: before the session ended, a
chunk of program output feeds the session's terminal exactly that chunk, writes the program the
replies its queries ask, then sends every client attached to the session, writable or read-only,
in roster order, the same frames, whose payloads are, in order, exactly the bytes the mediator
releases, each nonempty and at most `outputChunk` bytes, 64 KiB, with no cut between two within a
UTF-8 character or an OSC that fits one (`Output.Frames`), but to each client that attached while
the scanner passed a string (`Peer.joined`) the same frames of what the mediator releases outside
it (`Output.outside`), and asks for nothing else. -/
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

/-- The cap is inclusive, with exactly one completion after all info chunks, and the count of
the connection's dropped input, when there is one, before them. -/
theorem infoMsgs_accepted (id : Nat) (bs : List UInt8) (dropped : Nat)
    (h : bs.length ≤ infoReplyCap) :
    infoMsgs id bs dropped =
      Effect.dropsTold id dropped ++
        ((chunksOf outputChunk bs).map (fun c => .send id (.infoReply c)) ++ [.send id .done]) := by
  simp only [infoMsgs, Nat.not_lt.mpr h, ite_false]

/-- Overflow is refused before any prefix or completion can escape, after the count of the
connection's dropped input, when there is one. -/
theorem infoMsgs_refused (id : Nat) (bs : List UInt8) (dropped : Nat)
    (h : infoReplyCap < bs.length) :
    infoMsgs id bs dropped = Effect.dropsTold id dropped ++ [.send id (.err Wire.infoRefusal)] := by
  simp only [infoMsgs, h, ite_true]

/-- The refusal of an `info` past the cap fits one output chunk. -/
theorem infoRefusal_length : Wire.infoRefusal.length ≤ outputChunk := by
  rw [Wire.infoRefusal, Wire.toUTF8_length]
  decide

theorem infoMsgs_payloads (id : Nat) (bs : List UInt8) (dropped : Nat)
    (h : bs.length ≤ infoReplyCap) :
    (infoMsgs id bs dropped).filterMap
        (fun e =>
          match e with
          | .send _ (.infoReply c) => some c
          | _ => none) =
      chunksOf outputChunk bs := by
  rw [infoMsgs_accepted id bs dropped h]
  unfold Effect.dropsTold
  split <;> simp [List.filterMap_map, Function.comp_def]

/-- Concatenation preserves every encoded byte, including records spanning frames. -/
theorem infoMsgs_faithful (id : Nat) (bs : List UInt8) (dropped : Nat)
    (h : bs.length ≤ infoReplyCap) :
    ((infoMsgs id bs dropped).filterMap
          (fun e =>
            match e with
            | .send _ (.infoReply c) => some c
            | _ => none)).flatten =
      bs := by
  rw [infoMsgs_payloads id bs dropped h]
  exact chunksOf_flatten outputChunk bs

/-- Every emitted frame, including an error, fits both the chunk and wire bounds. -/
theorem infoMsgs_bounded (id : Nat) (bs : List UInt8) (dropped dest : Nat) (m : Msg)
    (h : Effect.send dest m ∈ infoMsgs id bs dropped) :
    dest = id ∧ m.payload.length ≤ outputChunk ∧ m.WF := by
  have hcap : outputChunk ≤ Wire.maxPayload := by decide
  unfold infoMsgs at h
  rcases List.mem_append.mp h with h | h
  · unfold Effect.dropsTold at h
    split at h
    · simp at h
    · simp only [List.mem_singleton, Effect.send.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have four : (Msg.dropped (UInt32.ofNat (min dropped Peer.droppedCap))).payload.length = 4 :=
        rfl
      refine ⟨rfl, ?_, ?_, trivial⟩
      · rw [four]
        decide
      · rw [four]
        decide
  · split at h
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

/-- Carry the bounds through the actual info arm that the daemon executes. -/
theorem onMsg_info_bounded (s : State) (c : Peer) (dest : Nat) (m : Msg)
    (h : Effect.send dest m ∈ (onMsg s c .info).2) :
    dest = c.id ∧ m.payload.length ≤ outputChunk ∧ m.WF := by
  rw [onMsg_info s c] at h
  generalize infoText s = bytes at h
  exact infoMsgs_bounded c.id bytes c.dropped dest m h

/-- An accepted info request delivers the complete serialized fields and labels. -/
theorem onMsg_info_faithful (s : State) (c : Peer) (h : (infoText s).length ≤ infoReplyCap) :
    (((onMsg s c .info).2).filterMap
          (fun e =>
            match e with
            | .send _ (.infoReply chunk) => some chunk
            | _ => none)).flatten =
      infoText s := by
  rw [onMsg_info s c]
  generalize infoText s = bytes at h ⊢
  exact infoMsgs_faithful c.id bytes c.dropped h

/-! ## What a session shows

The observations the headline theorems read, pinned for `Challenge.lean`: what a daemon boots
with, how `run` composes single events and finds a client, and what connecting, closing and pty
output do to them. -/

/-- A daemon boots with the terminal its checkpoint restored, or a fresh 80×24 one, no clients,
the first `maxFields` of its restored fields that are the record's own, and an idle scanner. -/
theorem boot_observed (vt : Vt.Vt) (fields metaKv : List (String × String)) :
    bootVt none = Vt.Vt.init 80 24 ∧
      bootVt (some vt) = vt ∧
      (State.boot vt fields metaKv).terminal = vt ∧
      (State.boot vt fields metaKv).peers = [] ∧
      (State.boot vt fields metaKv).fieldList = (fields.filter (recordField ·.1)).take maxFields ∧
      (State.boot vt fields metaKv).scanner = .ground := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `run` handles a trace one event at a time, and a client's record is the first in the
roster with its identifier. -/
theorem run_observed (s : State) (ev : Event) (evs : List Event) (id : Nat) :
    run s [] = (s, []) ∧
      run s (ev :: evs) =
        ((run (run s [ev]).1 evs).1, (run s [ev]).2 ++ (run (run s [ev]).1 evs).2) ∧
      s.client? id = s.peers.find? (·.id == id) := by
  refine ⟨rfl, ?_, rfl⟩
  simp [run]

/-- Tracing events through `step` is `run`: the headline theorems' fold over the transition
the driver calls is the one the session theorems are stated over. -/
theorem trace_step (s : State) (evs : List Event) : trace step s evs = run s evs := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih => simp only [trace, run, ih]

/-- Events that end nothing leave a session that has not ended unended. -/
theorem trace_unended_from (s : State) (unended : s.ended = none) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) : (trace step s evs).1.ended = none := by
  rw [trace_step]
  exact
    run_preserves _ evs (P := (·.ended = none))
      (fun s ev member h => step_unended s ev h (quiet ev member)) unended

/-- A booted session has not ended, and events that end nothing leave it so. -/
theorem trace_unended (vt : Vt.Vt) (fields metadata : List (String × String)) (evs : List Event)
    (quiet : ∀ e ∈ evs, (e.ends true).isNone) :
    (trace step (State.boot vt fields metadata) evs).1.ended = none :=
  trace_unended_from _ rfl evs quiet

/-- A connection joins a booted session's roster as a fresh record, and a booted session holds
no record: the witness that input isolation rejects a session that forgets its clients. -/
theorem connected_client_witness :
    (trace step (State.boot (Vt.Vt.init 1 1) [] []) [.connected 1]).1.client? 1 = some { id := 1 } ∧
      (State.boot (Vt.Vt.init 1 1) [] []).client? 1 = none := ⟨rfl, rfl⟩

/-- Closing a connection removes every record with its identifier. -/
theorem closeClient_clients (s : State) (id : Nat) :
    (closeClient s id).1.clients = s.clients.filter (·.id != id) := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

/-- After a close, no record has the closed identifier. -/
theorem closeClient_client? (s : State) (id : Nat) : (closeClient s id).1.client? id = none := by
  simp only [State.client?, closeClient_clients, List.find?_eq_none, List.mem_filter]
  intro c hc
  simpa using hc.2

/-- A new connection the session has room for joins the end of the roster as a fresh record, and
one past `maxClients` is closed without joining; a connection already open stays as it was; a
closed connection leaves no record; pty output reaches the terminal byte for byte; and a lone ESC
from the child puts an idle scanner inside an escape sequence. -/
theorem events_observed (s : State) (id : Nat) (chunk : List UInt8) :
    (s.client? id = none →
        s.peers.length < maxClients → (run s [.connected id]).1.peers = s.peers ++ [{ id }]) ∧
      (s.client? id = none →
        maxClients ≤ s.peers.length →
        (run s [.connected id]).1.peers = s.peers ∧ Effect.close id ∈ (run s [.connected id]).2) ∧
      ((s.client? id).isSome = true → run s [.connected id] = (s, [])) ∧
      (run s [.closed id]).1.client? id = none ∧
      (run s [.ptyOut chunk]).1.terminal = s.terminal.feed chunk ∧
      (s.scanner = .ground → (run s [.ptyOut [0x1B]]).1.scanner = .esc) := by
  refine ⟨fun fresh h => ?_, fun fresh h => ?_, fun h => ?_, ?_, ?_, fun h => ?_⟩
  · simp [run, State.peers, step_connected_admitted s id fresh h]
  · simp [run, State.peers, step_connected_refused s id fresh h]
  · simp [run, step_connected_open s id h]
  · simpa [run, step] using closeClient_client? s id
  · simp [run, State.terminal, step_ptyOut_vt]
  · simp only [State.scanner] at h
    simp [run, State.scanner, step_ptyOut_scan, Mediation.feed, h, Mediation.Scan.advance,
      Mediation.Scan.resumed, Mediation.Scan.step, Mediation.Scan.folds, Mediation.Scan.stepLow,
      Mediation.groundStep, Mediation.ESC]

/-! ## Connections that attached during a string -/

/-- **While the scanner passes no string, no connection is marked as attached during one**
(`Peer.joined`): a state marks a connection only while its scanner passes a string. -/
def Gated (s : State) : Prop := Output.passes s.scan = false → ∀ c ∈ s.clients, c.joined = false

/-- A boot holds no connection. -/
theorem boot_gated (vt : Vt.Vt) (fields metaKv : List (String × String)) :
    Gated (State.boot vt fields metaKv) := fun _ _ => nofun

/-- A disconnect leaves the scanner as it was. -/
theorem closeClient_scan (s : State) (id : Nat) : (closeClient s id).1.scan = s.scan := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

/-- A disconnect keeps the marks of the records it leaves. -/
theorem closeClient_gated (s : State) (id : Nat) (g : Gated s) : Gated (closeClient s id).1 := by
  intro quiet c mem
  rw [closeClient_scan] at quiet
  rw [closeClient_clients, List.mem_filter] at mem
  exact g quiet c mem.1

/-- Counting a drop keeps every mark. -/
theorem countDrop_gated {s : State} (g : Gated s) (id bytes : Nat) :
    Gated (s.countDrop id bytes) := by
  intro quiet c mem
  simp only [State.countDrop, List.mem_map] at mem
  obtain ⟨c', mem, rfl⟩ := mem
  split
  · exact g quiet c' mem
  · exact g quiet c' mem

/-- Rewriting a record with one that is not marked keeps every record unmarked. -/
theorem setClient_unjoined {s : State} {c : Peer} (h : ∀ r ∈ s.clients, r.joined = false)
    (hc : c.joined = false) : ∀ r ∈ (s.setClient c).clients, r.joined = false := by
  intro r mem
  simp only [State.setClient, List.mem_map] at mem
  obtain ⟨r, mem, rfl⟩ := mem
  split
  · exact hc
  · exact h r mem

/-- While the scanner passes no string, a message marks no record: an attach marks its connection
only while the scanner passes one. -/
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
    | exact setClient_unjoined (setClient_unjoined h (by exact hc)) (by exact hc)
    |
      exact fun r mem => by
        obtain ⟨r0, mem0, rfl⟩ := List.mem_map.mp mem
        exact h r0 mem0

/-- An event keeps a connection marked only while the scanner passes a string: an attach marks
its connection while the scanner passes one, a chunk of output keeps a mark while the string goes
on through it, and an ending clears every mark. -/
theorem step_gated (s : State) (ev : Event) (g : Gated s) : Gated (step s ev).1 := by
  unfold step
  split
  · -- connected: a new connection is unmarked
    split
    · exact g
    split
    · exact g
    · intro quiet c mem
      rcases List.mem_append.mp mem with mem | mem
      · exact g quiet c mem
      · rw [List.mem_singleton.mp mem]
  · -- msg
    split
    · exact g
    · rename_i c hfind
      intro quiet
      rw [onMsg_scan] at quiet
      exact onMsg_unjoined s c _ (g quiet) (g quiet c (client?_mem hfind)) quiet
  · -- malformed
    split
    · exact g
    · exact closeClient_gated s _ g
  · exact closeClient_gated s _ g
  · -- ptyOut: a mark stays only while the string goes on through the chunk
    intro quiet r mem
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
  · exact countDrop_gated g _ _

/-- …and so does every trace from a state that marks a connection only so. -/
theorem run_gated (s : State) (evs : List Event) (g : Gated s) : Gated (run s evs).1 :=
  run_preserves s evs (fun s ev _ hs => step_gated s ev hs) g

/-! ## Read-only clients

A client that attached read-only is a watcher, whatever its terminal's size. Whatever messages it
sends, however many, leave the terminal and the labels alone, and every effect they cause is a
message to it, its own disconnection or a checkpoint: it can look and leave, and nothing else.
Its records stay watchers' across the trace: no message detaches it or makes it writable, and
bytes its framer cannot read remove every record with its identifier. -/

/-- An effect a watcher's messages may cause: a message to it, its own disconnection, or a
checkpoint. -/
def watcherEffect (id : Nat) : Effect Plan → Bool
  | .send to _ | .close to => to == id
  | .checkpoint => true
  | _ => false

/-- Every record the identifier finds is attached read-only. -/
def Watches (s : State) (id : Nat) : Prop :=
  ∀ c, s.client? id = some c → c.attached = true ∧ c.mode = .readOnly

/-- The record an identifier finds decides `Watches` for it. -/
theorem watches_of_client? {s : State} {c : Peer} (hc : s.client? c.id = some c)
    (ha : c.attached = true) (hs : c.mode = .readOnly) : Watches s c.id := by
  intro c' h
  rw [hc] at h
  cases h
  exact ⟨ha, hs⟩

/-- Rewriting a found record with a watcher's makes the identifier a watcher's. -/
theorem watches_setClient {s : State} {c c0 : Peer} {id : Nat} (hid : c.id = id)
    (hc : s.client? id = some c0) (ha : c.attached = true) (hs : c.mode = .readOnly) :
    Watches (s.setClient c) id := by
  subst hid
  exact watches_of_client? (client?_setClient hc) ha hs

/-- A message from a watcher keeps its record attached and its mode as it was. -/
theorem onMsg_watcher_record (s : State) (c : Peer) (m : Msg) (hc : s.client? c.id = some c)
    (ha : c.attached = true) (hs : c.mode = .readOnly) :
    ∃ c', (onMsg s c m).1.client? c.id = some c' ∧ c'.attached = c.attached ∧ c'.mode = c.mode := by
  cases m with
  | attach mode cols rows =>
    exact
      ⟨c, by
        rw [onMsg_attach_already s c mode cols rows ha]; exact hc, rfl, rfl⟩
  | input bytes =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · split
      · exact ⟨c, hc, rfl, rfl⟩
      · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl), rfl, rfl⟩
  | keys ks =>
    unfold onMsg
    dsimp only
    split
    · exact ⟨c, hc, rfl, rfl⟩
    · split
      · exact ⟨c, hc, rfl, rfl⟩
      · split
        · exact ⟨_, client?_setClient_of rfl (freshen_found hc rfl), rfl, rfl⟩
        · exact ⟨_, client?_setClient_of rfl hc, rfl, rfl⟩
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

/-- Every effect of a watcher's message is a message to it. -/
theorem onMsg_watcher_own (s : State) (c : Peer) (m : Msg) (ha : c.attached = true)
    (hs : c.mode = .readOnly) : (onMsg s c m).2.all (watcherEffect c.id) = true := by
  cases m
  all_goals
    unfold onMsg freshen resizeOwned resize controlResize infoMsgs Effect.dropsTold
    dsimp only
    repeat' split
  all_goals simp_all [watcherEffect, outputMsgs, Peer.sizes]

/-- A message from a watcher leaves the terminal alone. -/
theorem onMsg_watcher_vt (s : State) (c : Peer) (m : Msg) (ha : c.attached = true)
    (hs : c.mode = .readOnly) : (onMsg s c m).1.vt = s.vt := by
  cases m
  all_goals
    unfold onMsg freshen resizeOwned resize
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient, Peer.sizes]

/-- A message from a watcher leaves the labels alone. -/
theorem onMsg_watcher_labels (s : State) (c : Peer) (m : Msg) (ha : c.attached = true)
    (hs : c.mode = .readOnly) : (onMsg s c m).1.fields = s.fields := by
  cases m
  all_goals
    unfold onMsg freshen resizeOwned resize
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient, Peer.sizes]

/-- A message batch from a watcher keeps its records watchers', leaves the terminal and the
labels alone, and adds only effects a watcher may cause. -/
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

/-- Messages from a watcher, however many, leave the terminal and the labels alone and add only
effects a watcher may cause. -/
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

/-- **A watcher can look and leave, and nothing else**: whatever messages it sends, however many,
and whatever its terminal's size, leave the terminal and the labels unchanged, and every effect
they cause is a message to the watcher, its own disconnection or a checkpoint. -/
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

/-! ## One message and one close, as the headlines state them

The headline theorems name `step`, not the handlers it calls. A message from a connection the
session holds a record of is its answer from that record (`step_msg_some`), so the focus reports
restate as `step` events. -/

/-- A resize by the size owner asks the runtime for nothing but a pty resize. -/
theorem resizeOwned_effects (s : State) (c : Peer) :
    ∀ e ∈ (resizeOwned s c).2, e.resizes = true := by
  unfold resizeOwned resize
  repeat' split
  all_goals simp [Effect.resizes]

/-- Recording a connection that is not attached leaves someone able to type exactly when someone
under another identifier could. -/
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

/-- An attach, before the session ended, writes to the program only the focus report it owes. -/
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
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
      constructor
      · rintro (hm | hm)
        · exact absurd (hro _ hm) (by simp [Effect.resizes])
        · exact hm
      · intro hm
        exact Or.inr hm
  · simp

/-- **…and on close**: closing a connection, before the session ended, writes to the program only
`CSI O`, and exactly when the program enabled focus reporting and the connection, which was
writable, was the last through which someone could type. -/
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
      obtain ⟨_, _, e⟩ := resizes _ h
      cases e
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

/-- No message stops the daemon: only the end of its program does. -/
theorem onMsg_no_exit (s : State) (c : Peer) (m : Msg) : Effect.exit ∉ (onMsg s c m).2 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals simp

/-- **Only an ending stops the daemon**: an event stops the daemon only when it ends the session
(`Event.ends`): the end of the program, by itself or once the daemon stopped it, or a stop signal
to the daemon. -/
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
      · rcases closed_effects s id _ (by simpa only [step] using h) with h | h | ⟨_, _, h⟩ <;>
          cases h
  | closed id => rcases closed_effects s id _ h with h | h | ⟨_, _, h⟩ <;> cases h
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
  | checkpointFailed => simp [checkpointFailed_effects] at h
  | observed o => simp [step] at h
  | notified d => simp [step] at h
  | dropped id bytes => simp [dropped_effects] at h

/-- **A session ends only through an ending**: before the session ended, an event stops the daemon
exactly when it ends the session (`Event.ends`): the end of the program, by itself or once the
daemon stopped it, or a stop signal to the daemon. -/
theorem step_exit_iff (s : State) (ev : Event) (seen : Bool) (unended : s.ended = none) :
    Effect.exit ∈ (step s ev).2 ↔ (ev.ends seen).isSome := by
  refine ⟨step_exit_ends s ev seen, fun h => ?_⟩
  cases ev with
  | childExited o => simp [step_childExited_effects s o unended, conclude_effects]
  | stopped o => simp [step_stopped_effects s o unended, conclude_effects]
  | signal n => simp [step_signal_effects s n unended, conclude_effects]
  | _ => simp [Event.ends] at h

/-- **Every ending is told, and one ending ends every session**: before the session ended, an
event stops the daemon exactly when it ends the session, and then its effects end with one tail,
the end record saying how it ended and then the save that keeps the session or the delete that
discards it, as the ending decides, and the exit; before the tail nothing saves or deletes the
checkpoint, every client attached or waiting hears how the session ended, and the terminal the
ending saves is the one it found. -/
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
    obtain ⟨front, effects, only, heard⟩ := conclude_shape s (.program o) (!seenBy s.peers)
    refine ⟨.stopProgram :: .finalScreen :: front, ?_, ?_, ?_, fun c hc listening => ?_, rfl⟩
    · rw [step_childExited_effects s o unended, effects]
      rfl
    · simpa using (shaped front only).1
    · simpa using (shaped front only).2
    · exact
        (heard c hc listening).trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).isInfix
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
    refine ⟨.stopProgram :: front, ?_, ?_, ?_, fun c hc listening => ?_, rfl⟩
    · rw [step_signal_effects s n unended, effects]
      rfl
    · simpa using (shaped front only).1
    · simpa using (shaped front only).2
    · exact (heard c hc listening).trans (List.suffix_cons _ _).isInfix
  | _ => simp [Event.ends] at ends

/-- Each message's answer renders frames only as one reply: frames none of which is rendered, a
run of frames, then `done`. -/
theorem onMsg_rendered_run (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).2.all (!·.rendered) ∨
      ∃ pre frames,
        (onMsg s c m).2 = pre ++ frames ++ [.send c.id .done] ∧
          pre.all (!·.rendered) ∧ frames.all (·.rendered) := by
  cases m
  case info =>
    unfold onMsg freshen infoMsgs
    dsimp only
    split
    · left
      unfold Effect.dropsTold
      split <;> simp [Effect.rendered]
    · right
      refine
        ⟨Effect.dropsTold c.id c.dropped,
          (chunksOf outputChunk (infoText s)).map (fun b => .send c.id (.infoReply b)), by simp, ?_,
          by simp [Effect.rendered]⟩
      unfold Effect.dropsTold
      split <;> simp [Effect.rendered]
  case history =>
    unfold onMsg freshen outputMsgs
    exact Or.inr ⟨[], _, rfl, rfl, by simp [Effect.rendered]⟩
  case screen =>
    unfold onMsg freshen outputMsgs
    exact Or.inr ⟨[], _, rfl, rfl, by simp [Effect.rendered]⟩
  all_goals
    left
    unfold onMsg freshen controlResize resizeOwned resize focusEffects
    dsimp only
    repeat' split
  all_goals simp_all [Effect.rendered]
  all_goals
    intro m told
    rcases told_mem told with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Filtering by a test that holds nowhere keeps nothing. -/
theorem filter_false_nil {α : Type} (l : List α) : l.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.mpr (by simp)

/-- Each message's answer resizes the pty at most once. -/
theorem onMsg_resizes_le (s : State) (c : Peer) (m : Msg) :
    ((onMsg s c m).2.filter (·.resizes)).length ≤ 1 := by
  cases m
  all_goals
    unfold onMsg freshen controlResize resizeOwned resize focusEffects infoMsgs Effect.dropsTold
      outputMsgs
    dsimp only
    repeat' split
  all_goals
    simp_all [Effect.resizes, List.filter_append, List.filter_map, Function.comp_def,
      filter_false_nil]

/-- **One reply per message, as the headline states it**: the frames one message's step renders
are one run closed by `done`, and it resizes the pty at most once. -/
theorem step_msg_one_reply (s : State) (id : Nat) (m : Msg) :
    Effect.OneReply id (step s (.msg id m)).2 ∧
      ((step s (.msg id m)).2.filter (·.resizes)).length ≤ 1 := by
  cases hc : s.client? id with
  | none => exact ⟨Or.inl (by simp [step, hc]), by simp [step, hc]⟩
  | some c =>
    have hid := client?_id hc
    simp only [step, hc]
    refine ⟨?_, onMsg_resizes_le s c m⟩
    rcases onMsg_rendered_run s c m with h | ⟨pre, frames, hfr, hpre, hall⟩
    · exact Or.inl h
    · exact Or.inr ⟨pre, frames, [], by rw [hfr, hid], hall, by simpa using hpre⟩

/-- Effects whose last is a rendered frame answer no message once: the `done` that ends a reply's
run comes after its frames. -/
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

/-! ## Records under distinct identifiers -/

/-- A roster that holds one record under each identifier holds no other record with a member's
identifier. -/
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

/-- Replacing the record the session holds of a connection by itself changes nothing, when no two
records share an identifier. -/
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

/-- A watcher's disconnect, when no two records share an identifier, owes the program no focus
report, since it could not type, and the pty no size, since it owned none. -/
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

/-! ## One source for what a session reports

No event changes the session record's fields, which a restored checkpoint gave it, the boot
metadata never changes, and only program output feeds the terminal: every other event keeps it
or resizes it. -/

/-- No message changes the fields. -/
theorem onMsg_fields (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.fields = s.fields := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- **The fields have one source, the checkpoint the session booted from**: no event changes
them. -/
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

/-- Closing a connection keeps the boot metadata. -/
theorem closeClient_metaKv (s : State) (id : Nat) : (closeClient s id).1.metaKv = s.metaKv := by
  obtain ⟨_, _, e⟩ := closeClient_fst s id
  rw [e]
  rfl

/-- No message changes the boot metadata. -/
theorem onMsg_metaKv (s : State) (c : Peer) (m : Msg) : (onMsg s c m).1.metaKv = s.metaKv := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- No event changes the boot metadata. -/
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

/-- A daemon boots with the metadata it is given. -/
theorem boot_metaKv (vt : Vt.Vt) (labels metaKv : List (String × String)) :
    (State.boot vt labels metaKv).metaKv = metaKv := rfl

/-- No trace of events changes the metadata (`step_metaKv`). -/
theorem trace_metaKv (s : State) (evs : List Event) : (trace step s evs).1.metaKv = s.metaKv := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih => exact (ih _).trans (step_metaKv s ev)

/-- **A checkpoint saves the directory the session started in**: at every state a boot's trace
reaches, its snapshot's directory is the `"start_dir"` of the metadata the boot was given, which no
event changes (`trace_metaKv`). -/
theorem snapshot_cwd (vt : Vt.Vt) (labels metaKv : List (String × String)) (evs : List Event) :
    (snapshot (trace step (State.boot vt labels metaKv) evs).1).cwd =
      (metaKv.lookup "start_dir").getD "" := by
  simp only [snapshot, trace_metaKv, boot_metaKv]

/-- `info` starts with the boot metadata, then the number of attached clients. -/
theorem infoFields_metaKv (s : State) :
    ∃ rest,
      infoFields s =
        s.metaKv ++ ("clients", toString (s.peers.filter (·.attached)).length) :: rest := by
  refine ⟨?rest, ?eq⟩
  case eq =>
    simp only [infoFields, List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-- **The terminal has one source, the program**: only program output feeds it, and every other
event keeps it or resizes it. -/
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
  | dropped i n => exact .inr kept

/-! ## Rights follow the mode, and only a real size reaches the pty

A connection's rights are the mode it attached with: an attach records the mode it asks for,
whatever size it gives, and a resize records its size and leaves the mode alone. A client sizes
the session only while its terminal has a size, so every pty resize has positive dimensions. -/

/-- An attach from a connection not yet attached records the mode, size and attach order it
gives, whatever that size. -/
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

/-- A resize asks the pty for the size it is given, clamped by `Vt.clampDim`. -/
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

/-- The size owner's resize is its own size, clamped, and a real one. -/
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

/-- A control resize asks the pty for the size it gives, clamped, and only a real one. -/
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

/-- Making a record the one active last asks the pty for its record's size, clamped, and only a
real one. -/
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

/-- **Every pty resize a message asks for is a real size, clamped**: an attach's or a resize's
own, or, at an input or keys, the sender's record's; and only with no zero in it. -/
theorem onMsg_resizePty_source (s : State) (c : Peer) (m : Msg) (ec er : UInt32)
    (h : Effect.resizePty ec er ∈ (onMsg s c m).2) :
    ∃ mode width height,
      (m = .attach mode width height ∨
          m = .resize width height ∨
          ((∃ bytes, m = .input bytes) ∨ ∃ keys, m = .keys keys) ∧
            width = c.cols ∧ height = c.rows) ∧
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
  | input bytes =>
    revert h
    unfold onMsg
    dsimp only
    split
    · intro h
      split at h <;> simp at h
    · split
      · intro h
        simp at h
      · intro h
        rcases List.mem_append.mp h with h | h
        · cases ha : c.attached
          · simp [ha] at h
          · rw [ite_eq_left ha] at h
            obtain ⟨hc, hr, hec, her⟩ := freshen_source s c ec er h
            exact
              ⟨.writable, c.cols, c.rows, .inr (.inr ⟨.inl ⟨bytes, rfl⟩, rfl, rfl⟩), hc, hr, hec,
                her⟩
        · simp at h
  | keys ks =>
    revert h
    unfold onMsg
    dsimp only
    split
    · intro h
      split at h <;> simp at h
    · split
      · intro h
        simp at h
      · intro h
        rcases List.mem_append.mp h with h | h
        · cases ht : (c.attached && takesSize s c ks)
          · simp [ht] at h
          · rw [ite_eq_left ht] at h
            obtain ⟨hc, hr, hec, her⟩ := freshen_source s c ec er h
            exact
              ⟨.writable, c.cols, c.rows, .inr (.inr ⟨.inr ⟨ks, rfl⟩, rfl, rfl⟩), hc, hr, hec, her⟩
        · split at h <;> simp at h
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

/-- An ending asks for no pty resize. -/
theorem conclude_no_resize (s : State) (ending : Ending) (keep : Bool) (cols rows : UInt32) :
    Effect.resizePty cols rows ∉ (conclude s ending keep).2 := by
  obtain ⟨front, effects, only, -⟩ := conclude_shape s ending keep
  rw [effects]
  intro h
  rcases List.mem_append.mp h with h | h
  · exact (front_quiet only).2.2.2.2 cols rows h
  · cases keep <;> simp at h

/-- A disconnect's resize is, before the session ended, the size, clamped, of a record of another
connection, which sizes the session. -/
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

/-- Only a message or a leaving asks for a pty resize, and each is a real size, clamped: from a
connection the session holds a record of, an attach's or a resize's own, or, at an input or keys,
the record's of the connection that sent them; and, as a connection leaves before the session
ended, the record's of another connection, which sizes the session. -/
theorem step_resizePty_source (s : State) (ev : Event) (cols rows : UInt32)
    (resized : Effect.resizePty cols rows ∈ (step s ev).2) :
    (∃ id c,
        s.client? id = some c ∧
          ∃ m,
            ev = .msg id m ∧
              ∃ mode width height,
                (m = .attach mode width height ∨
                    m = .resize width height ∨
                    ((∃ bytes, m = .input bytes) ∨ ∃ keys, m = .keys keys) ∧
                      width = c.cols ∧ height = c.rows) ∧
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
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact absurd h (conclude_no_resize s _ _ cols rows)
  | stopped o =>
    exact absurd (step_stopped_sub s o resized) (conclude_no_resize s _ false cols rows)
  | signal n =>
    replace resized := step_signal_sub s n resized
    rcases List.mem_cons.mp resized with h | h
    · cases h
    · exact absurd h (conclude_no_resize s _ true cols rows)
  | tick now =>
    simp only [step] at resized
    split at resized <;> simp at resized
  | checkpointFailed => simp [checkpointFailed_effects] at resized
  | observed o => simp [step] at resized
  | notified d => simp [step] at resized
  | dropped i n => simp [step] at resized

/-- **No pty resize has a zero dimension**: whatever event arrives, every resize the session asks
for has positive dimensions, and is a size with no zero, clamped: the attach's or the resize's
that asked for it, the record's of the connection whose input or keys did, or, as a connection
leaves, the record's of another connection, which sizes the session, so a terminal with no size
yet never reaches the pty. -/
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
                      m = .resize width height ∨
                      ((∃ bytes, m = .input bytes) ∨ ∃ keys, m = .keys keys) ∧
                        width = c.cols ∧ height = c.rows) ∧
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

/-- A booted session's first connection, once it attached writable at 80×24, holds that record:
the witness the kill of a resize that drops typing starts from. -/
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

/-- A booted session's first connection, once its attach at 80×24 is stepped, leaves the scanner
idle. -/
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

/-- A booted session's first connection, once its attach at 80×24 is stepped, is attached, inside
every string the scanner passes, and the scanner idle, so a plain byte of program output is
released as it is: the witness the kill of a step that drops output starts from. -/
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

/-- A booted session's first connection, once its attach at 80×24 is stepped, is its one
connection, attached, and inside every string the scanner passes. -/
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

/-! ## How a session's processes end -/

/-- A daemon ends its program's process group and the rest of its terminal session with SIGHUP,
then SIGKILL at the grace, and waits the grace more for SIGKILL. -/
theorem ending_eq : Stop.ending = [⟨.group, 1, Stop.grace⟩, ⟨.group, 9, Stop.grace⟩] := rfl

/-! ## Work follows events -/

/-- A daemon's poll sleeps until the earliest deadline it holds, at once for one already past,
and for an event however long that takes, `-1`, when it holds none. -/
theorem pollTimeout_eq (now : Nat) (deadlines : List Nat) :
    pollTimeout now deadlines =
      (deadlines.min?.map fun due => Int32.ofNat (min (due - now) 2147483647)).getD (-1) := rfl

/-- While a write runs, a write asked for waits, in place of any that waited. -/
theorem run_ask_running {R W : Type} (start : W → R) (o : Offloop R W) (w : W)
    (h : o.running.isSome = true) :
    Offloop.run Offloop.ask start o w = { o with waiting := some w } := by
  simp [Offloop.run, Offloop.ask, h]

/-- While a write runs, the writes asked for leave it running and the last of them waiting. -/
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

/-- **Off-loop writes never queue**: of the writes a daemon asks for while none ends, the first
runs and only the last waits. -/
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

/-! ## What a crash costs

What a save holds of a session is its terminal and its labels. Every change to either marks the
session unsaved; only a step that asks for a save clears the mark, and only a periodic save moves
the save clock, to its tick's time. So once a session holds a change no save holds, a save falls
due within `ckptIntervalMs` of the clock at that change, and the session wakes for it. -/

/-- A message keeps the save clock, and one that asks for no save never clears the unsaved
mark. -/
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

/-- A message that changes the terminal marks the session unsaved. -/
theorem onMsg_vt_changed_dirty (s : State) (c : Peer) (m : Msg) (h : (onMsg s c m).1.vt ≠ s.vt) :
    (onMsg s c m).1.dirty = true := by
  unfold onMsg detachEvery freshen at *
  grind

/-- An event that changes what a save holds, the terminal or the labels, marks the session
unsaved. -/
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
  | dropped i n => simp [step, State.countDrop] at h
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

/-- A step that asks for no save, before the session ended, keeps the save clock and does not clear
the unsaved mark. -/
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
  | dropped i n => exact ⟨rfl, fun d => d⟩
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

/-- Only a periodic save moves the save clock, to its tick's time. -/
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
  | dropped i n => exact .inl rfl

/-- The save clock is the boot's or a tick's time: never later than the clock the events give. -/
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

/-- A booted session's save clock is never later than the clock its events give. -/
theorem boot_lastCkptMs_le (vt : Vt.Vt) (labels metaKv : List (String × String))
    (evs : List Event) :
    (trace step (State.boot vt labels metaKv) evs).1.lastCkptMs ≤ clock evs := by
  have := trace_lastCkptMs_le (State.boot vt labels metaKv) evs
  simpa [State.boot] using this

/-- A trace that asks for no save, from a session that has not ended, keeps the save clock and does
not clear the unsaved mark while no event of it ends the session. -/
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

/-- **A change no save holds falls due within the interval.** Once an event changes what a save
holds and no step since asked for a save, the session's save falls due no later than
`ckptIntervalMs` after any time no earlier than the save clock before that change, the session
wakes no later than that, and a tick then asks for the save, while no event since the session
last stood unended ended it. -/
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

/-- **A failed save falls due again within the interval.** A save that failed leaves the session
unsaved: while no step since asked for a save, its save falls due no later than `ckptIntervalMs`
after any time no earlier than the save clock before the failure, the session wakes no later than
that, and a tick then asks for the save, while no event since the session last stood unended ended
it. -/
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

/-- **A boot no save holds falls due within the interval.** A boot counts as unsaved work: while
no step since it asked for a save, the session's save falls due no later than `ckptIntervalMs`,
its save clock reading 0, the session wakes no later than that, and a tick then asks for the
save, while no event since the boot ended the session. -/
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

/-! ## Asking for someone

`asking` is "the program rang the bell or posted a notification since the session was last
looked at", a property of the session, as `unseen` is: output with nobody attached raises it as
the mediator hears it, every look — an attach, a capture, output while a client is attached —
clears it, and no other event changes it. The last notification's text since then, `notice`,
follows it: raised with it, cleared with it, and within the OSC buffer's cap. -/

/-- A bell from ground asks, whatever the terminal: the fact a kill needs of the mediator. -/
theorem feed_bel_asks (v : Terminal.Vt.Vt) :
    (Terminal.Mediation.feed v .ground [0x07]).asks = true :=
  Terminal.Mediation.feed_bell v [] [] (by simp)

/-- **Output asks as it is heard**: output with nobody attached asks when it rang the bell or
posted a notification, or when the session asked already; output while a client is attached is
seen as it arrives, and asks nothing. -/
theorem step_ptyOut_asking (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.seen.asks =
      (!seenBy s.peers &&
        ((Terminal.Mediation.feed s.terminal s.scanner chunk).asks || s.seen.asks)) := by
  simp only [step, State.seen, seenBy, State.peers, State.terminal, State.scanner]
  cases s.clients.any (·.attached) <;> simp [Bool.or_comm]

/-- Resizing on behalf of the size owner leaves the ask and its text alone. -/
theorem resizeOwned_asking (s : State) (c : Peer) :
    (resizeOwned s c).1.asking = s.asking ∧ (resizeOwned s c).1.notice = s.notice := by
  unfold resizeOwned resize
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- A message that is no look leaves the ask and its text as they were. -/
theorem onMsg_asking_kept (s : State) (c : Peer) (m : Msg) (h : ¬m.Looks) :
    (onMsg s c m).1.asking = s.asking ∧ (onMsg s c m).1.notice = s.notice := by
  cases m
  all_goals simp only [Msg.Looks, not_true_eq_false] at h
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- Every message leaves the ask and its text as they were, or clears both. -/
theorem onMsg_asking (s : State) (c : Peer) (m : Msg) :
    ((onMsg s c m).1.asking = s.asking ∧ (onMsg s c m).1.notice = s.notice) ∨
      ((onMsg s c m).1.asking = false ∧ (onMsg s c m).1.notice = none) := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- No message raises an ask: a look clears it, and any other leaves it. -/
theorem onMsg_asking_le (s : State) (c : Peer) (m : Msg) (h : (onMsg s c m).1.asking = true) :
    s.asking = true := by
  rcases onMsg_asking s c m with ⟨ha, -⟩ | ⟨ha, -⟩
  · rwa [ha] at h
  · rw [ha] at h
    exact absurd h (by decide)

/-- …nor posts a notification's text. -/
theorem onMsg_notice_le (s : State) (c : Peer) (m : Msg) (text : List UInt8)
    (h : (onMsg s c m).1.notice = some text) : s.notice = some text := by
  rcases onMsg_asking s c m with ⟨-, hn⟩ | ⟨-, hn⟩
  · rwa [hn] at h
  · rw [hn] at h
    cases h

/-- No batch of messages raises an ask. -/
theorem feedMsgs_asking_le (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (h : (feedMsgs id msgs acc).1.asking = true) : acc.1.asking = true :=
  feedMsgs_induct id msgs acc (P := fun r => r.1.asking = true → acc.1.asking = true)
    (fun current c m _ _ _ _ hs hr => hs (onMsg_asking_le current.1 c m hr)) (fun h => h) h

/-- …nor posts a notification's text. -/
theorem feedMsgs_notice_le (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (text : List UInt8) (h : (feedMsgs id msgs acc).1.notice = some text) :
    acc.1.notice = some text :=
  feedMsgs_induct id msgs acc (P := fun r => r.1.notice = some text → acc.1.notice = some text)
    (fun current c m _ _ _ _ hs hr => hs (onMsg_notice_le current.1 c m text hr)) (fun h => h) h

/-- **Only output raises an ask**: an event after which the session asks is output, or the session
asked already. -/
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
  | dropped i n => exact .inl h
  | checkpointFailed => exact .inl h

/-- A batch with no look leaves the ask and its text as they were. -/
theorem feedMsgs_asking (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (none : ∀ m ∈ msgs, ¬m.Looks) : (feedMsgs id msgs acc).1.asking = acc.1.asking := by
  exact
    feedMsgs_induct id msgs acc (P := fun r => r.1.asking = acc.1.asking)
      (fun current c m hm _ _ _ hs => (onMsg_asking_kept current.1 c m (none m hm)).1.trans hs) rfl

/-- **Only a look clears an ask**: an event after which a session that asked asks no longer is
output, which a client attached saw, or an attach or a capture from a connection the session
holds. -/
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
  | dropped i n => exact absurd rfl kept
  | checkpointFailed => exact absurd rfl kept

/-- **A notification's text is bounded**: from a state whose scanner is within its caps and whose
notification's text fits the OSC buffer's cap, every event leaves a text that fits it. -/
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
  | dropped i n => exact hn
  | checkpointFailed => exact hn

/-! ## A shell's commands

`running` and `finished` are what the session heard of its shell's commands, from the marks the
mediator hears, each as `Commands.hear` says it tells. The ending is told until seen, as an ask
is: output with nobody attached sets it as its marks tell, every look clears it, and no other
event changes it; the running command changes only with output. Both command lines stay within
the OSC buffer's cap. -/

/-- A `C` mark alone, ended by BEL, from ground, is heard as a command that runs with no command
line given, whatever the terminal: the fact a kill needs of the mediator. -/
theorem feed_mark_runs (v : Terminal.Vt.Vt) :
    (Terminal.Mediation.feed v .ground [0x1B, 0x5D, 0x31, 0x33, 0x33, 0x3B, 0x43, 0x07]).marks =
      [.runs {}] :=
  Terminal.Mediation.feed_osc_mark v [0x31, 0x33, 0x33, 0x3B, 0x43]
    (by
      unfold Terminal.Mediation.Plain; decide)
    (by decide) [0x07] (.inl rfl)

/-- What the session hears in a mark is what `Commands.hear` says the mark tells. -/
theorem hearMark_hear (c : Commands) (m : Terminal.Mediation.Mark) :
    hearMark (c.running, c.finished) m = ((c.hear m).running, (c.hear m).finished) := by
  cases m with
  | finished status => cases h : c.running <;> simp [hearMark, Commands.hear, h]
  | _ => rfl

/-- …and so in every mark of a chunk, in order. -/
theorem foldl_hearMark (marks : List Terminal.Mediation.Mark) (c : Commands) :
    marks.foldl hearMark (c.running, c.finished) =
      ((marks.foldl Commands.hear c).running, (marks.foldl Commands.hear c).finished) := by
  induction marks generalizing c with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, hearMark_hear, ih]

/-- **Output tells the commands as its marks do**: output hears each of its marks as
`Commands.hear` says it tells, and an ending in output an attached client saw is seen as it
arrives. -/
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

/-- Resizing on behalf of the size owner leaves the commands alone. -/
theorem resizeOwned_commands (s : State) (c : Peer) :
    (resizeOwned s c).1.running = s.running ∧ (resizeOwned s c).1.finished = s.finished := by
  unfold resizeOwned resize
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- A message that is no look leaves the commands as they were. -/
theorem onMsg_commands_kept (s : State) (c : Peer) (m : Msg) (h : ¬m.Looks) :
    (onMsg s c m).1.running = s.running ∧ (onMsg s c m).1.finished = s.finished := by
  cases m
  all_goals simp only [Msg.Looks, not_true_eq_false] at h
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- Every message leaves the running command as it was, and the ending as it was or cleared. -/
theorem onMsg_commands (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.running = s.running ∧
      ((onMsg s c m).1.finished = s.finished ∨ (onMsg s c m).1.finished = none) := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- No batch of messages changes the running command, nor tells an ending. -/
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

/-- A batch with no look leaves the ending as it was. -/
theorem feedMsgs_finished (id : Nat) (msgs : List Msg) (acc : State × List (Effect Plan))
    (none : ∀ m ∈ msgs, ¬m.Looks) : (feedMsgs id msgs acc).1.finished = acc.1.finished :=
  feedMsgs_induct id msgs acc (P := fun r => r.1.finished = acc.1.finished)
    (fun current c m hm _ _ _ hs => (onMsg_commands_kept current.1 c m (none m hm)).2.trans hs) rfl

/-- **Only output changes the running command.** -/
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
  | dropped i n => rfl
  | checkpointFailed => rfl

/-- **Only output and looks change the ending, and a look clears it**: an event after which the
ending differs is output, or an attach or a capture from a connection the session holds, after
which no ending is told. -/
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
  | dropped i n => exact absurd rfl changed
  | checkpointFailed => exact absurd rfl changed

/-- Hearing marks whose command lines fit the OSC buffer's cap, from commands whose command lines
fit it, leaves command lines that fit it. -/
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

/-- **A command line is bounded**: from a state whose scanner is within its caps and whose command
lines fit the OSC buffer's cap, every event leaves command lines that fit it. -/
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

/-! ## What the program owns

Each field of `Owned` has one source, and the session machine reads each from it alone: output,
as the mediator hears it, changes the title, the ask, its text and the commands; the daemon's
reading of the world changes what it observed; a look clears what is told until someone sees it;
and no other event changes any. -/

/-- A resize keeps the window's title. -/
theorem windowTitle_resize (v : Vt.Vt) (cols rows : Nat) :
    (v.resize cols rows).windowTitle = v.windowTitle := by
  unfold Vt.Vt.resize
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- Replacing a client's record keeps what the program owns. -/
theorem owned_setClient (s : State) (c : Peer) : (s.setClient c).owned = s.owned := rfl

/-- Every message keeps the window's title. -/
theorem onMsg_title (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.vt.windowTitle = s.vt.windowTitle :=
  onMsg_vt_preserves (P := fun vt => vt.windowTitle = s.vt.windowTitle)
    (fun v cols rows h => (windowTitle_resize v cols rows).trans h) m rfl

/-- Every message keeps the latest reading of the world. -/
theorem onMsg_observed (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.observed = s.observed := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- Every message keeps the progress the program declared. -/
theorem onMsg_progress (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.progress = s.progress := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- Resizing on behalf of the size owner keeps what the program owns. -/
theorem resizeOwned_owned (s : State) (c : Peer) : (resizeOwned s c).1.owned = s.owned := by
  unfold resizeOwned resize
  repeat' split
  all_goals
    first
    | rfl
    | simp only [State.owned, State.commands, windowTitle_resize]

/-- Every message keeps what the program said through `sd_notify`. -/
theorem onMsg_notified (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.ready = s.ready ∧ (onMsg s c m).1.status = s.status := by
  cases m
  all_goals
    unfold onMsg detachEvery freshen controlResize resizeOwned resize focusEffects infoMsgs
      Effect.dropsTold outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- A message that is no look keeps what the program owns. -/
theorem onMsg_owned_kept (s : State) (c : Peer) (m : Msg) (h : ¬m.Looks) :
    (onMsg s c m).1.owned = s.owned := by
  obtain ⟨ha, hn⟩ := onMsg_asking_kept s c m h
  obtain ⟨hr, hf⟩ := onMsg_commands_kept s c m h
  simp only [State.owned, State.commands, ha, hn, hr, hf, onMsg_title, onMsg_observed,
    (onMsg_notified s c m).1, (onMsg_notified s c m).2, onMsg_progress]

/-- An attach from a connection not yet attached, and a capture, are looks; every other message
keeps what the program owns. -/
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
    · right
      rw [onMsg_screen]
      exact ⟨rfl, trivial⟩
  · exact .inl (onMsg_owned_kept s c m hl)

/-- A look twice is a look once. -/
theorem Owned.look_look (o : Owned) : o.look.look = o.look := rfl

/-- Closing a connection keeps what the program owns. -/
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

/-- A message keeps what the program owns, or is a look, which only a message that looks, from a
connection the session holds, makes. -/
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

/-- A look, from a connection not yet attached, is a look. -/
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
  · rw [onMsg_screen]
    rfl

/-- Output tells what the program owns as the mediator heard it. -/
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

/-- A notification is what the program sent. -/
theorem step_notified_owned (s : State) (d : List UInt8) :
    (step s (.notified d)).1.owned = s.owned.notify d := rfl

/-- The daemon's reading of the world is what it observed. -/
theorem step_observed_owned (s : State) (o : Observation) :
    (step s (.observed o)).1.owned = s.owned.observe o := rfl

/-- No other event changes what the program owns. -/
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
  | dropped i n => rfl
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

/-- A bell rung on its own, with nobody attached, makes a fresh session ask. -/
theorem rung_asks :
    (step (State.boot (Vt.Vt.init 80 24) [] []) (.ptyOut [0x07])).1.owned.asks = true := by
  have := step_ptyOut_asking (State.boot (Vt.Vt.init 80 24) [] []) [0x07]
  simp only [State.seen] at this
  simp only [State.owned, this]
  rw [show State.terminal (State.boot (Vt.Vt.init 80 24) [] []) = Vt.Vt.init 80 24 from rfl,
    show State.scanner (State.boot (Vt.Vt.init 80 24) [] []) = .ground from rfl, feed_bel_asks]
  rfl

/-! ## A session that keeps typed input

A session that keeps the bytes of each `input` message in its terminal shows a connection's typed
input there (`keepsInput_terminal`), as `Linger.Session.Proofs.Unrecorded` proves the session
never does. -/

/-- A session that keeps the bytes of each `input` message in its terminal, as a checkpoint that
appended the last input would keep them, shows a connection's typed input there: the kill's
witness. -/
theorem keepsInput_terminal (bytes : List UInt8) :
    (trace (keepsInput step) (State.boot (Vt.Vt.init 10 1) [] [])
          [.connected 0, .msg 0 (.input bytes)]).1.terminal =
      (Vt.Vt.init 10 1).feed bytes := by
  have hc :
    (step (State.boot (Vt.Vt.init 10 1) [] []) (.connected 0)).1.client? 0 = some { id := 0 } := by
    simp [step, State.boot, State.client?, maxClients]
  have typed :
    (step (step (State.boot (Vt.Vt.init 10 1) [] []) (.connected 0)).1
          (.msg 0 (.input bytes))).1.vt =
      (step (State.boot (Vt.Vt.init 10 1) [] []) (.connected 0)).1.vt := by
    have he : (step (State.boot (Vt.Vt.init 10 1) [] []) (.connected 0)).1.ended = none := rfl
    generalize (step (State.boot (Vt.Vt.init 10 1) [] []) (.connected 0)).1 = s at hc he ⊢
    simp only [step, hc, onMsg_input s { id := 0 } bytes rfl rfl rfl he]
    rfl
  simp only [trace, keepsInput, List.append_nil, State.terminal]
  rw [step_ptyOut_vt, typed]
  simp [step, State.boot, maxClients]

end Linger.Session
