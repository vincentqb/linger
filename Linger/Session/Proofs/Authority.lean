module

import all Linger.Session.CoreCode
import all Linger.Session.Proofs.Ending
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Session
import Linger.Session.Proofs.Machine

/-! # Only a writer changes the session, and the pty has the size the size rule gives it

A message from a connection that cannot write, and bytes from it its framer cannot read, ask only
effects addressed to it, and the message leaves the screen as it was; a message this version does
not know asks exactly its refusal; a connection's messages alone give it its rights; and every
event asks the pty exactly the sizes the size rule owes it, read from the records the session holds
and the terminal's size, at every state a daemon runs (`writers_only_holds`). What a writer types
reaches no state and no effect but its own delivery, from every origin
(`input_unrecorded_holds`).

**Friend module**, as `Linger.Session.Proofs.Session` is: these statements read the session's
private handlers, its records and its size owner. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)

/-! ## A connection that cannot write -/

/-- The effects a watcher may cause are those a connection that cannot write may ask. -/
theorem watcherEffect_eq_only (id : Nat) : watcherEffect id = Effect.only (Plan := Plan) id := by
  funext e
  cases e <;> rfl

/-- A connection that cannot write is one whose record, if the session holds one, is a
watcher's. -/
theorem watches_of_inert {s : State} {id : Nat} (inert : Rights.inert (s.client? id) = true) :
    Watches s id := by
  intro c hc
  simpa [Rights.inert, hc, Rights.of, Rights.watcher] using inert

/-- A message from a connection that cannot write asks only effects addressed to it and saves, and
leaves the terminal as it was; so do bytes from it its framer cannot read. -/
theorem step_inert (s : State) (id : Nat) (m : Msg) (inert : Rights.inert (s.client? id) = true) :
    (step s (.msg id m)).2.all (Effect.only id) = true ∧
      (step s (.msg id m)).1.terminal = s.terminal ∧
      (step s (.malformed id)).2.all (Effect.only id) = true := by
  have hw := watches_of_inert inert
  rw [← watcherEffect_eq_only, step_msg]
  obtain ⟨-, vt, -, effects⟩ := feedMsgs_watcher id [m] (s, []) hw rfl
  refine ⟨effects, vt, ?_⟩
  cases hc : s.client? id with
  | none =>
    rw [step_malformed_none s id hc]
    rfl
  | some c =>
    rw [step_malformed s id c hc]
    have hcl := closeClient_watcher s id hc (hw c hc).2
    simp only [List.all_cons, watcherEffect, beq_self_eq_true, Bool.true_and]
    split
    · rfl
    · rw [List.all_eq_true]
      intro e he
      rw [hcl e he]
      rfl

/-! ## Messages this version does not know -/

/-- A message this version does not know, from a connection the session holds, asks exactly its
refusal, and leaves the terminal as it was. -/
theorem step_unknown (s : State) (id : Nat) {m : Msg} {c : Peer} (hc : s.client? id = some c)
    (unknown : Unknown.is m = true) :
    (step s (.msg id m)).2 = [Unknown.refusal id] ∧
      (step s (.msg id m)).1.terminal = s.terminal := by
  cases m with
  | unknown t p =>
    have hid : c.id = id := client?_id hc
    simp only [step, hc, onMsg_unknown, hid]
    constructor <;> trivial
  | _ => simp [Unknown.is] at unknown

/-! ## The size owner -/

/-- The session's size owner is the size rule's (`Size.owner`). -/
theorem sizeOwner_eq (s : State) : sizeOwner s = Size.owner s.clients := by
  unfold sizeOwner Size.owner
  generalize (none : Option Peer) = acc
  generalize s.clients = l
  induction l generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    have hs : b.sizes = Size.sizes b := rfl
    cases hb : Size.sizes b
    · simp only [List.filter_cons, hs, hb, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
        Bool.false_and]
      exact ih acc
    · simp only [List.filter_cons, hs, hb, ↓reduceIte, List.foldl_cons, Bool.true_and]
      cases acc with
      | none => exact ih (some b)
      | some a =>
        by_cases h : a.seq ≤ b.seq
        · simp only [Option.all_some, ge_iff_le, h, ↓reduceIte, decide_true]
          exact ih (some b)
        · simp only [Option.all_some, ge_iff_le, h, ↓reduceIte, decide_false, Bool.false_eq_true]
          exact ih (some a)

/-- Once a record owns the size, it keeps it while every later record that sizes the session
ranks below it. -/
theorem owner_fold_keeps {c : Peer} :
    ∀ l : List Peer,
      (∀ b ∈ l, Size.sizes b = true → b.id ≠ c.id → b.seq < c.seq) →
        (∀ b ∈ l, b.id = c.id → b = c) →
        l.foldl (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
            (some c) =
          some c
  | [], _, _ => rfl
  | b :: rest, top, same => by
    have kept :
      (if Size.sizes b && (some c).all (·.seq ≤ b.seq) then some b else some c) = some c := by
      by_cases hid : b.id = c.id
      · rw [same b List.mem_cons_self hid]
        split <;> rfl
      · cases hs : Size.sizes b
        · rfl
        · have lt := top b List.mem_cons_self hs hid
          have : decide (c.seq ≤ b.seq) = false := decide_eq_false (by omega)
          simp [this]
    simp only [List.foldl_cons]
    rw [kept]
    exact
      owner_fold_keeps rest (fun x hx => top x (List.mem_cons_of_mem _ hx))
        (fun x hx => same x (List.mem_cons_of_mem _ hx))

/-- A record that sizes the session and ranks above every other that does owns the size. -/
theorem owner_fold_reaches {c : Peer} (sized : Size.sizes c = true) :
    ∀ (l : List Peer) (acc : Option Peer),
      c ∈ l →
        acc.all (·.seq < c.seq) = true →
        (∀ b ∈ l, Size.sizes b = true → b.id ≠ c.id → b.seq < c.seq) →
        (∀ b ∈ l, b.id = c.id → b = c) →
        l.foldl (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
            acc =
          some c
  | [], _, mem, _, _, _ => absurd mem List.not_mem_nil
  | b :: rest, acc, mem, below, top, same => by
    simp only [List.foldl_cons]
    by_cases hid : b.id = c.id
    · have hb := same b List.mem_cons_self hid
      subst hb
      have ranked : (Size.sizes b && acc.all (·.seq ≤ b.seq)) = true := by
        rw [sized, Bool.true_and]
        cases acc with
        | none => rfl
        | some a =>
          simp only [Option.all_some, decide_eq_true_eq] at below ⊢
          omega
      rw [ite_eq_left ranked]
      exact
        owner_fold_keeps rest (fun x hx => top x (List.mem_cons_of_mem _ hx))
          (fun x hx => same x (List.mem_cons_of_mem _ hx))
    · have mem' : c ∈ rest := by
        rcases List.mem_cons.mp mem with h | h
        · subst h
          exact absurd rfl hid
        · exact h
      apply
        owner_fold_reaches sized rest _ mem' _ (fun x hx => top x (List.mem_cons_of_mem _ hx))
          (fun x hx => same x (List.mem_cons_of_mem _ hx))
      split
      · rename_i hs
        simp only [Bool.and_eq_true] at hs
        simp only [Option.all_some, decide_eq_true_eq]
        exact top b List.mem_cons_self hs.1 hid
      · exact below

/-- **A record that sizes the session and ranks above every other record that does owns the
size**, whatever their order. -/
theorem Size.owner_top {l : List Peer} {c : Peer} (mem : c ∈ l) (sized : Size.sizes c = true)
    (top : ∀ b ∈ l, Size.sizes b = true → b.id ≠ c.id → b.seq < c.seq)
    (same : ∀ b ∈ l, b.id = c.id → b = c) : Size.owner l = some c :=
  owner_fold_reaches sized l none mem rfl top same

/-- Records that size the session alike, with the same identifiers and ranks while they do, have
the same size owner, by identifier and rank. -/
theorem owner_fold_keys (f g : Peer → Peer) :
    ∀ (l : List Peer) (a1 a2 : Option Peer),
      (∀ b ∈ l,
          Size.sizes (f b) = Size.sizes (g b) ∧
            (Size.sizes (f b) = true → (f b).id = (g b).id ∧ (f b).seq = (g b).seq)) →
        a1.map (fun c => (c.id, c.seq)) = a2.map (fun c => (c.id, c.seq)) →
        ((l.map f).foldl
                (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
                a1).map
            (fun c => (c.id, c.seq)) =
          ((l.map g).foldl
                (fun best c => if Size.sizes c && best.all (·.seq ≤ c.seq) then some c else best)
                a2).map
            (fun c => (c.id, c.seq))
  | [], _, _, _, keys => keys
  | b :: rest, a1, a2, agree, keys => by
    simp only [List.map_cons, List.foldl_cons]
    apply owner_fold_keys f g rest _ _ (fun x hx => agree x (List.mem_cons_of_mem _ hx))
    obtain ⟨hs, hk⟩ := agree b List.mem_cons_self
    cases hfs : Size.sizes (f b)
    · have hgs : Size.sizes (g b) = false := hs.symm.trans hfs
      simp only [hgs, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact keys
    · have hgs : Size.sizes (g b) = true := hs.symm.trans hfs
      obtain ⟨hid, hseq⟩ := hk hfs
      have hall : a1.all (·.seq ≤ (f b).seq) = a2.all (·.seq ≤ (g b).seq) := by
        cases a1 <;> cases a2
        · rfl
        · simp at keys
        · simp at keys
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at keys
          simp only [Option.all_some, keys.2, hseq]
      rw [hgs, hall]
      cases hc : a2.all (·.seq ≤ (g b).seq)
      · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        exact keys
      · simp only [Bool.true_and, ↓reduceIte, Option.map_some, hid, hseq]

/-- **Records that size the session alike have the same size owner**, by identifier and rank. -/
theorem Size.owner_keys (l : List Peer) (f g : Peer → Peer)
    (agree :
      ∀ b ∈ l,
        Size.sizes (f b) = Size.sizes (g b) ∧
          (Size.sizes (f b) = true → (f b).id = (g b).id ∧ (f b).seq = (g b).seq)) :
    (Size.owner (l.map f)).map (fun c => (c.id, c.seq)) =
      (Size.owner (l.map g)).map (fun c => (c.id, c.seq)) :=
  owner_fold_keys f g l none none agree rfl

/-! ## The size a resize gives -/

/-- **A resize gives the terminal and the pty the size the size rule gives** (`Size.next`): none
when the terminal's size already meets the request, exactly or once clamped, and otherwise the
request clamped; it leaves the records and the next attach's rank alone, and asks no close and
no exit. -/
theorem resize_rule (r : State) (cols rows : UInt32) (id : Nat) :
    (resize r cols rows).2.filterMap Effect.ptySize =
        (Size.next (r.vt.colCount, r.vt.rowCount) cols rows).toList ∧
      ((resize r cols rows).1.vt.colCount, (resize r cols rows).1.vt.rowCount) =
        (Size.next (r.vt.colCount, r.vt.rowCount) cols rows).getD (r.vt.colCount, r.vt.rowCount) ∧
      (resize r cols rows).1.clients = r.clients ∧
      (resize r cols rows).1.attachSeq = r.attachSeq ∧
      Effect.close id ∉ (resize r cols rows).2 ∧ Effect.exit ∉ (resize r cols rows).2 := by
  by_cases same :
    ((r.vt.colCount == cols.toNat && r.vt.rowCount == rows.toNat) ||
        (r.vt.colCount == Vt.clampDim cols.toNat && r.vt.rowCount == Vt.clampDim rows.toNat)) =
      true
  · have kept : resize r cols rows = (r, []) := ite_eq_left same
    have met : Size.next (r.vt.colCount, r.vt.rowCount) cols rows = none := ite_eq_left same
    rw [kept, met]
    exact ⟨rfl, rfl, rfl, rfl, List.not_mem_nil, List.not_mem_nil⟩
  · obtain ⟨hdc, hdr⟩ := Vt.resize_dims r.vt cols.toNat rows.toNat
    have moved :
      resize r cols rows =
        ({ r with
            vt := r.vt.resize cols.toNat rows.toNat, dirty := true },
          [.resizePty (UInt32.ofNat (r.vt.resize cols.toNat rows.toNat).colCount)
              (UInt32.ofNat (r.vt.resize cols.toNat rows.toNat).rowCount)]) :=
      ite_eq_right same
    rw [hdc, hdr] at moved
    have unmet :
      Size.next (r.vt.colCount, r.vt.rowCount) cols rows =
        some (Vt.clampDim cols.toNat, Vt.clampDim rows.toNat) :=
      ite_eq_right same
    have lc := (Vt.clampDim_range cols.toNat).2.1
    have lr := (Vt.clampDim_range rows.toNat).2.1
    have uc : (UInt32.ofNat (Vt.clampDim cols.toNat)).toNat = Vt.clampDim cols.toNat :=
      UInt32.toNat_ofNat_of_lt'
        (by
          simp only [UInt32.size]; omega)
    have ur : (UInt32.ofNat (Vt.clampDim rows.toNat)).toNat = Vt.clampDim rows.toNat :=
      UInt32.toNat_ofNat_of_lt'
        (by
          simp only [UInt32.size]; omega)
    rw [moved, unmet]
    refine
      ⟨?_, by
        simp only [Option.getD_some, Prod.mk.injEq]; exact ⟨hdc, hdr⟩, rfl, rfl, by simp, by simp⟩
    simp only [List.filterMap_cons, List.filterMap_nil, Effect.ptySize, uc, ur, Option.toList_some]

/-- What a resize the size rule decides leaves, from the session at `r`: the pty asked the size
`next` gives, the terminal at that size, the records and the next attach's rank as they were, and
no close of the connection `id` and no exit. -/
def ResizeRule (r : State) (out : State × List (Effect Plan)) (next : Option (Nat × Nat))
    (id : Nat) : Prop :=
  out.2.filterMap Effect.ptySize = next.toList ∧
    (out.1.vt.colCount, out.1.vt.rowCount) = next.getD (r.vt.colCount, r.vt.rowCount) ∧
    out.1.clients = r.clients ∧
    out.1.attachSeq = r.attachSeq ∧ Effect.close id ∉ out.2 ∧ Effect.exit ∉ out.2

/-- A resize on behalf of a record gives the size the rule gives when the record sizes the session
and owns its size, and no size otherwise. -/
theorem resizeOwned_rule (r : State) (c : Peer) (id : Nat) :
    ResizeRule r (resizeOwned r c)
      (if c.sizes && (sizeOwner r).any (·.id == c.id) then
        Size.next (r.vt.colCount, r.vt.rowCount) c.cols c.rows
      else none)
      id := by
  unfold resizeOwned
  cases h : (c.sizes && (sizeOwner r).any (·.id == c.id))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, List.not_mem_nil, List.not_mem_nil⟩
  · simp only [↓reduceIte]
    exact resize_rule r c.cols c.rows id

/-- A control resize gives the size the rule gives when no record sizes the session and the
request has no zero, and no size otherwise. -/
theorem controlResize_rule (s : State) (c : Peer) (cols rows : UInt32) (id : Nat) :
    ResizeRule s (controlResize s c cols rows)
      (if (sizeOwner s).isNone && cols != 0 && rows != 0 then
        Size.next (s.vt.colCount, s.vt.rowCount) cols rows
      else none)
      id := by
  unfold controlResize
  cases ho : sizeOwner s with
  | some
    o =>
    simp only [Option.isSome_some, ↓reduceIte, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true]
    exact ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
      Bool.true_and]
    cases z : (cols == 0 || rows == 0)
    · have real : (cols != 0 && rows != 0) = true := by
        simp only [bne, ← Bool.not_or, z, Bool.not_false]
      simp only [Bool.false_eq_true, ↓reduceIte, real]
      obtain ⟨p, d, cl, sq, nc, ne⟩ := resize_rule s cols rows id
      refine ⟨?_, d, cl, sq, ?_, ?_⟩
      · simp [List.filterMap_append, p, Effect.ptySize]
      · simp [nc]
      · simp [ne]
    · have zero : (cols != 0 && rows != 0) = false := by
        simp only [bne, ← Bool.not_or, z, Bool.not_true]
      simp only [↓reduceIte, zero, Bool.false_eq_true]
      exact ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩

/-- Effects without a pty resize ask the pty no size. -/
theorem ptySizes_nil {effs : List (Effect Plan)}
    (h : ∀ cols rows, Effect.resizePty cols rows ∉ effs) : effs.filterMap Effect.ptySize = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e mem
  cases e with
  | resizePty cols rows => exact absurd mem (h cols rows)
  | _ => rfl

/-- Effects without a pty resize after others ask the pty the sizes the others ask. -/
theorem filterMap_append_quiet {l rest : List (Effect Plan)}
    (h : ∀ cols rows, Effect.resizePty cols rows ∉ rest) :
    (l ++ rest).filterMap Effect.ptySize = l.filterMap Effect.ptySize := by
  rw [List.filterMap_append, ptySizes_nil h, List.append_nil]

/-! ## The records a read holds -/

/-- The records `roster` with `b` in place of each that has `a`'s identifier, once `a` took that
place, are the records with `b` there. -/
theorem placed_placed (roster : List Peer) {a b : Peer} (h : b.id = a.id) :
    Size.placed (Size.placed roster a) b = Size.placed roster b := by
  unfold Size.placed
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases hx : (x.id == a.id) = true
  · have hab : (a.id == b.id) = true := by
      rw [h]; exact beq_self_eq_true _
    have hxb : (x.id == b.id) = true := by
      rw [h]; exact hx
    simp only [Function.comp_apply, hx, hab, hxb, ↓reduceIte]
  · have hxb : ¬(x.id == b.id) = true := by
      rw [h]; exact hx
    simp only [Function.comp_apply, hx, hxb, Bool.false_eq_true, ↓reduceIte]

/-- A record with `a`'s identifier among the records `roster` with `a` in place of each that has it
is `a`. -/
theorem placed_mem_id {roster : List Peer} {a c : Peer} (mem : c ∈ Size.placed roster a)
    (hid : c.id = a.id) : c = a := by
  unfold Size.placed at mem
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp mem
  by_cases h : (b.id == a.id) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hid ⊢
    exact absurd (beq_iff_eq.mpr hid) h

/-- A record with another identifier among the records `roster` with `a` in place of each that has
`a`'s is one of `roster`. -/
theorem placed_mem_other {roster : List Peer} {a c : Peer} (mem : c ∈ Size.placed roster a)
    (hid : c.id ≠ a.id) : c ∈ roster := by
  unfold Size.placed at mem
  obtain ⟨b, orig, rfl⟩ := List.mem_map.mp mem
  by_cases h : (b.id == a.id) = true
  · simp only [h, ↓reduceIte] at hid
    exact absurd rfl hid
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact orig

/-- **A record that sizes the session, in place of its own among records each attached before it,
owns the size.** -/
theorem owner_placed_top {roster : List Peer} {c : Peer} (held : ∃ b ∈ roster, b.id = c.id)
    (sized : Size.sizes c = true)
    (top : ∀ b ∈ roster, b.id ≠ c.id → b.attached = true → b.seq < c.seq) :
    Size.owner (Size.placed roster c) = some c := by
  apply Size.owner_top _ sized
  · intro b mem sizes hne
    have orig := placed_mem_other mem hne
    simp only [Size.sizes, Bool.and_eq_true] at sizes
    exact top b orig hne sizes.1.1.1
  · intro b mem hid
    exact placed_mem_id mem hid
  · obtain ⟨b, mem, hb⟩ := held
    unfold Size.placed
    exact List.mem_map.mpr ⟨b, mem, by simp [hb]⟩

/-- Records in place of one identifier that size the session alike, with the same rank while they
do, leave the same size owner, by identifier and rank. -/
theorem owner_placed_keys (roster : List Peer) {a a' : Peer} (hid : a.id = a'.id)
    (sizes : Size.sizes a = Size.sizes a') (seq : Size.sizes a = true → a.seq = a'.seq) :
    (Size.owner (Size.placed roster a)).map (fun c => (c.id, c.seq)) =
      (Size.owner (Size.placed roster a')).map (fun c => (c.id, c.seq)) := by
  unfold Size.placed
  apply Size.owner_keys
  intro b _
  by_cases h : (b.id == a.id) = true
  · have h' : (b.id == a'.id) = true := by
      rw [← hid]; exact h
    simp only [h, h', ↓reduceIte]
    exact ⟨sizes, fun sized => ⟨hid, seq sized⟩⟩
  · have h' : ¬(b.id == a'.id) = true := by
      rw [← hid]; exact h
    simp [h, h']

/-- Size owners alike by identifier and rank own the size for the same identifiers. -/
theorem keys_any {o o' : Option Peer}
    (h : o.map (fun c => (c.id, c.seq)) = o'.map (fun c => (c.id, c.seq))) (x : Nat) :
    o.any (·.id == x) = o'.any (·.id == x) := by cases o <;> cases o' <;> simp_all

/-- Size owners alike by identifier and rank are both none or both some. -/
theorem keys_isNone {o o' : Option Peer}
    (h : o.map (fun c => (c.id, c.seq)) = o'.map (fun c => (c.id, c.seq))) :
    o.isNone = o'.isNone := by cases o <;> cases o' <;> simp_all

/-- Whether a record applies its size, as the session decides it from records that hold it in its
connection's place. -/
theorem owned_eq {s : State} {roster : List Peer} {c : Peer} {id : Nat}
    (clients : s.clients = Size.placed roster c) (hid : c.id = id) :
    (c.sizes && (sizeOwner s).any (·.id == c.id)) =
      (Size.sizes c && (Size.owner (Size.placed roster c)).any (·.id == id)) := by
  rw [sizeOwner_eq, clients, hid]
  rfl

/-- **The session applies a record's size exactly when the size rule does** (`Size.owns`): a
record that sizes the session alike and, unless it attached in the read, ranks alike, and that
ranks above every other attached record once it attached in the read. -/
theorem owns_eq {roster : List Peer} {id : Nat} (held : ∃ b ∈ roster, b.id = id) {c c' : Peer}
    (fresh : Bool) (hid : c.id = id) (hid' : c'.id = id) (sizes : Size.sizes c = Size.sizes c')
    (seq : fresh = false → Size.sizes c = true → c.seq = c'.seq)
    (top : fresh = true → ∀ b ∈ roster, b.id ≠ id → b.attached = true → b.seq < c.seq) :
    (Size.sizes c && (Size.owner (Size.placed roster c)).any (·.id == id)) =
      Size.owns roster c' fresh := by
  unfold Size.owns
  rw [hid', ← sizes]
  cases hs : Size.sizes c
  · rfl
  · simp only [Bool.true_and]
    cases fresh
    · rw [Bool.false_or]
      exact keys_any (owner_placed_keys roster (hid.trans hid'.symm) sizes (seq rfl)) id
    · have above : ∀ b ∈ roster, b.id ≠ c.id → b.attached = true → b.seq < c.seq := by
        rw [hid]
        exact top rfl
      rw [Bool.true_or,
        owner_placed_top
          (by
            rw [hid]; exact held)
          hs above]
      simp [hid]

/-- **How a read's records follow the size rule's reading of its messages** (`Size.ask`), from the
records `roster` the session held as the read began, for the connection `id`: the size rule reads
the connection's record as `v`, with `fresh` whether it attached in the read, while the session at
`r` holds `real` in its place, with the same rights, the same size while attached, the same rank
while it attached before the read, and a rank above every other attached record once it attached in
the read; until it attaches, every attached record ranks below `r`'s next attach; and the session
has not ended, as the size rule reads only a session that has not. -/
structure ReadTracks (roster : List Peer) (id : Nat) (v : Peer) (fresh : Bool) (r : State)
    (real : Peer) : Prop where
  clients : r.clients = Size.placed roster real
  realId : real.id = id
  virtualId : v.id = id
  held : ∃ b ∈ roster, b.id = id
  attached : real.attached = v.attached
  mode : real.mode = v.mode
  size : v.attached = true → real.cols = v.cols ∧ real.rows = v.rows
  seq : fresh = false → v.attached = true → real.seq = v.seq
  fresh :
    fresh = true →
      real.attached = true ∧ ∀ b ∈ roster, b.id ≠ id → b.attached = true → b.seq < real.seq
  next : v.attached = false → ∀ b ∈ roster, b.attached = true → b.seq < r.attachSeq
  unended : r.ended = none

namespace ReadTracks

variable {roster : List Peer} {id : Nat} {v : Peer} {fresh : Bool} {r : State} {real : Peer}

/-- The record the connection's identifier finds is the one the session holds in its place. -/
theorem found (t : ReadTracks roster id v fresh r real) : r.client? id = some real := by
  unfold State.client?
  rw [t.clients, ← t.realId]
  unfold Size.placed
  apply find?_map_set_self real roster
  obtain ⟨b, mem, hb⟩ := t.held
  exact List.find?_isSome.mpr ⟨b, mem, by simp [hb, t.realId]⟩

/-- The connection's rights are those the size rule reads. -/
theorem rights (t : ReadTracks roster id v fresh r real) : Rights.of real = Rights.of v := by
  simp only [Rights.of, t.attached, t.mode]

/-- The session with a record in the connection's place holds `roster` with that record there. -/
theorem setClient (t : ReadTracks roster id v fresh r real) {c : Peer} (hc : c.id = id) :
    (r.setClient c).clients = Size.placed roster c := by
  show Size.placed r.clients c = _
  rw [t.clients]
  exact placed_placed roster (hc.trans t.realId.symm)

/-- A message that keeps the connection's rights, its size while attached, its rank, the next
attach's rank and the session's ending keeps the records following the size rule's reading. -/
theorem keep (t : ReadTracks roster id v fresh r real) {r' : State} {real' : Peer}
    (clients : r'.clients = Size.placed roster real') (realId : real'.id = id)
    (attached : real'.attached = real.attached) (mode : real'.mode = real.mode)
    (size : v.attached = true → real'.cols = real.cols ∧ real'.rows = real.rows)
    (seq : real'.seq = real.seq) (attachSeq : r'.attachSeq = r.attachSeq)
    (ended : r'.ended = r.ended) : ReadTracks roster id v fresh r' real' :=
  ⟨clients, realId, t.virtualId, t.held, attached.trans t.attached, mode.trans t.mode, fun a =>
    ⟨(size a).1.trans (t.size a).1, (size a).2.trans (t.size a).2⟩, fun f a =>
    seq.trans (t.seq f a), fun f =>
    ⟨attached.trans (t.fresh f).1, fun b mem hb ha => by
      rw [seq]; exact (t.fresh f).2 b mem hb ha⟩,
    fun a b mem hb => by
    rw [attachSeq]; exact t.next a b mem hb, ended.trans t.unended⟩

/-- A message that sets the connection's record to one with its rights, size and rank keeps the
records following the size rule's reading. -/
theorem set (t : ReadTracks roster id v fresh r real) {c : Peer} (hid : c.id = real.id)
    (attached : c.attached = real.attached) (mode : c.mode = real.mode) (cols : c.cols = real.cols)
    (rows : c.rows = real.rows) (seq : c.seq = real.seq) {r' : State}
    (clients : r'.clients = (r.setClient c).clients) (attachSeq : r'.attachSeq = r.attachSeq)
    (ended : r'.ended = r.ended) : ReadTracks roster id v fresh r' c :=
  t.keep (clients.trans (t.setClient (hid.trans t.realId))) (hid.trans t.realId) attached mode
    (fun _ => ⟨cols, rows⟩) seq attachSeq ended

/-- A message closes the connection only as a kill from a connection that is no watcher does, or a
`detachAll` from an attached writer. -/
theorem no_close (t : ReadTracks roster id v fresh r real) (m : Msg)
    (kill : m = .kill → v.mode = .readOnly)
    (detach : m = .detachAll → v.mode = .readOnly ∨ v.attached = false) :
    Effect.close id ∉ (onMsg r real m).2 := by
  intro closes
  rcases onMsg_closes r real m id closes with ⟨hm, writable, -⟩ | ⟨hm, writable, c', mem, on, hid⟩
  · rw [t.mode, kill hm] at writable
    simp at writable
  · rcases detach hm with ro | un
    · rw [t.mode, ro] at writable
      simp at writable
    · rw [t.clients] at mem
      have same := placed_mem_id mem (hid.trans t.realId.symm)
      rw [same, t.attached, un] at on
      cases on

end ReadTracks

/-! ## The size rule, message by message -/

/-- What a message the size rule reads on from leaves, from the session at `r`: the pty asked the
size `next` gives, the terminal at that size, no close of the connection, no exit, and the records
following the size rule's reading of the connection as `v` and `fresh`. -/
def MsgGoes (roster : List Peer) (id : Nat) (r : State) (out : State × List (Effect Plan))
    (next : Option (Nat × Nat)) (v : Peer) (fresh : Bool) : Prop :=
  out.2.filterMap Effect.ptySize = next.toList ∧
    (out.1.vt.colCount, out.1.vt.rowCount) = next.getD (r.vt.colCount, r.vt.rowCount) ∧
    Effect.close id ∉ out.2 ∧ Effect.exit ∉ out.2 ∧ ∃ real, ReadTracks roster id v fresh out.1 real

/-- What a message that ends what its read does leaves, from the session at `r`: the session as it
was, no pty size and the connection's close. -/
def MsgStops (id : Nat) (r : State) (out : State × List (Effect Plan)) : Prop :=
  out.1 = r ∧ out.2.filterMap Effect.ptySize = [] ∧ Effect.close id ∈ out.2

/-- What a message leaves, from the session at `r`, as the size rule reads it. -/
def MsgAnswers (roster : List Peer) (id : Nat) (r : State) (out : State × List (Effect Plan)) :
    Option (Option (Nat × Nat) × Peer × Bool) → Prop
  | none => MsgStops id r out
  | some (next, v, fresh) => MsgGoes roster id r out next v fresh

/-- How a message changes the rights the rest of its read starts from, as the size rule reads it:
not at all when it ends what the read does, and otherwise to the rights of the record it leaves. -/
def MsgReads (c : Peer) (m : Msg) (rest : List Msg) :
    Option (Option (Nat × Nat) × Peer × Bool) → Prop
  | none => Rights.read (Rights.of c) (m :: rest) = Rights.of c
  | some (_, c', _) => Rights.read (Rights.of c) (m :: rest) = Rights.read (Rights.of c') rest

/-- The size rule's reading of a message changes the rights the rest of its read starts from as the
message does (`Rights.read`). -/
theorem Size.ask_reads (roster : List Peer) (c : Peer) (fresh : Bool) (size : Nat × Nat) (m : Msg)
    (rest : List Msg) : MsgReads c m rest (Size.ask roster c fresh size m) := by
  cases m with
  | attach mode cols rows =>
    cases ha : c.attached <;> simp [Size.ask, ha, MsgReads, Rights.read, Rights.of]
  | resize cols rows =>
    cases ha : c.attached <;> simp [Size.ask, ha, MsgReads, Rights.read, Rights.of]
  | kill => cases hm : c.mode <;> simp [Size.ask, hm, MsgReads, Rights.read, Rights.of]
  | detachAll =>
    cases hm : c.mode <;> cases ha : c.attached <;>
      simp [Size.ask, hm, ha, MsgReads, Rights.read, Rights.of]
  | _ => simp [Size.ask, MsgReads, Rights.read]

section Messages

variable {roster : List Peer} {id : Nat} {v : Peer} {fresh : Bool} {r : State} {real : Peer}

/-- A message other than an attach or a resize, which leaves the terminal as it was and closes the
connection only as a stop does, asks the pty no size. -/
theorem goes_quiet (t : ReadTracks roster id v fresh r real) (m : Msg)
    (attach : ∀ mode cols rows, m ≠ .attach mode cols rows)
    (resize : ∀ cols rows, m ≠ .resize cols rows) (kill : m = .kill → v.mode = .readOnly)
    (detach : m = .detachAll → v.mode = .readOnly ∨ v.attached = false)
    (vt : (onMsg r real m).1.vt = r.vt)
    (tracks : ∃ real', ReadTracks roster id v fresh (onMsg r real m).1 real') :
    MsgGoes roster id r (onMsg r real m) none v fresh := by
  refine
    ⟨ptySizes_nil fun cols rows mem => ?_, by
      rw [vt]; rfl, t.no_close m kill detach, onMsg_no_exit r real m, tracks⟩
  obtain ⟨mode, w, h, which, -⟩ := onMsg_resizePty_source r real m cols rows mem
  rcases which with rfl | rfl
  · exact attach mode w h rfl
  · exact resize w h rfl

/-- An attach of a connection not yet attached, to a session that has not ended, is its record's
resize, as the size owner, and effects that resize nothing. -/
theorem onMsg_attach_fresh (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) (unended : s.ended = none) :
    (onMsg s c (.attach mode cols rows)).1 =
        (resizeOwned
            {
              s.setClient
                { c with
                  attached := true, mode, seq := s.attachSeq, cols, rows,
                  joined := Output.passes s.scan } with
              attachSeq := s.attachSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
              finished := none, unseenLines := false }
            { c with
              attached := true, mode, seq := s.attachSeq, cols, rows,
              joined := Output.passes s.scan }).1 ∧
      (onMsg s c (.attach mode cols rows)).2.filterMap Effect.ptySize =
        (resizeOwned
              {
                s.setClient
                  { c with
                    attached := true, mode, seq := s.attachSeq, cols, rows,
                    joined := Output.passes s.scan } with
                attachSeq := s.attachSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
                finished := none, unseenLines := false }
              { c with
                attached := true, mode, seq := s.attachSeq, cols, rows,
                joined := Output.passes s.scan }).2.filterMap
          Effect.ptySize := by
  unfold onMsg
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte, setClient_ended, unended]
  refine ⟨trivial, ?_⟩
  rw [List.append_assoc]
  apply filterMap_append_quiet
  intro cols' rows' mem
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | mem
  · unfold focusEffects at mem
    split at mem <;> simp at mem
  · cases mem

/-- **An attach of a connection not yet attached applies its size exactly when the size rule
does**, as its record then owns the size, ranking above every connection attached before it. -/
theorem tracks_attach (t : ReadTracks roster id v fresh r real) (mode : Mode) (cols rows : UInt32)
    (ha : v.attached = false) :
    MsgGoes roster id r (onMsg r real (.attach mode cols rows))
      (if
          Size.owns roster
            { v with
              attached := true, mode, cols, rows }
            true then
        Size.next (r.vt.colCount, r.vt.rowCount) cols rows
      else none)
      { v with
        attached := true, mode, cols, rows }
      true := by
  obtain ⟨state, sizes⟩ := onMsg_attach_fresh r real mode cols rows (t.attached.trans ha) t.unended
  have ended := onMsg_ended r real (.attach mode cols rows)
  rw [state] at ended
  have clients :
    ({
            r.setClient
              { real with
                attached := true, mode, seq := r.attachSeq, cols, rows,
                joined := Output.passes r.scan } with
            attachSeq := r.attachSeq + 1, lookSeq := r.outSeq, asking := false, notice := none,
            finished := none, unseenLines := false } :
          State).clients =
      Size.placed roster
        { real with
          attached := true, mode, seq := r.attachSeq, cols, rows,
          joined := Output.passes r.scan } :=
    t.setClient (c :=
      { real with
        attached := true, mode, seq := r.attachSeq, cols, rows, joined := Output.passes r.scan })
      t.realId
  have cond :=
    (owned_eq clients t.realId).trans
      (owns_eq (c' :=
        { v with
          attached := true, mode, cols, rows })
        t.held true t.realId t.virtualId rfl (fun h => absurd h (by decide))
        (fun _ b mem _ hb => t.next ha b mem hb))
  obtain ⟨p, d, cl, -, -, -⟩ :=
    resizeOwned_rule
      {
        r.setClient
          { real with
            attached := true, mode, seq := r.attachSeq, cols, rows,
            joined := Output.passes r.scan } with
        attachSeq := r.attachSeq + 1, lookSeq := r.outSeq, asking := false, notice := none,
        finished := none, unseenLines := false }
      { real with
        attached := true, mode, seq := r.attachSeq, cols, rows, joined := Output.passes r.scan }
      id
  rw [cond] at p d
  refine
    ⟨sizes.trans p, by
      rw [state]; exact d, t.no_close _ (by simp) (by simp), onMsg_no_exit _ _ _,
      { real with
        attached := true, mode, seq := r.attachSeq, cols, rows, joined := Output.passes r.scan },
      ?_⟩
  rw [state]
  exact
    ⟨cl.trans clients, t.realId, t.virtualId, t.held, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h =>
      absurd h (by decide), fun _ => ⟨rfl, fun b mem _ hb => t.next ha b mem hb⟩, fun h =>
      (nomatch h), ended.trans t.unended⟩

/-- **A resize from an attached connection applies its size exactly when the size rule does.** -/
theorem tracks_resize_attached (t : ReadTracks roster id v fresh r real) (cols rows : UInt32)
    (ha : v.attached = true) :
    MsgGoes roster id r (onMsg r real (.resize cols rows))
      (if
          Size.owns roster
            { v with
              cols, rows }
            fresh then
        Size.next (r.vt.colCount, r.vt.rowCount) cols rows
      else none)
      { v with
        cols, rows }
      fresh := by
  have e :
    onMsg r real (.resize cols rows) =
      resizeOwned
        (r.setClient
          { real with
            cols, rows })
        { real with
          cols, rows } := by
    unfold onMsg
    dsimp only
    simp only [setClient_ended, t.unended, t.attached, ha, ↓reduceIte]
  have clients :
    (r.setClient
          { real with
            cols, rows }).clients =
      Size.placed roster
        { real with
          cols, rows } :=
    t.setClient (c :=
      { real with
        cols, rows })
      t.realId
  have cond :=
    (owned_eq clients t.realId).trans
      (owns_eq (c' :=
        { v with
          cols, rows })
        t.held fresh t.realId t.virtualId (by simp only [Size.sizes, t.attached, t.mode])
        (fun f _ => t.seq f ha) (fun f => (t.fresh f).2))
  obtain ⟨p, d, cl, -, nc, ne⟩ :=
    resizeOwned_rule
      (r.setClient
        { real with
          cols, rows })
      { real with
        cols, rows }
      id
  rw [cond] at p d
  have ended := onMsg_ended r real (.resize cols rows)
  rw [e] at ended ⊢
  refine
    ⟨p, d, nc, ne,
      { real with
        cols, rows },
      ?_⟩
  exact
    ⟨cl.trans clients, t.realId, t.virtualId, t.held, t.attached, t.mode, fun _ => ⟨rfl, rfl⟩,
      fun f _ => t.seq f ha, fun f => t.fresh f, fun h => (nomatch h.symm.trans ha),
      ended.trans t.unended⟩

/-- **A control resize applies its size exactly when the size rule does**: while no record sizes
the session, and with no zero in it. -/
theorem tracks_resize_control (t : ReadTracks roster id v fresh r real) (cols rows : UInt32)
    (ha : v.attached = false) :
    MsgGoes roster id r (onMsg r real (.resize cols rows))
      (if (Size.owner (Size.placed roster v)).isNone && cols != 0 && rows != 0 then
        Size.next (r.vt.colCount, r.vt.rowCount) cols rows
      else none)
      v fresh := by
  have hra : real.attached = false := t.attached.trans ha
  have ended := onMsg_ended r real (.resize cols rows)
  rw [onMsg_resize_control r real cols rows hra t.unended] at ended ⊢
  have clients :
    (r.setClient
          { real with
            cols, rows }).clients =
      Size.placed roster
        { real with
          cols, rows } :=
    t.setClient (c :=
      { real with
        cols, rows })
      t.realId
  have unowned :
    (sizeOwner
          (r.setClient
            { real with
              cols, rows })).isNone =
      (Size.owner (Size.placed roster v)).isNone := by
    rw [sizeOwner_eq, clients]
    exact
      keys_isNone
        (owner_placed_keys roster (t.realId.trans t.virtualId.symm)
          (by simp only [Size.sizes, hra, ha, Bool.false_and])
          (fun h => by simp [Size.sizes, hra] at h))
  obtain ⟨p, d, cl, sq, nc, ne⟩ :=
    controlResize_rule
      (r.setClient
        { real with
          cols, rows })
      { real with
        cols, rows }
      cols rows id
  rw [unowned] at p d
  refine
    ⟨p, d, nc, ne,
      { real with
        cols, rows },
      ?_⟩
  exact t.keep (cl.trans clients) t.realId rfl rfl (fun h => nomatch h.symm.trans ha) rfl sq ended

/-- **Each message leaves what the size rule's reading of it says** (`Size.ask`): the sizes it asks
the pty, the terminal's size, and either its read's stop or the records following the reading. -/
theorem onMsg_tracks (t : ReadTracks roster id v fresh r real) (m : Msg) :
    MsgAnswers roster id r (onMsg r real m)
      (Size.ask roster v fresh (r.vt.colCount, r.vt.rowCount) m) := by
  have w : (Mode.writable == Mode.readOnly) = false := rfl
  have ro : (Mode.readOnly == Mode.readOnly) = true := rfl
  cases m with
  | attach mode cols rows =>
    cases ha : v.attached
    · simp only [Size.ask, ha, Bool.false_eq_true, ↓reduceIte, MsgAnswers]
      exact tracks_attach t mode cols rows ha
    · simp only [Size.ask, ha, ↓reduceIte, MsgAnswers]
      rw [onMsg_attach_already r real mode cols rows (t.attached.trans ha)]
      exact ⟨rfl, rfl, by simp, by simp, real, t⟩
  | resize cols rows =>
    cases ha : v.attached
    · simp only [Size.ask, ha, Bool.false_eq_true, ↓reduceIte, MsgAnswers]
      exact tracks_resize_control t cols rows ha
    · simp only [Size.ask]
      rw [ite_eq_left ha]
      exact tracks_resize_attached t cols rows ha
  | kill =>
    cases hv : v.mode
    · simp only [Size.ask, hv, w, Bool.false_eq_true, ↓reduceIte, MsgAnswers]
      have e : onMsg r real .kill = (r, [.stopProgram, .close real.id]) := by
        simp only [onMsg, t.mode, hv, w, Bool.false_eq_true, ↓reduceIte, t.unended]
      rw [e]
      exact ⟨rfl, rfl, by simp [t.realId]⟩
    · simp only [Size.ask, hv, ro, ↓reduceIte, MsgAnswers]
      have e : (onMsg r real .kill).1 = r := by simp only [onMsg, t.mode, hv, ro, ↓reduceIte]
      exact
        goes_quiet t .kill (by simp) (by simp) (fun _ => hv) (by simp) (by rw [e])
          ⟨real, by
            rw [e]; exact t⟩
  | detachAll =>
    cases hv : v.mode
    · have e :
        onMsg r real .detachAll =
          (r,
            (r.clients.filter (·.attached)).map (fun c' => Effect.close c'.id) ++
              [.send real.id .done]) := by
        simp only [onMsg, t.mode, hv, w, Bool.false_eq_true, ↓reduceIte]
      cases ha : v.attached
      · simp only [Size.ask, hv, ha, w, Bool.not_false, Bool.or_true, ↓reduceIte, MsgAnswers]
        exact
          goes_quiet t .detachAll (by simp) (by simp) (by simp) (fun _ => Or.inr ha) (by rw [e])
            ⟨real, by
              rw [e]; exact t⟩
      · simp only [Size.ask, hv, ha, w, Bool.not_true, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, MsgAnswers]
        rw [e]
        refine ⟨rfl, ptySizes_nil fun cols rows mem => by simp at mem, ?_⟩
        apply List.mem_append_left
        exact
          List.mem_map.mpr
            ⟨real, List.mem_filter.mpr ⟨client?_mem t.found, by simp [t.attached, ha]⟩, by
              simp [t.realId]⟩
    · simp only [Size.ask, hv, ro, Bool.true_or, ↓reduceIte, MsgAnswers]
      have e : (onMsg r real .detachAll).1 = r := by simp only [onMsg, t.mode, hv, ro, ↓reduceIte]
      exact
        goes_quiet t .detachAll (by simp) (by simp) (by simp) (fun _ => Or.inl hv) (by rw [e])
          ⟨real, by
            rw [e]; exact t⟩
  | info =>
    simp only [Size.ask, MsgAnswers]
    have e : (onMsg r real .info).1 = r := rfl
    exact
      goes_quiet t .info (by simp) (by simp) (by simp) (by simp) (by rw [e])
        ⟨real, by
          rw [e]; exact t⟩
  | history =>
    simp only [Size.ask, MsgAnswers]
    have e : (onMsg r real .history).1 = r := rfl
    exact
      goes_quiet t .history (by simp) (by simp) (by simp) (by simp) (by rw [e])
        ⟨real, by
          rw [e]; exact t⟩
  | screen =>
    simp only [Size.ask, MsgAnswers]
    have e :
      (onMsg r real .screen).1 =
        { r with
          lookSeq := r.outSeq, asking := false, notice := none, finished := none,
          unseenLines := false } :=
      rfl
    exact
      goes_quiet t .screen (by simp) (by simp) (by simp) (by simp) (congrArg (·.vt) e)
        ⟨real, by
          rw [e]; exact t.keep t.clients t.realId rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl⟩
  | wait =>
    simp only [Size.ask, MsgAnswers]
    cases he : r.ended with
    | some ending =>
      have e : (onMsg r real .wait).1 = r := by simp only [onMsg, he]
      exact
        goes_quiet t .wait (by simp) (by simp) (by simp) (by simp) (by rw [e])
          ⟨real, by
            rw [e]; exact t⟩
    | none =>
      have e : (onMsg r real .wait).1 = r.setClient { real with waiting := true } := by
        simp only [onMsg, he]
      exact
        goes_quiet t .wait (by simp) (by simp) (by simp) (by simp)
          (by
            rw [e]; rfl)
          ⟨{ real with waiting := true }, by
            rw [e];
            exact t.set (c := { real with waiting := true }) rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  | input bytes =>
    simp only [Size.ask, MsgAnswers]
    have e : (onMsg r real (.input bytes)).1 = r := by
      unfold onMsg
      dsimp only
      repeat' split
      all_goals rfl
    exact
      goes_quiet t _ (by simp) (by simp) (by simp) (by simp) (by rw [e])
        ⟨real, by
          rw [e]; exact t⟩
  | upgrade exe =>
    simp only [Size.ask, MsgAnswers]
    have e : (onMsg r real (.upgrade exe)).1 = r := by
      unfold onMsg
      dsimp only
      repeat' split
      all_goals rfl
    exact
      goes_quiet t _ (by simp) (by simp) (by simp) (by simp) (by rw [e])
        ⟨real, by
          rw [e]; exact t⟩
  | _ =>
    simp only [Size.ask, MsgAnswers]
    apply goes_quiet t _ (by simp) (by simp) (by simp) (by simp)
    · simp only [onMsg]
    · exact
        ⟨real, by
          simp only [onMsg]; exact t⟩

end Messages

/-! ## A read -/

/-- The last size of sizes after a first that may be none. -/
theorem getLast_append_getD (o : Option (Nat × Nat)) (l : List (Nat × Nat)) (d : Nat × Nat) :
    (o.toList ++ l).getLast?.getD d = l.getLast?.getD (o.getD d) := by
  cases o with
  | none => rfl
  | some p => simp [List.getLast?_cons]

/-- **A read's messages leave what the size rule's reading of them says**, from records that
follow the reading, while nothing asked the connection's close or the daemon's exit: the sizes the
rule gives the pty, after those asked before, the terminal at the last of them, and the rights the
messages give the connection (`Rights.read`). -/
theorem feedMsgs_tracks (roster : List Peer) (id : Nat) :
    ∀ (msgs : List Msg) (v : Peer) (fresh : Bool) (r : State) (acc : List (Effect Plan))
      (real : Peer),
      ReadTracks roster id v fresh r real →
        Effect.close id ∉ acc →
        Effect.exit ∉ acc →
        (feedMsgs id msgs (r, acc)).2.filterMap Effect.ptySize =
            acc.filterMap Effect.ptySize ++
              Size.asks roster v fresh (r.vt.colCount, r.vt.rowCount) msgs ∧
          ((feedMsgs id msgs (r, acc)).1.vt.colCount, (feedMsgs id msgs (r, acc)).1.vt.rowCount) =
            (Size.asks roster v fresh (r.vt.colCount, r.vt.rowCount) msgs).getLast?.getD
              (r.vt.colCount, r.vt.rowCount) ∧
          ((feedMsgs id msgs (r, acc)).1.client? id).map Rights.of =
            some (Rights.read (Rights.of v) msgs)
  | [], v, fresh, r, acc, real, t, _, _ => by
    refine ⟨by simp [feedMsgs, Size.asks], by simp [feedMsgs, Size.asks], ?_⟩
    simp only [feedMsgs, List.foldl_nil, t.found, Option.map_some, Rights.read, t.rights]
  | m :: rest, v, fresh, r, acc, real, t, hclose, hexit => by
    have split : feedMsgs id (m :: rest) (r, acc) = feedMsgs id rest (feedMsgs id [m] (r, acc)) :=
      feedMsgs_append id [m] rest (r, acc)
    rw [split, feedMsgs_one id m (r, acc) hclose hexit t.found]
    have answers := onMsg_tracks t m
    have reads := Size.ask_reads roster v fresh (r.vt.colCount, r.vt.rowCount) m rest
    cases hask : Size.ask roster v fresh (r.vt.colCount, r.vt.rowCount) m with
    | none =>
      rw [hask] at answers reads
      have reads : Rights.read (Rights.of v) (m :: rest) = Rights.of v := reads
      obtain ⟨same, sizes, closed⟩ := answers
      rw [feedMsgs_after_close id rest _ (List.mem_append_right _ closed)]
      simp only [Size.asks, hask]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.filterMap_append, sizes]
      · simp only [List.getLast?_nil, Option.getD_none, same]
      · simp only [same, t.found, Option.map_some, reads, t.rights]
    | some a =>
      obtain ⟨next, v', fresh'⟩ := a
      rw [hask] at answers reads
      have reads : Rights.read (Rights.of v) (m :: rest) = Rights.read (Rights.of v') rest := reads
      obtain ⟨sizes, dims, nclose, nexit, real', t'⟩ := answers
      obtain ⟨ihs, ihd, ihr⟩ :=
        feedMsgs_tracks roster id rest v' fresh' (onMsg r real m).1 (acc ++ (onMsg r real m).2)
          real' t' (by simp [hclose, nclose]) (by simp [hexit, nexit])
      rw [dims] at ihs ihd
      simp only [Size.asks, hask]
      refine ⟨?_, ?_, ?_⟩
      · rw [ihs, List.filterMap_append, sizes, List.append_assoc]
      · rw [ihd, getLast_append_getD]
      · rw [ihr, reads]

/-- A message starts from the record the session holds of its connection, which the size rule
reads as it stands, at a state whose connections are held as a boot's trace holds them, of a
session that has not ended. -/
theorem msg_start {s : State} {id : Nat} {c : Peer} (held : Held s) (hc : s.client? id = some c)
    (unended : s.ended = none) : ReadTracks s.clients id c false s c :=
  ⟨(congrArg (·.clients) (setClient_found held.1 hc)).symm, client?_id hc, client?_id hc,
    ⟨c, client?_mem hc, client?_id hc⟩, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun h =>
    absurd h Bool.false_ne_true, fun _ b mem hb => (held.2 b mem).1 hb, unended⟩

/-- **A message asks the pty exactly the sizes the size rule gives it**, from the record the
session holds of its connection, before the session ended, leaves the terminal at the last of
them, and gives the connection the rights it gives it. -/
theorem step_msg_read {s : State} {id : Nat} {m : Msg} {c : Peer} (held : Held s)
    (hc : s.client? id = some c) (unended : s.ended = none) :
    (step s (.msg id m)).2.filterMap Effect.ptySize =
        Size.asks s.clients c false (s.vt.colCount, s.vt.rowCount) [m] ∧
      ((step s (.msg id m)).1.vt.colCount, (step s (.msg id m)).1.vt.rowCount) =
        (Size.asks s.clients c false (s.vt.colCount, s.vt.rowCount) [m]).getLast?.getD
          (s.vt.colCount, s.vt.rowCount) ∧
      ((step s (.msg id m)).1.client? id).map Rights.of = some (Rights.read (Rights.of c) [m]) := by
  rw [step_msg]
  obtain ⟨p, d, rights⟩ :=
    feedMsgs_tracks s.clients id [m] c false s [] c (msg_start held hc unended) List.not_mem_nil
      List.not_mem_nil
  exact ⟨p, d, rights⟩

/-- **A message gives the connection the rights `Rights.read` gives it**, from the record the
session holds of it, whether or not the session ended. -/
theorem step_msg_rights {s : State} {id : Nat} {c : Peer} (hc : s.client? id = some c) (m : Msg) :
    ((step s (.msg id m)).1.client? id).map Rights.of = some (Rights.read (Rights.of c) [m]) := by
  have own := client?_id hc
  subst own
  rw [step_msg_some hc]
  by_cases asks : ∃ mode cols rows, m = .attach mode cols rows
  · obtain ⟨mode, cols, rows, rfl⟩ := asks
    cases ha : c.attached
    · obtain ⟨c', found, attached, moded⟩ := onMsg_attach_rights s c mode cols rows hc ha
      rw [found]
      simp [Rights.read, Rights.of, ha, attached, moded]
    · rw [onMsg_attach_already s c mode cols rows ha]
      simp [hc, Rights.read, Rights.of, ha]
  · obtain ⟨c', found, attached, moded⟩ :=
      onMsg_rights s c m hc fun mode cols rows h => asks ⟨mode, cols, rows, h⟩
    rw [found]
    cases m <;>
      first
      | exact (asks ⟨_, _, _, rfl⟩).elim
      | simp [Rights.read, Rights.of, attached, moded]

/-- Once the session ended, a message asks the pty no size. -/
theorem onMsg_ended_unsized (s : State) (c : Peer) (m : Msg) (ended : s.ended.isSome = true)
    (cols rows : UInt32) : Effect.resizePty cols rows ∉ (onMsg s c m).2 := by
  intro mem
  obtain ⟨_, _, _, which, -⟩ := onMsg_resizePty_source s c m cols rows mem
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ended
  rcases which with rfl | rfl
  · unfold onMsg at mem
    dsimp only at mem
    split at mem
    · simp at mem
    · simp only [setClient_ended, he] at mem
      (try split at mem) <;> simp at mem
  · unfold onMsg at mem
    dsimp only at mem
    simp only [setClient_ended, he] at mem
    (try split at mem) <;> simp at mem

/-- Once the session ended, a message leaves the terminal as it was. -/
theorem onMsg_ended_vt (s : State) (c : Peer) (m : Msg) (ended : s.ended.isSome = true) :
    (onMsg s c m).1.vt = s.vt := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ended
  cases m
  all_goals
    unfold onMsg
    dsimp only
    try simp only [setClient_ended, he]
    repeat' split
  all_goals rfl

/-- **Once the session ended, no event asks the pty a size.** -/
theorem step_ended_unsized (s : State) (ended : s.ended.isSome = true) (ev : Event) :
    (step s ev).2.filterMap Effect.ptySize = [] := by
  refine ptySizes_nil fun cols rows mem => ?_
  obtain ⟨_, c, hc, m, rfl, -⟩ := step_resizePty_source s ev cols rows mem
  rw [step_msg_some hc] at mem
  exact onMsg_ended_unsized s c m ended cols rows mem

/-- **Once the session ended, a message leaves the terminal as it was.** -/
theorem step_msg_ended_vt (s : State) (ended : s.ended.isSome = true) (id : Nat) (m : Msg) :
    (step s (.msg id m)).1.vt = s.vt := by
  cases hc : s.client? id with
  | none => simp [step, hc]
  | some c =>
    rw [step_msg_some hc]
    exact onMsg_ended_vt s c m ended

/-- A connection's close asks the pty no size. -/
theorem closeClient_unsized (s : State) (id : Nat) (cols rows : UInt32) :
    Effect.resizePty cols rows ∉ (closeClient s id).2 := by
  unfold closeClient focusEffects
  dsimp only
  repeat' split
  all_goals simp

/-! ## Every event -/

/-- A roster that marks at most whether each connection attached during a string keeps every
connection's rights. -/
theorem marks_rights {s t : State}
    (marks :
      ∃ f : Peer → Bool,
        t.clients = s.clients ∨ t.clients = s.clients.map fun c => { c with joined := f c })
    (id : Nat) : (t.client? id).map Rights.of = (s.client? id).map Rights.of := by
  obtain ⟨f, e | e⟩ := marks
  · rw [State.client?, State.client?, e]
  · rw [client?_marks f e]
    cases s.client? id <;> rfl

/-- **Every event leaves a connection the rights `Rights.after` gives it.** -/
theorem step_rights (s : State) (ev : Event) (id : Nat) :
    ((step s ev).1.client? id).map Rights.of = Rights.after s.client? s.clients.length ev id := by
  cases ev with
  | connected i =>
    simp only [Rights.after]
    by_cases hopen : (s.client? i).isSome = true
    · rw [step_connected_open s i hopen]
      by_cases hi : i = id
      · subst hi
        have shut : (s.client? i).isNone = false := by cases h : s.client? i <;> simp_all
        simp [shut]
      · simp [hi]
    · have fresh : s.client? i = none := by simpa using hopen
      by_cases cap : s.clients.length < maxClients
      · rw [step_connected_admitted s i fresh cap]
        by_cases hi : i = id
        · subst hi
          simp only [State.client?] at fresh
          simp [State.client?, List.find?_append, fresh, cap, Rights.of]
        · simp only [State.client?]
          simp [List.find?_append, hi, Option.or_none]
      · rw [step_connected_refused s i fresh (by omega)]
        by_cases hi : i = id
        · subst hi
          simp [fresh, cap]
        · simp [hi]
  | msg i m =>
    simp only [Rights.after]
    by_cases hi : i = id
    · subst hi
      cases hc : s.client? i with
      | none => simp [step, hc]
      | some c =>
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
        exact step_msg_rights hc m
    · have hne : (i == id) = false := by simpa using hi
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [step_msg, feedMsgs_other i [m] (s, []) (Ne.symm hi)]
  | malformed i =>
    simp only [Rights.after]
    cases hc : s.client? i with
    | none =>
      rw [step_malformed_none s i hc]
      by_cases hi : i = id
      · subst hi
        simp [hc]
      · have hne : (i == id) = false := by simpa using hi
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
    | some c =>
      rw [step_malformed s i c hc]
      by_cases hi : i = id
      · subst hi
        simp [closeClient_client?]
      · have hne : (i == id) = false := by simpa using hi
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [State.client?, closeClient_clients]
        rw [find?_filter_drop i id (Ne.symm hi)]
  | closed i =>
    simp only [Rights.after]
    show ((closeClient s i).1.client? id).map Rights.of = _
    by_cases hi : i = id
    · subst hi
      simp [closeClient_client?]
    · have hne : (i == id) = false := by simpa using hi
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      simp only [State.client?, closeClient_clients]
      rw [find?_filter_drop i id (Ne.symm hi)]
  | ptyOut chunk => exact marks_rights (ptyOut_marks s chunk) id
  | childExited outcome =>
    exact marks_rights ⟨fun _ => false, .inr (childExited_marks s outcome)⟩ id
  | stopped outcome => exact marks_rights ⟨fun _ => false, .inr (stopped_marks s outcome)⟩ id
  | signal signal => exact marks_rights ⟨fun _ => false, .inr (signal_marks s signal)⟩ id
  | tick now =>
    simp only [Rights.after, step]
    split <;> rfl
  | observed observation => rfl
  | checkpointFailed => rfl
  | notified datagram => rfl
  | dropped i
    n =>
    show ((s.countDrop i n).client? id).map Rights.of = (s.client? id).map Rights.of
    rw [client?_countDrop]
    cases s.client? id with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      split <;> rfl

/-- **Every event asks the pty exactly the sizes the size rule owes it** (`Size.owed`), before the
session ended. -/
theorem step_owed (s : State) (held : Held s) (unended : s.ended = none) (ev : Event) :
    (step s ev).2.filterMap Effect.ptySize =
      Size.owed s.client? s.clients (s.vt.colCount, s.vt.rowCount) ev := by
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc, Size.owed]
    | some c =>
      simp only [Size.owed, hc]
      exact (step_msg_read held hc unended).1
  | malformed id =>
    simp only [Size.owed]
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      refine ptySizes_nil fun cols rows mem => ?_
      rcases List.mem_cons.mp mem with h | h
      · cases h
      · split at h
        · simp at h
        · exact closeClient_unsized s id cols rows h
  | _ =>
    simp only [Size.owed]
    refine ptySizes_nil fun cols rows mem => ?_
    obtain ⟨_, _, _, _, src, -⟩ := step_resizePty_source s _ cols rows mem
    cases src

/-- **A message leaves the terminal the size the size rule gives it** (`Size.after`), before the
session ended. -/
theorem step_after (s : State) (held : Held s) (unended : s.ended = none) (id : Nat) (m : Msg) :
    ((step s (.msg id m)).1.vt.colCount, (step s (.msg id m)).1.vt.rowCount) =
      Size.after s.client? s.clients (s.vt.colCount, s.vt.rowCount) (.msg id m) := by
  unfold Size.after
  cases hc : s.client? id with
  | none => simp [step, hc, Size.owed]
  | some c =>
    simp only [Size.owed, hc]
    exact (step_msg_read held hc unended).2.1

/-! ## The derivations -/

/-- **The session keeps `writers_only`'s authority** (`WritersOnly`), booted or loaded from a
handoff that holds its connections as a boot's trace holds them (`Held`) and has not ended, as
`Handoff.load` asks: at every state it reaches, a message from a connection that cannot write, and
bytes from it its framer cannot read, ask only effects addressed to it and saves, a message this
version does not know asks exactly its refusal, and both messages leave the screen as it was; every
event leaves a connection the rights its messages give it; before the session ended, every event
asks the pty exactly the sizes the size rule owes it, and a message leaves the terminal the size
the rule gives it, and after, no event asks a size and no message changes it; bytes a framer cannot
read leave the screen as it was; and a writer's `detachAll` closes every attached connection and
answers `done`, and its `upgrade`, from a connection not attached, before the session ended, asks
that upgrade alone. -/
theorem writers_only_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Held s)
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none) :
    WritersOnly State.boot load step State.client? State.peers State.terminal
      (fun s => (s.terminal.colCount, s.terminal.rowCount)) := by
  intro o pre ev id m
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      have held := reach_held loaded reached
      simp only [Option.all_some, Bool.and_eq_true]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases hi : Rights.inert (s.client? id)
        · rfl
        · obtain ⟨msg, -, malformed⟩ := step_inert s id m hi
          simp [msg, malformed]
      · cases hc : s.client? id with
        | none => rfl
        | some c =>
          simp only [Option.all_some]
          cases hu : Unknown.is m
          · rfl
          · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
            exact (step_unknown s id hc hu).1
      · exact beq_iff_eq.mpr (step_rights s ev id)
      · cases fresh : Trace.unended pre
        · simp only [Bool.cond_false]
          exact beq_iff_eq.mpr (step_ended_unsized s (reach_ended fresh reached) ev)
        · simp only [Bool.cond_true]
          exact beq_iff_eq.mpr (step_owed s held (reach_unended unended fresh reached) ev)
      · cases fresh : Trace.unended pre
        · simp only [Bool.cond_false]
          have still := step_msg_ended_vt s (reach_ended fresh reached) id m
          exact beq_iff_eq.mpr (by simp only [State.terminal, still])
        · simp only [Bool.cond_true]
          exact beq_iff_eq.mpr (step_after s held (reach_unended unended fresh reached) id m)
  · rw [reach_snoc, Option.map_map]
    cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Function.comp_apply]
      cases hk : (Rights.inert (s.client? id) || Unknown.is m)
      · rfl
      · simp only [Bool.cond_true]
        simp only [Bool.or_eq_true] at hk
        rcases hk with inert | known
        · exact congrArg some (step_inert s id m inert).2.1
        · cases hc : s.client? id with
          | none => simp [step, hc]
          | some c => exact congrArg some (step_unknown s id hc known).2
  · rw [reach_snoc, Option.map_map]
    cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Function.comp_apply]
      cases hc : s.client? id with
      | none => simp [step_malformed_none s id hc]
      | some c =>
        rw [step_malformed s id c hc]
        exact congrArg some (closeClient_vt s id)
  · intro s reached c hc writer
    have own := client?_id hc
    subst own
    refine ⟨?_, fun unattached fresh exe => ?_⟩
    · rw [step_msg_some hc .detachAll]
      simp [onMsg, writer, DetachAll.effects, State.peers]
    · rw [step_msg_some hc (.upgrade exe)]
      simp [onMsg, writer, unattached, reach_unended unended fresh reached]

/-- **The session never records typed input** (`InputUnrecorded`), booted or loaded from a
handoff: from every origin, two traces that differ only in the input their messages carry reach
the same state and ask the same effects but for what they write the program. -/
theorem input_unrecorded_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    InputUnrecorded State.boot load step := by
  intro o evs evs' typed
  unfold reach
  cases o.start State.boot load with
  | none => exact ⟨rfl, rfl⟩
  | some s =>
    obtain ⟨st, eff⟩ := trace_typed s evs evs' typed
    refine ⟨?_, ?_⟩ <;> simp only [Option.map_some, st, eff]

end Linger.Session
