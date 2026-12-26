module

public import Linger.Session.CoreSpec.Events
import all Linger.Session.CoreCode
import all Linger.Session.Proofs.Ending
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Unrecorded
import Linger.Session.Proofs.Machine

/-! # Only a writer changes the session, and the pty has the size the size rule gives it

A message from a connection that cannot write, and bytes from it its framer cannot read, ask only
effects addressed to it, and the message leaves the screen as it was; a message this version does
not know asks exactly its refusal; a connection's messages alone give it its rights; every event
keeps the records in the order their connections connected; and every event asks the pty exactly
the sizes the size rule owes it and leaves the terminal and the records as the rule leaves them,
read from the records the session holds and the terminal's modes and size, at every state a daemon
runs, and a writer's `detachAll` asks the save its tick would ask (`writers_only_holds`). What a
writer types reaches no state but the text of a paste's pieces a record holds, and no effect but
its own delivery, from every origin (`input_unrecorded_holds`).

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
leaves the terminal as it was; so do bytes from it its framer cannot read, from a session that
holds each connection once. -/
theorem step_inert (s : State) (id : Nat) (m : Msg) (inert : Rights.inert (s.client? id) = true)
    (nodup : (s.clients.map (·.id)).Nodup) :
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
    have hcl := closeClient_watcher s id hc (hw c hc).2 nodup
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
          .resizePty (UInt32.ofNat (r.vt.resize cols.toNat rows.toNat).colCount)
              (UInt32.ofNat (r.vt.resize cols.toNat rows.toNat).rowCount) ::
            (r.clients.filter Peer.follows).map fun c => .restart c.id (r.vt.pushes, r.vt.takes)) :=
      ite_eq_right same
    have quiet :
      ((r.clients.filter Peer.follows).map fun c =>
              (Effect.restart c.id (r.vt.pushes, r.vt.takes) : Effect Plan)).filterMap
          Effect.ptySize =
        [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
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
    simp only [List.filterMap_cons, quiet, Effect.ptySize, uc, ur, Option.toList_some]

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

/-! ## The size and the records an event leaves -/

/-- Output keeps the size of a terminal a live session can hold. -/
theorem feed_dims {v : Vt.Vt} (live : Vt.LiveReachableVt v) (chunk : List UInt8) :
    ((v.feed chunk).colCount, (v.feed chunk).rowCount) = (v.colCount, v.rowCount) :=
  Vt.dims_feed chunk (Vt.good_of_liveReachable live)

/-- States with one terminal have one size. -/
theorem dims_eq {s t : State} (h : t.vt = s.vt) :
    (t.vt.colCount, t.vt.rowCount) = (s.vt.colCount, s.vt.rowCount) := by rw [h]

/-- A record the session holds, each identifier once, is the one its identifier finds. -/
theorem client?_of_mem {s : State} (nodup : (s.clients.map (·.id)).Nodup) {p : Peer}
    (mem : p ∈ s.clients) : s.client? p.id = some p := by
  cases hf : s.client? p.id with
  | none =>
    have held : s.clients.any (·.id == p.id) = true :=
      List.any_eq_true.mpr ⟨p, mem, beq_self_eq_true _⟩
    rw [← client?_isSome, hf] at held
    simp at held
  | some q => rw [eq_of_id_eq nodup (client?_mem hf) mem (client?_id hf)]

/-- A record keeps its own size and place. -/
theorem keeps_self (c : Peer) : Size.keeps c c = true := by simp [Size.keeps]

/-- A record the session holds keeps the size and place of the record its identifier finds. -/
theorem keeps_mem {s : State} (nodup : (s.clients.map (·.id)).Nodup) {q : Peer}
    (mem : q ∈ s.clients) {b : Peer} (hb : s.client? q.id = some b) : Size.keeps b q = true := by
  rw [client?_of_mem nodup mem, Option.some.injEq] at hb
  subst hb
  exact keeps_self _

/-- The records a map leaves of the session's, each with the identifier, size and place of its
source, keep the size and place of the record their identifier finds. -/
theorem map_keeps {s : State} (nodup : (s.clients.map (·.id)).Nodup) (g : Peer → Peer)
    (hg : ∀ c, (g c).id = c.id ∧ Size.keeps c (g c) = true) :
    ∀ p ∈ s.clients.map g, ∀ b, s.client? p.id = some b → Size.keeps b p = true := by
  intro p mem b hb
  obtain ⟨q, orig, rfl⟩ := List.mem_map.mp mem
  rw [(hg q).1, client?_of_mem nodup orig, Option.some.injEq] at hb
  subst hb
  exact (hg _).2

/-- Records that each keep the size and place of the record their identifier finds keep them all,
as the size rule reads them. -/
theorem all_keep {s : State} {after : List Peer}
    (h : ∀ p ∈ after, ∀ b, s.client? p.id = some b → Size.keeps b p = true) :
    (after.all fun c' => (s.client? c'.id).all fun c => Size.keeps c c') = true := by
  refine List.all_eq_true.mpr fun p mem => ?_
  cases hb : s.client? p.id with
  | none => rfl
  | some b => exact h p mem b hb

/-- A roster that marks at most whether each connection attached during a string keeps every
record's size and place. -/
theorem marks_keeps {s t : State} (nodup : (s.clients.map (·.id)).Nodup)
    (marks :
      ∃ f : Peer → Bool,
        t.clients = s.clients ∨ t.clients = s.clients.map fun c => { c with joined := f c }) :
    ∀ p ∈ t.clients, ∀ b, s.client? p.id = some b → Size.keeps b p = true := by
  obtain ⟨f, e | e⟩ := marks
  · intro p mem b hb
    rw [e] at mem
    exact keeps_mem nodup mem hb
  · rw [e]
    exact map_keeps nodup _ fun c => ⟨rfl, keeps_self c⟩

/-- A roster that marks at most whether each connection attached during a string keeps the
identifiers in their order. -/
theorem marks_ids {s t : State}
    (marks :
      ∃ f : Peer → Bool,
        t.clients = s.clients ∨ t.clients = s.clients.map fun c => { c with joined := f c }) :
    t.clients.map (·.id) = s.clients.map (·.id) := by
  obtain ⟨f, e | e⟩ := marks
  · rw [e]
  · rw [e]
    exact List.map_map.trans rfl

/-- Rewriting a record with the one the session holds of it leaves the records as they were. -/
theorem placed_self {s : State} (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) : Size.placed s.clients c = s.clients :=
  congrArg StateRec.clients (setClient_found nodup hc)

/-- The last size of an optional size, or `d`, is the size, or `d`. -/
theorem toList_getLast (o : Option (Nat × Nat)) (d : Nat × Nat) :
    o.toList.getLast?.getD d = o.getD d := by cases o <;> rfl

/-- The sizes the rule gives one message are the size it gives that message, if any. -/
theorem asks_one (modes : Vt.Modes) (roster : List Peer) (c : Peer) (fresh : Bool)
    (size : Nat × Nat) (m : Msg) :
    Size.asks modes roster c fresh size [m] =
      ((Size.ask modes roster c fresh size m).bind (·.1)).toList := by
  simp only [Size.asks]
  cases Size.ask modes roster c fresh size m with
  | none => rfl
  | some r =>
    obtain ⟨next, c', fresh'⟩ := r
    cases next <;> rfl

/-- Whether keys take the session's size is what the size rule reads of them (`Size.takes`). -/
theorem takesSize_eq (s : State) (c : Peer) (ks : List Wire.Key) :
    takesSize s c ks = Size.takes s.vt.getModes c (s.vt.colCount, s.vt.rowCount) ks := by
  unfold takesSize Size.takes Hears.writes
  rw [encAt_eq]
  rfl

/-- Rewriting a record keeps the identifiers in their order. -/
theorem setClient_ids (s : State) (c : Peer) :
    (s.setClient c).clients.map (·.id) = s.clients.map (·.id) := by
  simp only [State.setClient, List.map_map]
  apply List.map_congr_left
  intro c' _
  by_cases e : c'.id = c.id <;> simp [e]

/-- Counting what was dropped of a connection's input keeps the identifiers in their order. -/
theorem countDrop_ids (s : State) (id bytes : Nat) :
    (s.countDrop id bytes).clients.map (·.id) = s.clients.map (·.id) := by
  simp only [State.countDrop, List.map_map]
  apply List.map_congr_left
  intro c _
  by_cases e : c.id = id <;> simp [e]

/-- Detaching every connection keeps the identifiers in their order. -/
theorem detach_ids (s : State) : (detachEvery s).clients.map (·.id) = s.clients.map (·.id) :=
  List.map_map.trans rfl

/-- A message keeps the identifiers in their order. -/
theorem onMsg_ids (s : State) (c : Peer) (m : Msg) :
    (onMsg s c m).1.clients.map (·.id) = s.clients.map (·.id) := by
  unfold onMsg freshen controlResize resizeOwned resize
  dsimp only
  repeat' split
  all_goals
    first
    | rfl
    | exact setClient_ids s _
    | exact (setClient_ids _ _).trans (setClient_ids s _)
    | exact detach_ids s

/-- A tick keeps the records. -/
theorem step_tick_clients (s : State) (now : Nat) : (step s (.tick now)).1.clients = s.clients := by
  unfold step
  dsimp only
  split <;> rfl

/-- **Every event keeps the records in the order their connections connected**, a new
connection's last (`Event.joins`). -/
theorem step_ids (s : State) (ev : Event) :
    ((step s ev).1.clients.map (·.id)).isSublist (s.clients.map (·.id) ++ ev.joins) = true := by
  refine List.isSublist_iff_sublist.mpr ?_
  cases ev with
  | connected i =>
    by_cases hopen : (s.client? i).isSome = true
    · rw [step_connected_open s i hopen]
      exact List.sublist_append_left _ _
    · have fresh : s.client? i = none := by simpa using hopen
      by_cases cap : s.clients.length < maxClients
      · rw [step_connected_admitted s i fresh cap]
        simp only [Event.joins, List.map_append, List.map_cons, List.map_nil, List.Sublist.refl]
      · rw [step_connected_refused s i fresh (by omega)]
        exact List.sublist_append_left _ _
  | msg i m =>
    cases hc : s.client? i with
    | none =>
      have st : step s (.msg i m) = (s, []) := by simp [step, hc]
      rw [st]
      exact List.sublist_append_left _ _
    | some c =>
      rw [step_msg_some hc, onMsg_ids]
      exact List.sublist_append_left _ _
  | malformed i =>
    cases hc : s.client? i with
    | none =>
      rw [step_malformed_none s i hc]
      exact List.sublist_append_left _ _
    | some
      c =>
      have st : (step s (.malformed i)).1.clients = s.clients.filter (·.id != i) := by
        rw [step_malformed s i c hc]
        exact closeClient_clients s i
      rw [st]
      exact (List.filter_sublist.map _).trans (List.sublist_append_left _ _)
  | closed
    i =>
    have st : (step s (.closed i)).1.clients = s.clients.filter (·.id != i) :=
      closeClient_clients s i
    rw [st]
    exact (List.filter_sublist.map _).trans (List.sublist_append_left _ _)
  | ptyOut chunk =>
    rw [marks_ids (ptyOut_marks s chunk)]
    exact List.sublist_append_left _ _
  | childExited o =>
    rw [marks_ids ⟨fun _ => false, .inr (childExited_marks s o)⟩]
    exact List.sublist_append_left _ _
  | stopped o =>
    rw [marks_ids ⟨fun _ => false, .inr (stopped_marks s o)⟩]
    exact List.sublist_append_left _ _
  | signal n =>
    rw [marks_ids ⟨fun _ => false, .inr (signal_marks s n)⟩]
    exact List.sublist_append_left _ _
  | tick now =>
    rw [step_tick_clients]
    exact List.sublist_append_left _ _
  | dropped i
    n =>
    rw [show (step s (.dropped i n)).1.clients = (s.countDrop i n).clients from rfl, countDrop_ids]
    exact List.sublist_append_left _ _
  | _ => exact List.sublist_append_left _ _

/-- A connection's leaving, before its size's heir resizes the pty, leaves the terminal as it
was. -/
theorem dropConnection_vt (s : State) (id : Nat) : (dropConnection s id).1.vt = s.vt := by
  unfold dropConnection
  dsimp only
  split <;> rfl

/-- Once the session ended, a connection's leaving leaves the terminal as it was. -/
theorem closeClient_ended_vt (s : State) (id : Nat) (ended : s.ended.isSome = true) :
    (closeClient s id).1.vt = s.vt := by
  show (inherit s (dropConnection s id).1 id).1.vt = s.vt
  rw [inherit_none s _ id (.inr (.inl ended))]
  exact dropConnection_vt s id

/-- Before the session ended, a connection's close is its leaving. -/
theorem step_closed_unended (s : State) (id : Nat) (unended : s.ended = none) :
    step s (.closed id) = ((closeClient s id).1, (closeClient s id).2) := by
  simp only [step, unended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- Typing the program asks the pty no size. -/
theorem typed_quiet (id : Nat) (bytes : List UInt8) (cols rows : UInt32) :
    Effect.resizePty cols rows ∉
      (if bytes.isEmpty then [] else [Effect.typePty (Plan := Plan) id bytes]) := by
  split <;> simp

/-! ## The size rule, message by message -/

/-- What the size rule leaves of a message from the connection whose record is `c`, at the state
`s`, when the session answers it with `out`: the pty asked the size the rule gives (`Size.ask`),
the terminal at that size, and the records as the rule leaves them (`Size.records`). -/
structure Sized (s : State) (c : Peer) (m : Msg) (out : State × List (Effect Plan)) : Prop where
  /-- The pty is asked the size the rule gives, if any. -/
  sizes :
    out.2.filterMap Effect.ptySize =
      ((Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m).bind
          (·.1)).toList
  /-- The terminal has the size the rule gives, or keeps its own. -/
  dims :
    (out.1.vt.colCount, out.1.vt.rowCount) =
      ((Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m).bind (·.1)).getD
        (s.vt.colCount, s.vt.rowCount)
  /-- The records are as the rule leaves them. -/
  records :
    Size.records s.vt.getModes s.client? s.clients (s.vt.colCount, s.vt.rowCount) out.1.clients
        (.msg c.id m) =
      true

/-- The records after a message from the connection whose record is `c` are as the size rule leaves
them when the connection's record has the size of the record the rule gives it and the rank it
asks, and every other record keeps the size and place of the record its identifier finds. -/
theorem records_of {s : State} {c : Peer} (hc : s.client? c.id = some c) {m : Msg}
    {after : List Peer}
    (own :
      ∀ p ∈ after,
        p.id = c.id →
          ((Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m).elim c
                  (·.2.1)).cols =
              p.cols ∧
            ((Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m).elim c
                  (·.2.1)).rows =
              p.rows ∧
            (Size.freshens s.vt.getModes s.clients c (s.vt.colCount, s.vt.rowCount) m = true →
              ∀ b ∈ after, b.id ≠ c.id → b.seq < p.seq) ∧
            (Size.freshens s.vt.getModes s.clients c (s.vt.colCount, s.vt.rowCount) m = false →
              c.seq = p.seq))
    (others : ∀ p ∈ after, p.id ≠ c.id → ∀ b, s.client? p.id = some b → Size.keeps b p = true) :
    Size.records s.vt.getModes s.client? s.clients (s.vt.colCount, s.vt.rowCount) after
        (.msg c.id m) =
      true := by
  simp only [Size.records]
  refine List.all_eq_true.mpr fun p mem => ?_
  by_cases hid : p.id = c.id
  · obtain ⟨hcols, hrows, fresh, stale⟩ := own p mem hid
    simp only [beq_iff_eq.mpr hid, ↓reduceIte, hc, Option.all_some, hcols, hrows, beq_self_eq_true,
      Bool.true_and]
    cases hf : Size.freshens s.vt.getModes s.clients c (s.vt.colCount, s.vt.rowCount) m
    · simp only [Bool.false_eq_true, ↓reduceIte, stale hf, beq_self_eq_true]
    · simp only [↓reduceIte]
      refine List.all_eq_true.mpr fun b bmem => ?_
      by_cases hb : b.id = c.id
      · simp [hb]
      · simp [fresh hf b bmem hb]
  · simp only [beq_eq_false_iff_ne.mpr hid, Bool.false_eq_true, ↓reduceIte]
    cases hb : s.client? p.id with
    | none => rfl
    | some b => exact others p mem hid b hb

/-- The records after a message the size rule gives no size and no rank are as it leaves them when
every record keeps the size and place of the record its identifier finds. -/
theorem records_quiet {s : State} {c : Peer} (hc : s.client? c.id = some c) {m : Msg}
    {after : List Peer}
    (ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m =
          some (none, c, false) ∨
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m = none)
    (keep : ∀ p ∈ after, ∀ b, s.client? p.id = some b → Size.keeps b p = true) :
    Size.records s.vt.getModes s.client? s.clients (s.vt.colCount, s.vt.rowCount) after
        (.msg c.id m) =
      true := by
  refine records_of hc (fun p mem hid => ?_) fun p mem _ b hb => keep p mem b hb
  have keeps := keep p mem c (hid ▸ hc)
  simp only [Size.keeps, Bool.and_eq_true, beq_iff_eq] at keeps
  obtain ⟨⟨cols, rows⟩, seq⟩ := keeps
  rcases ask with ask | ask <;> rw [Size.freshens, ask] <;>
    exact ⟨cols.symm, rows.symm, nofun, fun _ => seq.symm⟩

/-- A message the size rule gives no size and no rank, that asks the pty no size, leaves the
terminal as it was and leaves every record with the size and place of the record its identifier
finds, leaves what the rule leaves. -/
theorem sized_unasked {s : State} {c : Peer} (hc : s.client? c.id = some c) {m : Msg}
    {out : State × List (Effect Plan)}
    (ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m =
          some (none, c, false) ∨
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m = none)
    (sizes : out.2.filterMap Effect.ptySize = []) (vt : out.1.vt = s.vt)
    (keep : ∀ p ∈ out.1.clients, ∀ b, s.client? p.id = some b → Size.keeps b p = true) :
    Sized s c m out := by
  refine ⟨?_, ?_, records_quiet hc ask keep⟩
  · rcases ask with ask | ask <;> rw [ask] <;> exact sizes
  · rcases ask with ask | ask <;> rw [ask] <;> exact dims_eq vt

/-- The records with one in place of the connection's, of its size and place, keep the size and
place of the record their identifier finds. -/
theorem placed_keeps {s : State} (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) {p : Peer} (hid : p.id = c.id) (keeps : Size.keeps c p = true) :
    ∀ q ∈ Size.placed s.clients p, ∀ b, s.client? q.id = some b → Size.keeps b q = true := by
  intro q mem b hb
  by_cases hq : q.id = c.id
  · obtain rfl := placed_mem_id mem (hq.trans hid.symm)
    rw [hid, hc, Option.some.injEq] at hb
    subst hb
    exact keeps
  · exact keeps_mem nodup (placed_mem_other mem fun e => hq (e.trans hid)) hb

/-- A message the size rule gives no size and no rank, that asks the pty no size, leaves the
terminal as it was and rewrites the connection's record with one of its size and place, leaves what
the rule leaves. -/
theorem sized_quiet {s : State} (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) {m : Msg} {out : State × List (Effect Plan)}
    (ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m =
          some (none, c, false) ∨
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m = none)
    (sizes : out.2.filterMap Effect.ptySize = []) (vt : out.1.vt = s.vt) {p : Peer}
    (clients : out.1.clients = Size.placed s.clients p) (hid : p.id = c.id)
    (keeps : Size.keeps c p = true) : Sized s c m out :=
  sized_unasked hc ask sizes vt fun q mem => placed_keeps nodup hc hid keeps q (clients ▸ mem)

/-- A message the size rule gives no size and no rank, that asks the pty no size and leaves the
terminal and the records as they were, leaves what the rule leaves. -/
theorem sized_same {s : State} (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) {m : Msg} {out : State × List (Effect Plan)}
    (ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m =
          some (none, c, false) ∨
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m = none)
    (sizes : out.2.filterMap Effect.ptySize = []) (vt : out.1.vt = s.vt)
    (clients : out.1.clients = s.clients) : Sized s c m out :=
  sized_unasked hc ask sizes vt fun _ mem _ hb => keeps_mem nodup (clients ▸ mem) hb

/-- A message that asks the pty the size the rule gives, leaves the terminal at it and rewrites the
connection's record with one of the size of the record the rule gives it and of the rank it asks,
leaves what the rule leaves. -/
theorem sized_placed {s : State} (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) {m : Msg} {out : State × List (Effect Plan)}
    {a : Option (Option (Nat × Nat) × Peer × Bool)}
    (ask : Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) m = a)
    (sizes : out.2.filterMap Effect.ptySize = (a.bind (·.1)).toList)
    (dims :
      (out.1.vt.colCount, out.1.vt.rowCount) = (a.bind (·.1)).getD (s.vt.colCount, s.vt.rowCount))
    {p : Peer} (clients : out.1.clients = Size.placed s.clients p) (hid : p.id = c.id)
    (cols : (a.elim c (·.2.1)).cols = p.cols) (rows : (a.elim c (·.2.1)).rows = p.rows)
    (fresh : a.any (·.2.2) = true → ∀ b ∈ s.clients, b.id ≠ c.id → b.seq < p.seq)
    (stale : a.any (·.2.2) = false → c.seq = p.seq) : Sized s c m out := by
  subst ask
  refine ⟨sizes, dims, ?_⟩
  rw [clients]
  refine
    records_of hc (fun q mem hq => ?_) fun q mem hq b hb =>
      keeps_mem nodup (placed_mem_other mem fun e => hq (e.trans hid)) hb
  obtain rfl := placed_mem_id mem (hq.trans hid.symm)
  exact
    ⟨cols, rows, fun f b bmem hb => fresh f b (placed_mem_other bmem fun e => hb (e.trans hid)) hb,
      stale⟩

/-- A record in place of its own, ranking above every attached record, owns the session's size
exactly when it sizes the session. -/
theorem owned_top {r : State} {roster : List Peer} {p : Peer}
    (clients : r.clients = Size.placed roster p) (held : ∃ b ∈ roster, b.id = p.id)
    (top : ∀ b ∈ roster, b.id ≠ p.id → b.attached = true → b.seq < p.seq) :
    (p.sizes && (sizeOwner r).any (·.id == p.id)) = Size.sizes p := by
  have hs : p.sizes = Size.sizes p := rfl
  rw [hs]
  cases sized : Size.sizes p
  · rfl
  · rw [sizeOwner_eq, clients, owner_placed_top held sized top]
    simp

/-- A resize on behalf of a record in place of its own, ranking above every attached record, gives
the size the rule gives when the record sizes the session, and leaves the records as they were. -/
theorem resizeOwned_top {r : State} {roster : List Peer} {p : Peer}
    (clients : r.clients = Size.placed roster p) (held : ∃ b ∈ roster, b.id = p.id)
    (top : ∀ b ∈ roster, b.id ≠ p.id → b.attached = true → b.seq < p.seq) :
    (resizeOwned r p).2.filterMap Effect.ptySize =
        (if Size.sizes p then Size.next (r.vt.colCount, r.vt.rowCount) p.cols p.rows
          else none).toList ∧
      ((resizeOwned r p).1.vt.colCount, (resizeOwned r p).1.vt.rowCount) =
        (if Size.sizes p then Size.next (r.vt.colCount, r.vt.rowCount) p.cols p.rows else none).getD
          (r.vt.colCount, r.vt.rowCount) ∧
      (resizeOwned r p).1.clients = r.clients := by
  obtain ⟨sz, dims, cl, -⟩ := resizeOwned_rule r p 0
  rw [owned_top clients held top] at sz dims
  exact ⟨sz, dims, cl⟩

/-- Making a connection the one active last gives the terminal and the pty the size the rule gives
when its record sizes the session. -/
theorem freshen_sized (s : State) (c : Peer) :
    (freshen s c).2.2.filterMap Effect.ptySize =
        (if Size.sizes c then Size.next (s.vt.colCount, s.vt.rowCount) c.cols c.rows
          else none).toList ∧
      ((freshen s c).1.vt.colCount, (freshen s c).1.vt.rowCount) =
        (if Size.sizes c then Size.next (s.vt.colCount, s.vt.rowCount) c.cols c.rows else none).getD
          (s.vt.colCount, s.vt.rowCount) := by
  have hs : Peer.sizes { c with seq := s.nextSeq } = Size.sizes c := rfl
  unfold freshen
  dsimp only
  rw [hs]
  cases Size.sizes c
  · exact ⟨rfl, rfl⟩
  · obtain ⟨p, d, -⟩ :=
      resize_rule { s.setClient { c with seq := s.nextSeq } with attachSeq := s.nextSeq + 1 } c.cols
        c.rows 0
    exact ⟨p, d⟩

/-- A message other than an attach, a resize, input and keys asks the pty no size. -/
theorem onMsg_unsized (s : State) (c : Peer) (m : Msg)
    (quiet :
      ∀ mode width height,
        m ≠ .attach mode width height ∧
          m ≠ .resize width height ∧ (∀ bytes, m ≠ .input bytes) ∧ ∀ keys, m ≠ .keys keys) :
    (onMsg s c m).2.filterMap Effect.ptySize = [] := by
  refine ptySizes_nil fun cols rows mem => ?_
  obtain ⟨mode, width, height, src, -⟩ := onMsg_resizePty_source s c m cols rows mem
  obtain ⟨na, nr, ni, nk⟩ := quiet mode width height
  rcases src with h | h | ⟨⟨bytes, h⟩ | ⟨keys, h⟩, -⟩
  · exact na h
  · exact nr h
  · exact ni bytes h
  · exact nk keys h

/-- An attach of a connection not yet attached, to a session that has not ended, is its record's
resize, as the size owner, and effects that resize nothing. -/
theorem onMsg_attach_fresh (s : State) (c : Peer) (mode : Mode) (cols rows : UInt32)
    (h : c.attached = false) (unended : s.ended = none) :
    (onMsg s c (.attach mode cols rows)).1 =
        (resizeOwned
            {
              s.setClient
                { c with
                  attached := true, mode, seq := s.nextSeq, cols, rows,
                  joined := Output.passes s.scan } with
              attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
              finished := none, unseenLines := false }
            { c with
              attached := true, mode, seq := s.nextSeq, cols, rows,
              joined := Output.passes s.scan }).1 ∧
      (onMsg s c (.attach mode cols rows)).2.filterMap Effect.ptySize =
        (resizeOwned
              {
                s.setClient
                  { c with
                    attached := true, mode, seq := s.nextSeq, cols, rows,
                    joined := Output.passes s.scan } with
                attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
                finished := none, unseenLines := false }
              { c with
                attached := true, mode, seq := s.nextSeq, cols, rows,
                joined := Output.passes s.scan }).2.filterMap
          Effect.ptySize := by
  unfold onMsg
  dsimp only
  simp only [h, Bool.false_eq_true, ↓reduceIte, setClient_ended, unended]
  refine ⟨trivial, ?_⟩
  rw [List.append_assoc]
  apply filterMap_append_quiet
  intro cols' rows' mem
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, reduceCtorEq, or_false] at mem
  unfold focusEffects at mem
  split at mem <;> simp at mem

/-- Input from a writer, before the session ended, leaves the state its activity leaves with the
record's held paste text gone, and asks the pty the sizes its activity asks. -/
theorem onMsg_input_writer (s : State) (c : Peer) (bytes : List UInt8) (hm : c.mode = .writable)
    (unended : s.ended = none) :
    (onMsg s c (.input bytes)).1 =
        (if c.attached then freshen s c else (s, c, [])).1.setClient
          { (if c.attached then freshen s c else (s, c, [])).2.1 with held := "" } ∧
      (onMsg s c (.input bytes)).2.filterMap Effect.ptySize =
        (if c.attached then freshen s c else (s, c, [])).2.2.filterMap Effect.ptySize := by
  have hm' : (c.mode == .readOnly) = false := by simp [hm]
  unfold onMsg
  dsimp only
  simp only [unended, hm', Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  exact filterMap_append_quiet (by simp)

/-- Keys from a writer, before the session ended, leave the state their activity leaves with the
record holding what the keys leave of a paste, and ask the pty the sizes their activity asks. -/
theorem onMsg_keys_writer (s : State) (c : Peer) (ks : List Wire.Key) (hm : c.mode = .writable)
    (unended : s.ended = none) :
    (onMsg s c (.keys ks)).1 =
        (if c.attached && takesSize s c ks then freshen s c else (s, c, [])).1.setClient
          { (if c.attached && takesSize s c ks then freshen s c else (s, c, [])).2.1 with
            held := Hears.kept c.held ks } ∧
      (onMsg s c (.keys ks)).2.filterMap Effect.ptySize =
        (if c.attached && takesSize s c ks then freshen s c else (s, c, [])).2.2.filterMap
          Effect.ptySize := by
  have hm' : (c.mode == .readOnly) = false := by simp [hm]
  unfold onMsg
  dsimp only
  simp only [unended, hm', Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  exact filterMap_append_quiet (typed_quiet _ _)

/-- An attach, before the session ended, leaves what the size rule leaves. -/
theorem onMsg_attach_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) (mode : Mode)
    (cols rows : UInt32) :
    Sized s c (.attach mode cols rows) (onMsg s c (.attach mode cols rows)) := by
  cases ha : c.attached
  · obtain ⟨st, sz⟩ := onMsg_attach_fresh s c mode cols rows ha unended
    obtain ⟨sz', dims, cl⟩ :=
      resizeOwned_top (r :=
        {
          s.setClient
            { c with
              attached := true, mode, seq := s.nextSeq, cols, rows,
              joined := Output.passes s.scan } with
          attachSeq := s.nextSeq + 1, lookSeq := s.outSeq, asking := false, notice := none,
          finished := none, unseenLines := false })
        (roster := s.clients) (p :=
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan })
        rfl ⟨c, client?_mem hc, rfl⟩ fun _ mem _ _ => seq_lt_nextSeq mem
    have ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount)
          (.attach mode cols rows) =
        some
          (if
                Size.sizes
                  { c with
                    attached := true, mode, cols, rows } then
              Size.next (s.vt.colCount, s.vt.rowCount) cols rows
            else none,
            { c with
              attached := true, mode, cols, rows },
            true) := by
      simp only [Size.ask, ha, Bool.false_eq_true, ↓reduceIte]
    exact
      sized_placed nodup hc ask (sz.trans sz')
        ((congrArg (fun t : State => (t.vt.colCount, t.vt.rowCount)) st).trans dims) (p :=
        { c with
          attached := true, mode, seq := s.nextSeq, cols, rows, joined := Output.passes s.scan })
        ((congrArg StateRec.clients st).trans cl) rfl rfl rfl (fun _ _ mem _ => seq_lt_nextSeq mem)
        nofun
  · rw [onMsg_attach_already s c mode cols rows ha]
    exact sized_same nodup hc (.inl (by simp only [Size.ask, ha, ↓reduceIte])) rfl rfl rfl

/-- Input, before the session ended, leaves what the size rule leaves. -/
theorem onMsg_input_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) (bytes : List UInt8) :
    Sized s c (.input bytes) (onMsg s c (.input bytes)) := by
  cases hm : c.mode with
  | readOnly =>
    rw [onMsg_input_readonly s c bytes hm unended]
    exact sized_same nodup hc (.inl (by simp [Size.ask, hm])) rfl rfl rfl
  | writable =>
    obtain ⟨st, sz⟩ := onMsg_input_writer s c bytes hm unended
    cases ha : c.attached
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil] at st sz
      have ask :
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) (.input bytes) =
          some (none, c, false) := by
        simp only [Size.ask, ha, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact
        sized_quiet nodup hc (.inl ask) sz ((congrArg StateRec.vt st).trans rfl) (p :=
          { c with
            attached := false, held := "" })
          (congrArg StateRec.clients st) rfl (keeps_self c)
    · simp only [ha, ↓reduceIte] at st sz
      have ask :
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) (.input bytes) =
          some
            (if Size.sizes c then Size.next (s.vt.colCount, s.vt.rowCount) c.cols c.rows else none,
              c, true) := by
        simp [Size.ask, ha, hm]
      exact
        sized_placed nodup hc ask (sz.trans (freshen_sized s c).1)
          ((congrArg (fun t : State => (t.vt.colCount, t.vt.rowCount)) st).trans
            (freshen_sized s c).2)
          (p :=
          { c with
            seq := s.nextSeq, held := "" })
          ((congrArg StateRec.clients st).trans
            (by
              show Size.placed (freshen s c).1.clients _ = _
              rw [freshen_clients]
              exact placed_placed (a := { c with seq := s.nextSeq }) s.clients rfl))
          rfl rfl rfl (fun _ _ mem _ => seq_lt_nextSeq mem) nofun

/-- Keys, before the session ended, leave what the size rule leaves. -/
theorem onMsg_keys_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) (ks : List Wire.Key) :
    Sized s c (.keys ks) (onMsg s c (.keys ks)) := by
  cases hm : c.mode with
  | readOnly =>
    have keep : onMsg s c (.keys ks) = (s, []) := by
      unfold onMsg
      simp [hm, unended]
    rw [keep]
    exact sized_same nodup hc (.inl (by simp [Size.ask, hm])) rfl rfl rfl
  | writable =>
    obtain ⟨st, sz⟩ := onMsg_keys_writer s c ks hm unended
    cases ht : (c.attached && takesSize s c ks)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil] at st sz
      have ask :
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) (.keys ks) =
          some (none, c, false) := by
        rw [takesSize_eq] at ht
        simpa [Size.ask, hm] using ht
      exact
        sized_quiet nodup hc (.inl ask) sz ((congrArg StateRec.vt st).trans rfl) (p :=
          { c with held := Hears.kept c.held ks }) (congrArg StateRec.clients st) rfl (keeps_self c)
    · simp only [ht, ↓reduceIte] at st sz
      have ask :
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) (.keys ks) =
          some
            (if Size.sizes c then Size.next (s.vt.colCount, s.vt.rowCount) c.cols c.rows else none,
              c, true) := by
        rw [takesSize_eq] at ht
        simpa [Size.ask, hm] using ht
      exact
        sized_placed nodup hc ask (sz.trans (freshen_sized s c).1)
          ((congrArg (fun t : State => (t.vt.colCount, t.vt.rowCount)) st).trans
            (freshen_sized s c).2)
          (p :=
          { c with
            seq := s.nextSeq, held := Hears.kept c.held ks })
          ((congrArg StateRec.clients st).trans
            (by
              show Size.placed (freshen s c).1.clients _ = _
              rw [freshen_clients]
              exact placed_placed (a := { c with seq := s.nextSeq }) s.clients rfl))
          rfl rfl rfl (fun _ _ mem _ => seq_lt_nextSeq mem) nofun

/-- A resize, before the session ended, leaves what the size rule leaves. -/
theorem onMsg_resize_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) (cols rows : UInt32) :
    Sized s c (.resize cols rows) (onMsg s c (.resize cols rows)) := by
  cases ha : c.attached
  · rw [onMsg_resize_control s c cols rows ha unended]
    obtain ⟨sz, dims, cl, -⟩ := controlResize_rule s c cols rows c.id
    rw [sizeOwner_eq] at sz dims
    have ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) (.resize cols rows) =
        some
          (if (Size.owner s.clients).isNone && cols != 0 && rows != 0 then
              Size.next (s.vt.colCount, s.vt.rowCount) cols rows
            else none,
            c, false) := by
      simp only [Size.ask, ha, Bool.false_eq_true, ↓reduceIte, placed_self nodup hc]
    exact
      sized_placed nodup hc ask sz dims (p := c) (cl.trans (placed_self nodup hc).symm) rfl rfl rfl
        nofun fun _ => rfl
  · have e :
      onMsg s c (.resize cols rows) =
        ((freshen s
              { c with
                cols, rows }).1,
          (freshen s
              { c with
                cols, rows }).2.2) := by
      unfold onMsg
      dsimp only
      simp only [unended, ha, ↓reduceIte]
    rw [e]
    have ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) (.resize cols rows) =
        some
          (if
                Size.sizes
                  { c with
                    cols, rows } then
              Size.next (s.vt.colCount, s.vt.rowCount) cols rows
            else none,
            { c with
              cols, rows },
            true) := by
      simp only [Size.ask, ha, ↓reduceIte]
    exact
      sized_placed nodup hc ask
        (freshen_sized s
            { c with
              cols, rows }).1
        (freshen_sized s
            { c with
              cols, rows }).2
        (p :=
        { c with
          cols, rows, seq := s.nextSeq })
        (freshen_clients s _) rfl rfl rfl (fun _ _ mem _ => seq_lt_nextSeq mem) nofun

/-- A kill, before the session ended, leaves what the size rule leaves. -/
theorem onMsg_kill_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) :
    Sized s c .kill (onMsg s c .kill) := by
  rw [onMsg_kill s c unended]
  cases hm : c.mode with
  | writable => exact sized_same nodup hc (.inr (by simp [Size.ask, hm])) rfl rfl rfl
  | readOnly => exact sized_same nodup hc (.inl (by simp [Size.ask, hm])) rfl rfl rfl

/-- A `detachAll` leaves what the size rule leaves: it detaches every record at once and asks the
pty no size. -/
theorem onMsg_detachAll_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) : Sized s c .detachAll (onMsg s c .detachAll) := by
  cases hm : c.mode with
  | writable =>
    have vt : (onMsg s c .detachAll).1.vt = s.vt :=
      (congrArg (fun r : State × List (Effect Plan) => r.1.vt) (onMsg_detachAll s c hm)).trans rfl
    have cl :
      (onMsg s c .detachAll).1.clients = s.clients.map fun c => { c with attached := false } :=
      (congrArg (fun r : State × List (Effect Plan) => r.1.clients) (onMsg_detachAll s c hm)).trans
        rfl
    have ask :
      Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) .detachAll =
          some (none, c, false) ∨
        Size.ask s.vt.getModes s.clients c false (s.vt.colCount, s.vt.rowCount) .detachAll =
          none := by
      cases ha : c.attached
      · exact .inl (by simp [Size.ask, hm, ha])
      · exact .inr (by simp [Size.ask, hm, ha])
    exact
      sized_unasked hc ask
        (onMsg_unsized s c .detachAll fun _ _ _ => ⟨nofun, nofun, fun _ => nofun, fun _ => nofun⟩)
        vt fun q mem =>
        map_keeps nodup (fun c => { c with attached := false }) (fun c => ⟨rfl, keeps_self c⟩) q
          (cl ▸ mem)
  | readOnly =>
    have keep : onMsg s c .detachAll = (s, [.send c.id (.err "read-only".toUTF8.toList)]) := by
      unfold onMsg
      simp [hm]
    rw [keep]
    exact sized_same nodup hc (.inl (by simp [Size.ask, hm])) rfl rfl rfl

/-- A `wait`, before the session ended, leaves what the size rule leaves. -/
theorem onMsg_wait_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup)
    (unended : s.ended = none) {c : Peer} (hc : s.client? c.id = some c) :
    Sized s c .wait (onMsg s c .wait) := by
  have e : onMsg s c .wait = (s.setClient { c with waiting := true }, []) := by
    unfold onMsg
    simp only [unended]
  rw [e]
  exact
    sized_quiet nodup hc (.inl rfl) rfl rfl (p := { c with waiting := true }) rfl rfl (keeps_self c)

/-- An `upgrade` leaves what the size rule leaves: it leaves the state as it was. -/
theorem onMsg_upgrade_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup) {c : Peer}
    (hc : s.client? c.id = some c) (exe : List UInt8) :
    Sized s c (.upgrade exe) (onMsg s c (.upgrade exe)) := by
  have st : (onMsg s c (.upgrade exe)).1 = s := by
    unfold onMsg
    dsimp only
    repeat' split
    all_goals rfl
  exact
    sized_same nodup hc (.inl rfl)
      (onMsg_unsized s c (.upgrade exe) fun _ _ _ => ⟨nofun, nofun, fun _ => nofun, fun _ => nofun⟩)
      (congrArg StateRec.vt st) (congrArg StateRec.clients st)

/-- **Every message, before the session ended, leaves what the size rule leaves** (`Sized`): the
pty asked the size the rule gives, the terminal at it, and the records as the rule leaves them. -/
theorem onMsg_sized (s : State) (nodup : (s.clients.map (·.id)).Nodup) (unended : s.ended = none)
    {c : Peer} (hc : s.client? c.id = some c) (m : Msg) : Sized s c m (onMsg s c m) := by
  cases m with
  | attach mode cols rows => exact onMsg_attach_sized s nodup unended hc mode cols rows
  | input bytes => exact onMsg_input_sized s nodup unended hc bytes
  | keys ks => exact onMsg_keys_sized s nodup unended hc ks
  | resize cols rows => exact onMsg_resize_sized s nodup unended hc cols rows
  | kill => exact onMsg_kill_sized s nodup unended hc
  | detachAll => exact onMsg_detachAll_sized s nodup hc
  | wait => exact onMsg_wait_sized s nodup unended hc
  | upgrade exe => exact onMsg_upgrade_sized s nodup hc exe
  | history
  | screen =>
    refine sized_same nodup hc (.inl rfl) (onMsg_unsized s c _ ?_) ?_ ?_
    · exact fun _ _ _ => ⟨nofun, nofun, fun _ => nofun, fun _ => nofun⟩
    all_goals (unfold onMsg; dsimp only; split <;> rfl)
  | _ =>
    refine sized_same nodup hc (.inl rfl) (onMsg_unsized s c _ ?_) rfl rfl
    exact fun _ _ _ => ⟨nofun, nofun, fun _ => nofun, fun _ => nofun⟩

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
  · by_cases detaches : m = .detachAll
    · subst detaches
      cases hm : c.mode with
      | readOnly =>
        have keep : onMsg s c .detachAll = (s, [.send c.id (.err "read-only".toUTF8.toList)]) := by
          unfold onMsg
          simp [hm]
        rw [keep]
        simp [hc, Rights.read, Rights.of, hm]
      | writable =>
        rw [onMsg_detachAll s c hm]
        show ((detachEvery s).client? c.id).map Rights.of = _
        rw [detachEvery_client?, hc]
        cases ha : c.attached <;> simp [Rights.read, Rights.of, hm, ha]
    · obtain ⟨c', found, attached, moded⟩ :=
        onMsg_rights s c m hc (fun mode cols rows h => asks ⟨mode, cols, rows, h⟩) detaches
      rw [found]
      cases m <;>
        first
        | exact (asks ⟨_, _, _, rfl⟩).elim
        | exact absurd rfl detaches
        | simp [Rights.read, Rights.of, attached, moded]

/-- Once the session ended, a message asks the pty no size. -/
theorem onMsg_ended_unsized (s : State) (c : Peer) (m : Msg) (ended : s.ended.isSome = true)
    (cols rows : UInt32) : Effect.resizePty cols rows ∉ (onMsg s c m).2 := by
  intro mem
  obtain ⟨_, _, _, which, -⟩ := onMsg_resizePty_source s c m cols rows mem
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ended
  rcases which with rfl | rfl | ⟨⟨_, rfl⟩ | ⟨_, rfl⟩, -⟩
  · unfold onMsg at mem
    dsimp only at mem
    split at mem
    · simp at mem
    · simp only [setClient_ended, he] at mem
      simp at mem
  · unfold onMsg at mem
    dsimp only at mem
    simp only [he] at mem
    (try split at mem) <;> simp at mem
  · unfold onMsg at mem
    dsimp only at mem
    simp only [he] at mem
    split at mem <;> simp at mem
  · unfold onMsg at mem
    dsimp only at mem
    simp only [he] at mem
    split at mem <;> simp at mem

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
  rcases step_resizePty_source s ev cols rows mem with ⟨_, c, hc, m, rfl, -⟩ | ⟨unended, -⟩
  · rw [step_msg_some hc] at mem
    exact onMsg_ended_unsized s c m ended cols rows mem
  · simp [unended] at ended

/-- **Once the session ended, a message leaves the terminal as it was.** -/
theorem step_msg_ended_vt (s : State) (ended : s.ended.isSome = true) (id : Nat) (m : Msg) :
    (step s (.msg id m)).1.vt = s.vt := by
  cases hc : s.client? id with
  | none => simp [step, hc]
  | some c =>
    rw [step_msg_some hc]
    exact onMsg_ended_vt s c m ended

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
      by_cases hm : m = .detachAll
      · subst hm
        cases hc : s.client? i with
        | none => simp [step, hc]
        | some c =>
          cases hmode : c.mode with
          | readOnly =>
            have keep :
              onMsg s c .detachAll = (s, [.send c.id (.err "read-only".toUTF8.toList)]) := by
              unfold onMsg
              simp [hmode]
            rw [step_msg_some hc, keep]
            simp [hmode]
          | writable =>
            rw [step_msg_some hc, onMsg_detachAll s c hmode]
            show ((detachEvery s).client? id).map Rights.of = _
            rw [detachEvery_client?]
            have writes : (c.mode == Mode.writable) = true := by simp [hmode]
            simp only [Option.any_some, writes, ↓reduceIte]
            cases s.client? id <;> rfl
      · have keep :
          ((step s (.msg i m)).1.client? id).map Rights.of = (s.client? id).map Rights.of := by
          rw [step_msg_isolates s i m (Ne.symm hi) hm]
        rw [keep]
        cases m <;>
          first
          | exact absurd rfl hm
          | rfl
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
  | checkpointSaved wallS => rfl
  | checkpointLate => rfl
  | dropped i
    n =>
    show ((s.countDrop i n).client? id).map Rights.of = (s.client? id).map Rights.of
    rw [client?_countDrop]
    cases s.client? id with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      split <;> rfl

/-! ## The size rule, event by event -/

/-- A connection the session holds no record of leaves no heir to the size. -/
theorem heir_none {s : State} {id : Nat} (hc : s.client? id = none) (size : Nat × Nat) :
    Size.heir s.clients id size = [] := by
  unfold Size.heir
  cases ho : Size.owner s.clients with
  | none => rfl
  | some
    o =>
    have ne : (o.id == id) = false :=
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp hc o (Size.owner_mem ho).1)
    simp only [Option.any_some, ne, Bool.false_eq_true, ↓reduceIte]

/-- Before the session ended, a connection's leaving asks the pty the size of its size's heir, if
any (`Size.heir`), and leaves the terminal at it. -/
theorem closeClient_heir (s : State) (id : Nat) (unended : s.ended = none) :
    (closeClient s id).2.filterMap Effect.ptySize =
        Size.heir s.clients id (s.vt.colCount, s.vt.rowCount) ∧
      ((closeClient s id).1.vt.colCount, (closeClient s id).1.vt.rowCount) =
        (Size.heir s.clients id (s.vt.colCount, s.vt.rowCount)).getLast?.getD
          (s.vt.colCount, s.vt.rowCount) := by
  have quiet : (dropConnection s id).2.filterMap Effect.ptySize = [] :=
    ptySizes_nil fun cols rows mem => by
      rcases dropConnection_effects s id _ mem with h | h <;> cases h
  have e1 : (closeClient s id).1 = (inherit s (dropConnection s id).1 id).1 := rfl
  have e2 :
    (closeClient s id).2 = (dropConnection s id).2 ++ (inherit s (dropConnection s id).1 id).2 :=
    rfl
  have vt := dropConnection_vt s id
  have left := sizeOwner_eq (dropConnection s id).1
  rw [dropConnection_clients] at left
  rw [e1, e2, List.filterMap_append, quiet, List.nil_append]
  unfold Size.heir
  cases owned : (Size.owner s.clients).any (·.id == id)
  · rw [inherit_none s _ id
        (.inl
          (by
            rw [sizeOwner_eq]; exact owned))]
    exact ⟨rfl, dims_eq vt⟩
  · simp only [↓reduceIte]
    cases heir : Size.owner (s.clients.filter (·.id != id)) with
    | none =>
      rw [inherit_none s _ id (.inr (.inr (left.trans heir)))]
      exact ⟨rfl, dims_eq vt⟩
    | some
      o =>
      have e :
        inherit s (dropConnection s id).1 id = resize (dropConnection s id).1 o.cols o.rows := by
        unfold inherit
        rw [unended, sizeOwner_eq s, owned, left, heir]
        rfl
      obtain ⟨sz, dims, -⟩ := resize_rule (dropConnection s id).1 o.cols o.rows 0
      rw [e]
      rw [vt] at sz dims
      exact ⟨sz, dims.trans (toList_getLast _ _).symm⟩

/-- **Every event asks the pty exactly the sizes the size rule owes it** (`Size.owed`), before the
session ended. -/
theorem step_owed (s : State) (nodup : (s.clients.map (·.id)).Nodup) (unended : s.ended = none)
    (ev : Event) :
    (step s ev).2.filterMap Effect.ptySize =
      Size.owed s.vt.getModes s.client? s.clients (s.vt.colCount, s.vt.rowCount) ev := by
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc, Size.owed]
    | some c =>
      have own := client?_id hc
      subst own
      simp only [Size.owed, hc]
      rw [step_msg_some hc, asks_one]
      exact (onMsg_sized s nodup unended hc m).sizes
  | malformed id =>
    cases hc : s.client? id with
    | none => simp only [Size.owed, step_malformed_none s id hc, heir_none hc, List.filterMap_nil]
    | some c =>
      rw [step_malformed_unended s id c hc unended]
      show (Effect.close id :: (closeClient s id).2).filterMap Effect.ptySize = _
      rw [List.filterMap_cons_none (f := Effect.ptySize) (a := (Effect.close id : Effect Plan)) rfl]
      exact (closeClient_heir s id unended).1
  | closed id =>
    rw [step_closed_unended s id unended]
    exact (closeClient_heir s id unended).1
  | _ =>
    simp only [Size.owed]
    refine ptySizes_nil fun cols rows mem => ?_
    rcases step_resizePty_source s _ cols rows mem with ⟨_, _, _, _, src, -⟩ |
        ⟨-, _, src | src, -⟩ <;>
      cases src

/-- **Every event, before the session ended, leaves the terminal the size the size rule gives
it** (`Size.after`), from a terminal a live session can hold. -/
theorem step_after (s : State) (nodup : (s.clients.map (·.id)).Nodup) (live : LiveVt s)
    (unended : s.ended = none) (ev : Event) :
    ((step s ev).1.vt.colCount, (step s ev).1.vt.rowCount) =
      Size.after s.vt.getModes s.client? s.clients (s.vt.colCount, s.vt.rowCount) ev := by
  unfold Size.after
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none => simp [step, hc, Size.owed]
    | some c =>
      have own := client?_id hc
      subst own
      simp only [Size.owed, hc]
      rw [step_msg_some hc, asks_one, toList_getLast]
      exact (onMsg_sized s nodup unended hc m).dims
  | malformed id =>
    cases hc : s.client? id with
    | none => simp [step_malformed_none s id hc, Size.owed, heir_none hc]
    | some c =>
      rw [step_malformed_unended s id c hc unended]
      exact (closeClient_heir s id unended).2
  | closed id =>
    rw [step_closed_unended s id unended]
    exact (closeClient_heir s id unended).2
  | ptyOut chunk =>
    rw [step_ptyOut_vt]
    exact feed_dims live chunk
  | connected i =>
    refine dims_eq (s := s) ?_
    unfold step
    dsimp only
    split
    · rfl
    · split <;> rfl
  | tick now =>
    refine dims_eq (s := s) ?_
    unfold step
    dsimp only
    split <;> rfl
  | _ => exact dims_eq (s := s) rfl

/-- Once the session ended, no event changes the terminal's size, from a terminal a live session
can hold. -/
theorem step_ended_dims (s : State) (live : LiveVt s) (ended : s.ended.isSome = true) (ev : Event) :
    ((step s ev).1.vt.colCount, (step s ev).1.vt.rowCount) = (s.vt.colCount, s.vt.rowCount) := by
  cases ev with
  | msg id m => exact dims_eq (step_msg_ended_vt s ended id m)
  | malformed id =>
    cases hc : s.client? id with
    | none => simp only [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      exact dims_eq (closeClient_ended_vt s id ended)
  | closed id => exact dims_eq (closeClient_ended_vt s id ended)
  | ptyOut chunk =>
    rw [step_ptyOut_vt]
    exact feed_dims live chunk
  | connected i =>
    refine dims_eq ?_
    unfold step
    dsimp only
    split
    · rfl
    · split <;> rfl
  | tick now =>
    refine dims_eq ?_
    unfold step
    dsimp only
    split <;> rfl
  | _ => exact dims_eq rfl

/-- **Every event, before the session ended, leaves the records as the size rule leaves them**
(`Size.records`), from a session that holds each connection once. -/
theorem step_records (s : State) (held : Held s) (unended : s.ended = none) (ev : Event) :
    Size.records s.vt.getModes s.client? s.clients (s.vt.colCount, s.vt.rowCount)
        (step s ev).1.clients ev =
      true := by
  have nodup := held.1
  cases ev with
  | msg id m =>
    cases hc : s.client? id with
    | none =>
      have st : step s (.msg id m) = (s, []) := by simp [step, hc]
      rw [st]
      simp only [Size.records, hc, Option.all_none]
      refine List.all_eq_true.mpr fun p mem => ?_
      split
      · rfl
      · rw [client?_of_mem nodup mem]
        exact keeps_self p
    | some c =>
      have own := client?_id hc
      subst own
      rw [step_msg_some hc]
      exact (onMsg_sized s nodup unended hc m).records
  | malformed id =>
    refine all_keep fun p mem b hb => ?_
    cases hc : s.client? id with
    | none =>
      rw [step_malformed_none s id hc] at mem
      exact keeps_mem nodup mem hb
    | some c =>
      simp only [step_malformed s id c hc, closeClient_clients, List.mem_filter] at mem
      exact keeps_mem nodup mem.1 hb
  | closed id =>
    refine all_keep fun p mem b hb => ?_
    have st : (step s (.closed id)).1.clients = s.clients.filter (·.id != id) :=
      closeClient_clients s id
    rw [st, List.mem_filter] at mem
    exact keeps_mem nodup mem.1 hb
  | connected i =>
    refine all_keep fun p mem b hb => ?_
    by_cases hopen : (s.client? i).isSome = true
    · rw [step_connected_open s i hopen] at mem
      exact keeps_mem nodup mem hb
    · have fresh : s.client? i = none := by simpa using hopen
      by_cases cap : s.clients.length < maxClients
      · rw [step_connected_admitted s i fresh cap] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact keeps_mem nodup mem hb
        · obtain rfl := List.mem_singleton.mp mem
          exact nomatch hb.symm.trans fresh
      · rw [step_connected_refused s i fresh (by omega)] at mem
        exact keeps_mem nodup mem hb
  | ptyOut chunk => exact all_keep (marks_keeps nodup (ptyOut_marks s chunk))
  | childExited o =>
    exact all_keep (marks_keeps nodup ⟨fun _ => false, .inr (childExited_marks s o)⟩)
  | stopped o => exact all_keep (marks_keeps nodup ⟨fun _ => false, .inr (stopped_marks s o)⟩)
  | signal n => exact all_keep (marks_keeps nodup ⟨fun _ => false, .inr (signal_marks s n)⟩)
  | tick now =>
    refine all_keep fun p mem b hb => ?_
    rw [step_tick_clients] at mem
    exact keeps_mem nodup mem hb
  | dropped i
    n =>
    have e :
      (step s (.dropped i n)).1.clients =
        s.clients.map fun c =>
          if c.id == i then { c with dropped := min (c.dropped + n) Peer.droppedCap } else c :=
      rfl
    refine all_keep fun p mem b hb => ?_
    rw [e] at mem
    refine map_keeps nodup _ (fun c => ?_) p mem b hb
    by_cases same : c.id = i <;> simp [same, Size.keeps]
  | _ => exact all_keep fun p mem b hb => keeps_mem nodup mem hb

/-- Every state a daemon reaches, from an origin whose terminal a live session can hold, by boots
and handoffs whose terminals a live session can hold, holds a terminal a live session can
hold. -/
theorem reach_live {W : Type} {load : List UInt8 → Option (State × W)}
    (live : ∀ l s w, load l = some (s, w) → Vt.LiveReachableVt s.vt) {o : Origin Vt.Vt}
    (holds : o.holds (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable))
    {pre : List Event} {s : State} (reached : reach State.boot load step o pre = some s) :
    LiveVt s := by
  unfold reach at reached
  obtain ⟨s0, started, rfl⟩ := Option.map_eq_some_iff.mp reached
  rw [trace_step]
  refine run_vt_live s0 pre ?_
  cases o with
  | boot vt fields metadata =>
    simp only [Origin.start, Option.some.injEq] at started
    subst started
    exact holds
  | handed bytes =>
    simp only [Origin.start, Option.map_eq_some_iff] at started
    obtain ⟨⟨s', w⟩, l, rfl⟩ := started
    exact live bytes s' w l

/-- A tick at the session's next wake asks a save exactly when the session holds a change no save
holds and has not ended. -/
theorem nextTick_saves (s : State) :
    (s.nextTick.any fun w => (step s (.tick w)).2.any Effect.saves) =
      (s.dirty && s.ended.isNone) := by
  cases hd : s.dirty
  · rw [(nextTick_eq_none s).mpr hd]
    rfl
  · rw [nextTick_save s hd]
    cases he : s.ended <;> simp [step, hd, he, Effect.saves]

/-- Effects that write nothing to the pty are what is left of them after the pty writes before
them. -/
theorem dropWhile_unwritten {l : List (Effect Plan)} (h : ∀ e ∈ l, e.pty? = none) :
    l.dropWhile (·.pty?.isSome) = l := by
  cases l with
  | nil => rfl
  | cons e rest =>
    simp only [List.dropWhile_cons, h e List.mem_cons_self, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]

/-- **A writer's `detachAll`, after its pty writes, asks the save a tick at the session's next wake
would ask, then tells every attached connection that it is detached, closes it, and answers
`done`** (`DetachAll.effects`). -/
theorem detachAll_effects (s : State) {c : Peer} (hc : s.client? c.id = some c)
    (writer : c.mode = .writable) :
    (step s (.msg c.id .detachAll)).2.dropWhile (·.pty?.isSome) =
      DetachAll.effects s.clients (s.nextTick.any fun w => (step s (.tick w)).2.any Effect.saves)
        c.id := by
  have front :
    ∀ e ∈ (if s.ended.isSome then [] else focusEffects true s.focused (detachEvery s)),
      e.pty?.isSome = true := by
    intro e mem
    split at mem
    · cases mem
    · unfold focusEffects at mem
      split at mem
      · rw [List.mem_singleton] at mem
        subst mem
        rfl
      · cases mem
  have unwritten :
    ∀
      e ∈
        (if s.detachSaves then [Effect.checkpoint] else []) ++
          ((s.clients.filter (·.attached)).flatMap
              (fun c' => [Effect.send (Plan := Plan) c'.id .detached, .close c'.id]) ++
            [.send c.id .done]),
      e.pty? = none := by
    intro e mem
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with mem | ⟨_, -, rfl | rfl⟩ | rfl
    · split at mem
      · rw [List.mem_singleton] at mem
        subst mem
        rfl
      · cases mem
    all_goals rfl
  rw [step_msg_some hc, onMsg_detachAll s c writer, nextTick_saves]
  simp only [List.append_assoc]
  rw [List.dropWhile_append_of_pos front, dropWhile_unwritten unwritten]
  unfold DetachAll.effects State.detachSaves
  rw [Bool.and_comm s.ended.isNone s.dirty, List.append_assoc]

/-- Bytes a connection's framer cannot read leave the terminal as it was unless they resize the
pty. -/
theorem step_malformed_terminal (s : State) (id : Nat)
    (still : (step s (.malformed id)).2.any (·.resizes) = false) :
    (step s (.malformed id)).1.terminal = s.terminal := by
  cases hc : s.client? id with
  | none => simp only [step_malformed_none s id hc]
  | some c =>
    rw [step_malformed s id c hc] at still ⊢
    rcases closeClient_vt s id with same | ⟨unended, _, _, _, _, resizes⟩
    · exact same
    · simp [unended, resizes] at still

/-! ## The derivations -/

/-- **The session keeps `writers_only`'s authority** (`WritersOnly`), booted or loaded from a
handoff that holds each connection once (`Held`), has not ended and holds a terminal a live session
can hold, as `Handoff.load` asks: at every state it reaches, a connection that cannot write asks
only effects addressed to it and leaves the screen as it was, a message this version does not know
asks exactly its refusal, every event leaves a connection the rights its messages give it and the
records in the order their connections connected, and, before the session ended, asks the pty
exactly the sizes the size rule owes it and leaves the records as the rule leaves them, and from an
origin whose terminal a live session can hold the terminal at the size the rule gives it; after,
no event asks a size or changes it; bytes a framer cannot read leave the screen as it was unless
they resize the pty; and a writer's `detachAll`, after its pty writes, asks the save its tick would
ask, closes every attached connection and answers `done`, and its `upgrade`, not attached, before
the session ended, asks that upgrade alone. -/
theorem writers_only_holds {W : Type} (load : List UInt8 → Option (State × W))
    (loaded : ∀ l s w, load l = some (s, w) → Held s)
    (unended : ∀ l s w, load l = some (s, w) → s.ended = none)
    (live : ∀ l s w, load l = some (s, w) → Vt.LiveReachableVt s.vt) :
    WritersOnly State.boot load step State.client? State.peers State.terminal
      (fun s => (s.terminal.colCount, s.terminal.rowCount)) (fun s => s.terminal.getModes)
      State.nextTick
      (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable) := by
  intro o pre ev id m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      have held := reach_held loaded reached
      simp only [Option.all_some, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases hi : Rights.inert (s.client? id)
        · rfl
        · obtain ⟨msg, -, malformed⟩ := step_inert s id m hi held.1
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
      · exact step_ids s ev
      · cases fresh : Trace.unended pre
        · simp only [Bool.cond_false]
          exact beq_iff_eq.mpr (step_ended_unsized s (reach_ended fresh reached) ev)
        · simp only [Bool.cond_true]
          exact beq_iff_eq.mpr (step_owed s held.1 (reach_unended unended fresh reached) ev)
      · cases fresh : Trace.unended pre
        · rfl
        · exact step_records s held (reach_unended unended fresh reached) ev
  · intro holds
    cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      have held := reach_held loaded reached
      have alive := reach_live live holds reached
      simp only [Option.all_some]
      cases fresh : Trace.unended pre
      · simp only [Bool.cond_false]
        exact beq_iff_eq.mpr (step_ended_dims s alive (reach_ended fresh reached) ev)
      · simp only [Bool.cond_true]
        exact beq_iff_eq.mpr (step_after s held.1 alive (reach_unended unended fresh reached) ev)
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
        · exact congrArg some (step_inert s id m inert (reach_held loaded reached).1).2.1
        · cases hc : s.client? id with
          | none => simp [step, hc]
          | some c => exact congrArg some (step_unknown s id hc known).2
  · rw [reach_snoc, Option.map_map]
    cases reached : reach State.boot load step o pre with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Function.comp_apply]
      cases hr : (step s (.malformed id)).2.any (·.resizes)
      · simp only [Bool.cond_false]
        exact congrArg some (step_malformed_terminal s id hr)
      · rfl
  · intro s reached c hc writer
    have own := client?_id hc
    subst own
    refine ⟨detachAll_effects s hc writer, fun unattached fresh exe => ?_⟩
    rw [step_msg_some hc (.upgrade exe)]
    simp [onMsg, writer, unattached, reach_unended unended fresh reached]

/-- The state with no text of a paste held has the state's terminal. -/
theorem State.terminal_unheld (s : State) : (State.unheld s).terminal = s.terminal := rfl

/-- A state whose records hold no text of a paste is the state with none held. -/
theorem State.unheld_of_none (s : State) (held : (State.peers s).all (·.held.isEmpty) = true) :
    State.unheld s = s := by
  have keep : ∀ c ∈ s.clients, Peer.unheld c = id c := fun c mem => by
    have blank : c.held = "" := String.isEmpty_iff.mp (List.all_eq_true.mp held c mem)
    show { c with held := "" } = c
    rw [← blank]
  unfold State.unheld
  rw [List.map_congr_left keep, List.map_id]

/-- **The session never records typed input** (`InputUnrecorded`), booted or loaded from a
handoff: from every origin, two traces that differ only in the input their messages carry reach
the same state but for the text of a paste's pieces its records hold, and ask the same effects but
for what they write the program; a state is the one its records' texts and the rest of it give. -/
theorem input_unrecorded_holds {W : Type} (load : List UInt8 → Option (State × W)) :
    InputUnrecorded State.boot load step State.peers State.unheld := by
  refine
    ⟨fun s => ⟨rfl, State.unheld_of_none s⟩, fun _ _ h held => State.eq_of_unheld h held,
      fun o evs evs' typed => ?_⟩
  unfold reach
  cases o.start State.boot load with
  | none => exact ⟨rfl, rfl⟩
  | some s =>
    obtain ⟨st, eff⟩ := trace_typed_unheld s evs evs' typed
    refine ⟨?_, ?_⟩ <;> simp only [Option.map_some, st, eff]

end Linger.Session
