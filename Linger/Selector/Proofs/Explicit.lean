module

public import Linger.Selector.CoreSpec
public import Linger.Selector.CoreSpec.Wrong
import all Linger.Selector.CoreCode.Picker
import Linger.Display.CoreCode.View
import all Linger.Selector.Proofs.Picker
import Linger.Selector.Proofs.Frame
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.View
import Input.Proofs

public section

namespace Linger.Selector.Picker

variable {Sel : Linger.Selector.Machine} {L : Linger.Display.Listings} {allowCreate : Bool}
  {ops : List Op} {s : State}

theorem Explicit.picker_attach_listed (h : Explicit Sel L)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) (key : Key)
    (target : String) (attached : Sel.step s key = .attach target) : target ∈ s.candidates :=
  (h.1 allowCreate ops s reached).1 key target attached

theorem Explicit.picker_create_new (h : Explicit Sel L)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) (key : Key)
    (target : String) (created : Sel.step s key = .create target) :
    target ∉ s.candidates ∧
      target ≠ "" ∧ Linger.Target.Name.Accepted ((target.splitOn "@").headD "") :=
  ((h.1 allowCreate ops s reached).2.1 key target created).2.2

theorem Explicit.picker_eof_empty (h : Explicit Sel L)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) :
    Sel.step s .deleteCharEof = if s.query = "" then .cancel else .stay s :=
  (h.1 allowCreate ops s reached).2.2.1

theorem Explicit.picker_moves_cycle (h : Explicit Sel L)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) (n k : Nat)
    (rows : ∀ i, (∃ next, Sel.step { s with cursor := i } .accept = .stay next) ↔ n ≤ i)
    (row : s.cursor < n ∨ n = 0) :
    press Sel.step s (List.replicate k .down) =
        .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
      press Sel.step s (List.replicate k .up) =
        .stay (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat }) :=
  (h.1 allowCreate ops s reached).2.2.2.2.1 n k rows row

theorem Explicit.matchCount_push (h : Explicit Sel L)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s)
    (typed : State) (c : Char) (push : typed = { s with query := s.query.push c }) :
    Sel.matchCount typed ≤ Sel.matchCount s :=
  push ▸ (h.1 allowCreate ops s reached).2.2.2.2.2.1.2 c

theorem Explicit.step_onKey (h : Explicit Sel L)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s)
    (key : Key) : Sel.step s key = onKey s key := (h.1 allowCreate ops s reached).2.2.2.2.2.2 key

theorem Explicit.hidden_adds_up (h : Explicit Sel L) (targets : List String) :
    (L.hidden targets).2 = [] ∨ ((L.hidden targets).2.map (·.2)).sum = (L.hidden targets).1 :=
  h.2.1 targets

theorem Explicit.enterAnsi_takeover (h : Explicit Sel L) :
    Sel.enterAnsi = takeover.flatMap Terminal.Render.Write.bytes := h.2.2.1

theorem Explicit.exitAnsi_handback (h : Explicit Sel L) :
    Sel.exitAnsi = handback.flatMap Terminal.Render.Write.bytes := h.2.2.2.1

theorem Explicit.keyOf_ofInput (h : Explicit Sel L) : Sel.keyOf = Key.ofInput := h.2.2.2.2.1

end Linger.Selector.Picker

end

namespace Linger.Selector.Picker

theorem index_of_single {c : Prop} [Decidable c] {x y : Item} {k : Nat}
    (h : (if c then [x] else [])[k]? = some y) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => split at h <;> simp at h

theorem step_create_row (s : State) (key : Key) (target : String)
    (created : step s key = .create target) : key = .accept ∧ s.cursor = matchCount s := by
  obtain ⟨accept, chosen⟩ := (step_create_iff s key target).mp created
  refine ⟨accept, ?_⟩
  unfold selected items at chosen
  unfold matchCount
  by_cases before : s.cursor < (visible s.candidates s.query s.descriptions).length
  · rw [List.getElem?_append_left (by simpa using before)] at chosen
    simp at chosen
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt before)] at chosen
    have zero := index_of_single chosen
    simp only [List.length_map] at zero
    omega

theorem step_keeps_visit (s : State) (key : Key) :
    (∃ next, step s key = .stay next) ∨ key = .accept ∨ key = .cancel ∨ key = .deleteCharEof := by
  cases key with
  | text char =>
    left
    simp only [step]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | accept => exact .inr (.inl rfl)
  | cancel => exact .inr (.inr (.inl rfl))
  | deleteCharEof => exact .inr (.inr (.inr rfl))
  | _ => exact .inl ⟨_, rfl⟩

theorem explicit_holds : Explicit Linger.Selector.impl Linger.Display.listing :=
  ⟨fun _ _ s _ =>
    ⟨fun key target attached => (step_attach_mem s key target attached).1, fun key target created =>
      by
      obtain ⟨-, absent, nonempty, valid, -⟩ := step_create_valid s key target created
      obtain ⟨accept, row⟩ := step_create_row s key target created
      exact ⟨accept, row, absent, nonempty, valid⟩, step_deleteCharEof s, step_keeps_visit s,
      fun n k rows row => moves_cycle s n k rows row, ⟨rfl, matchCount_push s⟩, step_onKey s⟩,
    Linger.Display.View.hidden_adds_up, enterAnsi_takeover, exitAnsi_handback, rfl, fun _ _ => rfl⟩

theorem clamped_not_cycle_at :
    ¬∀ n k,
        (∀ i,
            (∃ next,
                clamped step
                    { ({ candidates := ["a", "b"], cursor := 1, allowCreate := false } : State) with
                      cursor := i }
                    .accept =
                  .stay next) ↔
              n ≤ i) →
          1 < n ∨ n = 0 →
          press (clamped step) { candidates := ["a", "b"], cursor := 1, allowCreate := false }
                (List.replicate k .down) =
              .stay
                (if n = 0 then { candidates := ["a", "b"], cursor := 1, allowCreate := false }
                else { candidates := ["a", "b"], cursor := (1 + k) % n, allowCreate := false }) ∧
            press (clamped step) { candidates := ["a", "b"], cursor := 1, allowCreate := false }
                (List.replicate k .up) =
              .stay
                (if n = 0 then { candidates := ["a", "b"], cursor := 1, allowCreate := false }
                else
                  { candidates := ["a", "b"], cursor := ((1 - k : Int) % n).toNat,
                    allowCreate := false }) := by
  intro h
  have two : (items ["a", "b"] "" false []).length = 2 := by
    simp [items_disabled, visible_empty_query]
  have rows (i : Nat) :
    (∃ next,
        clamped step
            { ({ candidates := ["a", "b"], cursor := 1, allowCreate := false } : State) with
              cursor := i }
            .accept =
          .stay next) ↔
      2 ≤ i := by
    rw [← two]
    exact accept_stays_iff { candidates := ["a", "b"], cursor := 1, allowCreate := false } i
  have down := (h 2 1 rows (Or.inl (by decide))).1
  obtain ⟨next, past⟩ :=
    (accept_stays_iff { candidates := ["a", "b"], cursor := 1, allowCreate := false } 2).mpr
      (Nat.le_of_eq two)
  simp only [List.replicate, press, clamped] at down
  rw [past] at down
  simp at down

theorem clamped_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.clamped Linger.Selector.impl) L := fun h =>
  clamped_not_cycle_at
    (h.1 false [.enter [] (some "b") ["a", "b"] []]
        { candidates := ["a", "b"], cursor := 1, allowCreate := false } rfl).2.2.2.2.1

theorem eofCancels_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.eofCancels Linger.Selector.impl) L := by
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have stepped :
    visit (eofCancels step) enter relist (opening true) [.key (.text 'a')] =
      .stay
        { opening true with
          query := "".push 'a', cursor := 0 } := by
    simp [visit, eofCancels, step, printable, opening, maxQueryLength]
  have typed := (h.1 true [.key (.text 'a')] _ stepped).2.2.1
  simp [Linger.Selector.Machine.eofCancels, Linger.Selector.impl, eofCancels] at typed

theorem createsAny_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.createsAny Linger.Selector.impl) L := by
  intro h
  have entered :
    visit (createsAny step matchCount) enter relist (opening true) [.enter [] none ["a"] []] =
      .stay { candidates := ["a"], allowCreate := true } :=
    rfl
  have created :
    createsAny step matchCount { candidates := ["a"], allowCreate := true } .accept =
      .create "main" := by
    cbv
  have one : matchCount { candidates := ["a"], allowCreate := true } = 1 := by cbv
  have row := ((h.1 true _ _ entered).2.1 .accept "main" created).2.1
  exact absurd (row.trans one) (by decide)

theorem cursorCount_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.cursorCount Linger.Selector.impl) L := by
  intro h
  have entered :
    visit step enter relist (opening true) [.enter [] none ["a"] []] =
      .stay { candidates := ["a"], allowCreate := true } :=
    rfl
  have counted := (h.1 true _ _ entered).2.2.2.2.2.1.1
  revert counted
  decide

end Linger.Selector.Picker
