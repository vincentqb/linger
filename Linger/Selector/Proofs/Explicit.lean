module

public import Linger.Selector.CoreSpec
public import Linger.Selector.CoreSpec.Wrong
public import Linger.Selector.Proofs.Search
import all Linger.Selector.CoreSpec
import all Linger.Selector.CoreCode.Picker
import Linger.Display.CoreCode.View
import all Linger.Selector.Proofs.Picker
import Linger.Selector.Proofs.Frame
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.View
import Input.Proofs

public section

namespace Linger.Selector.Picker

variable {Sel : Linger.Selector.Machine} {L : Linger.Display.Listings} {search : Search}
  {allowCreate : Bool} {ops : List Op} {s : State}

theorem Explicit.picker_attach_listed (h : Explicit Sel L search)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) (key : Key)
    (target : String) (attached : Sel.step s key = .attach target) : target ∈ s.candidates :=
  (h.1 allowCreate ops s reached).1 key target attached

theorem Explicit.picker_create_new (h : Explicit Sel L search)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) (key : Key)
    (target : String) (created : Sel.step s key = .create target) :
    target ∉ s.candidates ∧
      target ≠ "" ∧ Linger.Target.Name.Accepted ((target.splitOn "@").headD "") :=
  ((h.1 allowCreate ops s reached).2.1 key target created).2.2

theorem Explicit.picker_eof_empty (h : Explicit Sel L search)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) :
    Sel.step s .deleteCharEof = if s.query = "" then .cancel else .stay s :=
  (h.1 allowCreate ops s reached).2.2.1

theorem Explicit.picker_moves_cycle (h : Explicit Sel L search)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s) (n k : Nat)
    (rows : ∀ i, (∃ next, Sel.step { s with cursor := i } .accept = .stay next) ↔ n ≤ i)
    (row : s.cursor < n ∨ n = 0) :
    press Sel.step s (List.replicate k .down) =
        .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
      press Sel.step s (List.replicate k .up) =
        .stay (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat }) :=
  (h.1 allowCreate ops s reached).2.2.2.2.1 n k rows row

theorem Explicit.matchCount_push (h : Explicit Sel L search)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s)
    (typed : State) (c : Char) (push : typed = { s with query := s.query.push c }) :
    Sel.matchCount typed ≤ Sel.matchCount s :=
  push ▸ (h.1 allowCreate ops s reached).2.2.2.2.2.1.2 c

theorem Explicit.step_onKey (h : Explicit Sel L search)
    (reached : visit Sel.step Sel.enter Sel.relist (opening allowCreate) ops = .stay s)
    (key : Key) : Sel.step s key = onKey Sel.rows s key :=
  (h.1 allowCreate ops s reached).2.2.2.2.2.2 key

theorem Explicit.hidden_adds_up (h : Explicit Sel L search) (targets : List String) :
    (L.hidden targets).2 = [] ∨ ((L.hidden targets).2.map (·.2)).sum = (L.hidden targets).1 :=
  h.2.1 targets

theorem Explicit.enterAnsi_takeover (h : Explicit Sel L search) :
    Sel.enterAnsi = takeover.flatMap Terminal.Render.Write.bytes := h.2.2.1

theorem Explicit.exitAnsi_handback (h : Explicit Sel L search) :
    Sel.exitAnsi = handback.flatMap Terminal.Render.Write.bytes := h.2.2.2.1

theorem Explicit.keyOf_ofInput (h : Explicit Sel L search) : Sel.keyOf = Key.ofInput := h.2.2.2.2.1

theorem Explicit.rows_eq (h : Explicit Sel L search) (s : State) : Sel.rows s = rows search s :=
  h.2.2.2.2.2.2.1 s

theorem Explicit.descriptions_eq (h : Explicit Sel L search) (snapshot : Snapshot) :
    Sel.descriptions snapshot = descriptions L.cells snapshot := h.2.2.2.2.2.2.2 snapshot

end Linger.Selector.Picker

end

namespace Linger.Selector.Picker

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

theorem explicit_holds : Explicit Linger.Selector.impl Linger.Display.listing (Leeway.search · ·) :=
  ⟨fun _ _ s _ =>
    ⟨step_attach_mem s, fun key target created => by
      obtain ⟨last, -, absent, nonempty, valid, -⟩ := step_create_valid s key target created
      exact ⟨((step_create_iff s key target).mp created).1, last, absent, nonempty, valid⟩,
      step_deleteCharEof s, step_keeps_visit s, fun n k rows row => moves_cycle s n k rows row,
      ⟨matchCount_rows s, matchCount_push s⟩, step_onKey s⟩,
    Linger.Display.View.hidden_adds_up, enterAnsi_takeover, exitAnsi_handback, rfl, fun _ _ => rfl,
    items_rows, fun _ => rfl⟩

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
  have two :
    (items { candidates := ["a", "b"], cursor := 1, allowCreate := false }).length = 2 := by cbv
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

theorem clamped_not_explicit (L : Linger.Display.Listings) (search : Search) :
    ¬Explicit (Linger.Selector.Machine.clamped Linger.Selector.impl) L search := fun h =>
  clamped_not_cycle_at
    (h.1 false [.enter [] (some "b") ["a", "b"] []]
        { candidates := ["a", "b"], cursor := 1, allowCreate := false } rfl).2.2.2.2.1

theorem eofCancels_not_explicit (L : Linger.Display.Listings) (search : Search) :
    ¬Explicit (Linger.Selector.Machine.eofCancels Linger.Selector.impl) L search := by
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

theorem createsAny_not_explicit (L : Linger.Display.Listings) (search : Search) :
    ¬Explicit (Linger.Selector.Machine.createsAny Linger.Selector.impl) L search := by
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
    ¬Explicit (Linger.Selector.Machine.cursorCount Linger.Selector.impl) L (Leeway.search · ·) := by
  intro h
  have entered :
    visit step enter relist (opening true) [.enter [] none ["a"] []] =
      .stay { candidates := ["a"], allowCreate := true } :=
    rfl
  have one : matchCount { candidates := ["a"], allowCreate := true } = 1 := by cbv
  have counted := (h.1 true _ _ entered).2.2.2.2.2.1.1
  rw [← matchCount_rows, one] at counted
  exact absurd counted (by decide)

theorem createsFolded_not_explicit (L : Linger.Display.Listings) (search : Search) :
    ¬Explicit (Linger.Selector.Machine.createsFolded Linger.Selector.impl) L search := by
  intro h
  have listed (cursor : Nat) :
    items { candidates := ["a"], query := "A", cursor } = [.existing "a", .create "A"] := by
    rw [items_cursor { candidates := ["a"], query := "A" }, items_rows, rows_seen]
    cbv
  have printable : Input.printable 'A' = true := (Input.printable_iff 'A').mpr (by decide)
  have typed :
    step { candidates := ["a"] } (.text 'A') = .stay { candidates := ["a"], query := "A" } := by
    simp [step, printable, maxQueryLength]
  have moved :
    step { candidates := ["a"], query := "A" } .down =
      .stay { candidates := ["a"], query := "A", cursor := 1 } := by
    simp [step, listed]
  have chosen : step { candidates := ["a"], query := "A", cursor := 1 } .accept = .create "A" := by
    simp [step, selected, listed]
  have reached :
    visit (Linger.Selector.Machine.createsFolded Linger.Selector.impl).step enter relist
        (opening true) [.enter [] none ["a"] [], .key (.text 'A'), .key .down] =
      .stay { candidates := ["a"], query := "A", cursor := 1 } := by
    show
      visit (Linger.Selector.Machine.createsFolded Linger.Selector.impl).step enter relist
          { candidates := ["a"] } [.key (.text 'A'), .key .down] =
        _
    simp only [visit, Linger.Selector.Machine.createsFolded, Linger.Selector.impl, typed, moved]
  have created :
    (Linger.Selector.Machine.createsFolded Linger.Selector.impl).step
        { candidates := ["a"], query := "A", cursor := 1 } .accept =
      .create "a" := by
    simp only [Linger.Selector.Machine.createsFolded, Linger.Selector.impl, chosen]
    exact congrArg Outcome.create (by cbv)
  exact ((h.1 true _ _ reached).2.1 .accept "a" created).2.2.1 (by simp)

theorem near_rows :
    matching (Leeway.search · ·) { candidates := ["abc"], query := "abcd" } = [] ∧
      rows (Leeway.search · ·) { candidates := ["abc"], query := "abcd" } =
        [.create "abcd", .existing "abc"] := by
  have lost (text : String) (without : [100] ∉ Leeway.letters text.toUTF8) :
    holds (Leeway.search · ·) "abcd" text = false :=
    Bool.eq_false_iff.mpr fun held =>
      without (holds_letters (by decide +kernel) held [100] (by decide +kernel))
  have near : Leeway.Near "abcd".toUTF8 "abc  ".toUTF8 ⟨0, 0, 3, 1⟩ :=
    ⟨[], [[97], [98], [99]], [[32], [32]], by decide +kernel, by decide +kernel, rfl, rfl, rfl, by
      rw [show Leeway.letters "abcd".toUTF8 = [[97], [98], [99], [100]] by decide +kernel]
      exact .same _ (.same _ (.same _ (.missing _ .none)))⟩
  obtain ⟨hit, first, -⟩ := found_of_near near (by decide +kernel)
  have some' : hit.typos ≠ 0 := by
    intro zero
    have := lost "abc  " (by decide +kernel)
    simp [holds, first, zero] at this
  have ranked' :
    rank (Leeway.search · ·) { candidates := ["abc"], query := "abcd" } "abc" =
      some (hit.typos + 3) := by
    unfold rank
    rw [lost "abc" (by decide +kernel)]
    show (found (Leeway.search · ·) "abcd" "abc  ").map _ = _
    rw [first]
    rfl
  have none' : matching (Leeway.search · ·) { candidates := ["abc"], query := "abcd" } = [] := by
    simp [matching, ranked, ranked', List.range, List.range.loop]
    omega
  have last :
    ranked (Leeway.search · ·) { candidates := ["abc"], query := "abcd" } (hit.typos + 3) =
      ["abc"] := by
    simp [ranked, ranked']
  have valid : Linger.Target.Remote.validOf Linger.Target.Name.accepting "abcd" = true := by cbv
  refine ⟨none', ?_⟩
  unfold rows nearest
  simp [none', ranked', last, valid, created, List.min?]

theorem createsLast_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.createsLast Linger.Selector.impl) L (Leeway.search · ·) := by
  intro h
  have rows := h.rows_eq { candidates := ["abc"], query := "abcd" }
  simp only [Linger.Selector.Machine.createsLast, Linger.Selector.impl, items_rows,
    near_rows.2] at rows
  revert rows
  simp [List.partition, List.partition.loop, Item.listed]

theorem exactOnly_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.exactOnly Linger.Selector.impl) L (Leeway.search · ·) := by
  intro h
  have rows := h.rows_eq { candidates := ["abc"], query := "abcd" }
  simp only [Linger.Selector.Machine.exactOnly, Linger.Selector.impl, items_rows, matchCount_rows,
    near_rows.1, near_rows.2] at rows
  revert rows
  simp [List.splitAt, List.splitAt.go, Item.listed]

theorem listsUnranked_not_explicit (L : Linger.Display.Listings) :
    ¬Explicit (Linger.Selector.Machine.listsUnranked Linger.Selector.impl) L
        (Leeway.search · ·) := by
  intro h
  have listed :
    rows (Leeway.search · ·) { candidates := ["ab", "b"], query := "b" } =
      [.existing "b", .existing "ab"] := by
    rw [rows_seen]
    cbv
  have rows := h.rows_eq { candidates := ["ab", "b"], query := "b" }
  simp only [Linger.Selector.Machine.listsUnranked, Linger.Selector.impl, items_rows,
    listed] at rows
  have first := congrArg List.head? rows
  revert first
  simp [Item.listed,
    show ∀ target other : String, (Item.existing target == Item.existing other) = (target == other)
        from fun _ _ => rfl]

theorem describesNone_not_explicit (L : Linger.Display.Listings) (search : Search) :
    ¬Explicit (Linger.Selector.Machine.describesNone Linger.Selector.impl) L search := by
  intro h
  have described := h.descriptions_eq { candidates := ["a"] }
  simp [Linger.Selector.Machine.describesNone, descriptions] at described

end Linger.Selector.Picker
