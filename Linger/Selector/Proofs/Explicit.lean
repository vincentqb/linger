module

public import Linger.Selector.CoreSpec
import all Linger.Selector.CoreCode.Picker
import Linger.Display.CoreCode.View
import all Linger.Selector.Proofs.Picker
import all Linger.Display.Proofs.View
import Input.Proofs

/-! # The chooser does only what one asks of it

`chooser_explicit` states once, as `Linger.Selector.Picker.Explicit`, what the chooser does at
every state a visit reaches. The headlines it took the place of are derived here of any chooser
that meets it, and it is proved of linger's own. -/

public section

namespace Linger.Selector.Picker

variable {step : State → Key → Outcome}
  {enter : State → List String → Option String → List String → List (String × String) → State}
  {relist : State → Bool → List String → List (String × String) → State} {matchCount : State → Nat}
  {hidden : List String → Nat × List (String × Nat)} {allowCreate : Bool} {ops : List Op}
  {s : State}

/-- **`picker_attach_listed`, which `chooser_explicit` replaced**: of any chooser that does only
what one asks of it, at every state a visit reaches, it attaches only to a listed target. -/
theorem Explicit.picker_attach_listed (h : Explicit step enter relist matchCount hidden)
    (reached : visit step enter relist (opening allowCreate) ops = .stay s) (key : Key)
    (target : String) (attached : step s key = .attach target) : target ∈ s.candidates :=
  (h.1 allowCreate ops s reached).1 key target attached

/-- **`picker_create_new`, which `chooser_explicit` replaced**: of any chooser that does only what
one asks of it, at every state a visit reaches, it creates only a target that is not listed, not
empty, and a name a command takes before any `@`. -/
theorem Explicit.picker_create_new (h : Explicit step enter relist matchCount hidden)
    (reached : visit step enter relist (opening allowCreate) ops = .stay s) (key : Key)
    (target : String) (created : step s key = .create target) :
    target ∉ s.candidates ∧
      target ≠ "" ∧ Linger.Target.Name.Accepted ((target.splitOn "@").headD "") :=
  ((h.1 allowCreate ops s reached).2.1 key target created).2.2

/-- **`picker_eof_empty`, which `chooser_explicit` replaced**: of any chooser that does only what
one asks of it, at every state a visit reaches, Ctrl-D ends the visit on an empty query and
otherwise leaves the state as it is. -/
theorem Explicit.picker_eof_empty (h : Explicit step enter relist matchCount hidden)
    (reached : visit step enter relist (opening allowCreate) ops = .stay s) :
    step s .deleteCharEof = if s.query = "" then .cancel else .stay s :=
  (h.1 allowCreate ops s reached).2.2.1

/-- **`picker_moves_cycle`, which `chooser_explicit` replaced**: of any chooser that does only what
one asks of it, at every state a visit reaches, `k` downs and `k` ups move the cursor around the
`n` rows Enter acts on as a cycle, and change nothing when there are none. -/
theorem Explicit.picker_moves_cycle (h : Explicit step enter relist matchCount hidden)
    (reached : visit step enter relist (opening allowCreate) ops = .stay s) (n k : Nat)
    (rows : ∀ i, (∃ next, step { s with cursor := i } .accept = .stay next) ↔ n ≤ i)
    (row : s.cursor < n ∨ n = 0) :
    press step s (List.replicate k .down) =
        .stay (if n = 0 then s else { s with cursor := (s.cursor + k) % n }) ∧
      press step s (List.replicate k .up) =
        .stay (if n = 0 then s else { s with cursor := ((s.cursor - k : Int) % n).toNat }) :=
  (h.1 allowCreate ops s reached).2.2.2.2.1 n k rows row

/-- **`matchCount_push`, which `chooser_explicit` replaced**: of any chooser that does only what
one asks of it, at every state a visit reaches, typing a character never makes the query match
more rows. -/
theorem Explicit.matchCount_push (h : Explicit step enter relist matchCount hidden)
    (reached : visit step enter relist (opening allowCreate) ops = .stay s) (typed : State)
    (c : Char) (push : typed = { s with query := s.query.push c }) :
    matchCount typed ≤ matchCount s := push ▸ (h.1 allowCreate ops s reached).2.2.2.2.2 c

/-- **`hidden_adds_up`, which `chooser_explicit` replaced**: of any chooser that does only what
one asks of it, the count of the rows it leaves out is the sum of the counts it names, when it
names any. -/
theorem Explicit.hidden_adds_up (h : Explicit step enter relist matchCount hidden)
    (targets : List String) :
    (hidden targets).2 = [] ∨ ((hidden targets).2.map (·.2)).sum = (hidden targets).1 := h.2 targets

end Linger.Selector.Picker

end

namespace Linger.Selector.Picker

/-- The one index that finds a row in a list of at most one row is the first. -/
theorem index_of_single {c : Prop} [Decidable c] {x y : Item} {k : Nat}
    (h : (if c then [x] else [])[k]? = some y) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => split at h <;> simp at h

/-- Linger's chooser creates only on Enter with the cursor on its create row, the row past those its
query matches. -/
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

/-- Linger's chooser keeps the visit going on every key but Enter, the cancel key and Ctrl-D. -/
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

/-- **The chooser does only what one asks of it**: linger's chooser meets `Explicit`, each part at
every state, so at every state a visit reaches. -/
theorem explicit_holds : Explicit step enter relist matchCount Linger.Display.View.hidden :=
  ⟨fun _ _ s _ =>
    ⟨fun key target attached => (step_attach_mem s key target attached).1, fun key target created =>
      by
      obtain ⟨-, absent, nonempty, valid, -⟩ := step_create_valid s key target created
      obtain ⟨accept, row⟩ := step_create_row s key target created
      exact ⟨accept, row, absent, nonempty, valid⟩, step_deleteCharEof s, step_keeps_visit s,
      fun n k rows row => moves_cycle s n k rows row, matchCount_push s⟩,
    Linger.Display.View.hidden_adds_up⟩

/-- Of the two rows `a` and `b`, the second selected, a clamped down stays there, where the cycle
selects the first: `clamped`'s moves do not cycle at this state. -/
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

/-- A chooser whose moves stop at the ends does not do only what one asks of it: a read-only visit
that enters with the rows `a` and `b`, returning to `b`, holds the state where a clamped down
stays on `b`. -/
theorem clamped_not_explicit (hidden : List String → Nat × List (String × Nat)) :
    ¬Explicit (clamped step) enter relist matchCount hidden := fun h =>
  clamped_not_cycle_at
    (h.1 false [.enter [] (some "b") ["a", "b"] []]
        { candidates := ["a", "b"], cursor := 1, allowCreate := false } rfl).2.2.2.2.1

/-- A chooser whose Ctrl-D ends the visit whatever the query holds does not do only what one asks
of it: it ends a visit once a character is typed. -/
theorem eofCancels_not_explicit (hidden : List String → Nat × List (String × Nat)) :
    ¬Explicit (eofCancels step) enter relist matchCount hidden := by
  intro h
  have printable : Input.printable 'a' = true := (Input.printable_iff 'a').mpr (by decide)
  have stepped :
    visit (eofCancels step) enter relist (opening true) [.key (.text 'a')] =
      .stay
        { opening true with
          query := "".push 'a', cursor := 0 } := by
    simp [visit, eofCancels, step, printable, opening, maxQueryLength]
  have typed := (h.1 true [.key (.text 'a')] _ stepped).2.2.1
  simp [eofCancels] at typed

/-- A chooser whose Enter creates whichever row the cursor is on does not do only what one asks of
it: entered with the one row `a`, its cursor on `a`, it creates `main`, the name its create row
holds. -/
theorem createsAny_not_explicit (hidden : List String → Nat × List (String × Nat)) :
    ¬Explicit (createsAny step matchCount) enter relist matchCount hidden := by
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
  rw [one] at row
  exact absurd row (by decide)

end Linger.Selector.Picker
