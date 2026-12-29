module

public import Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Api
import all Linger.App.CoreCode.Commands
import all Linger.App.Proofs.Api
import all Linger.App.CoreCode.Codec
import Linger.App.Proofs.Codec
import Linger.App.Proofs.Readers

namespace Linger.App.Serve

open ExactJSON (Value toValue)

theorem setWatch_eq (s : State) (id : Id) (w : Watch) :
    ∃ ws, s.setWatch id w = { s with watches := ws } := ⟨_, rfl⟩

theorem dropWatch_eq (s : State) (id : Id) :
    ∃ ws qs,
      s.dropWatch id =
        { s with
          watches := ws, queue := qs } := ⟨_, _, rfl⟩

theorem lookup_set {β : Type} (id : Id) (w : β) :
    ∀ (pairs : List (Id × β)) (key : Id),
      (pairs.map fun entry => if entry.1 = id then (id, w) else entry).lookup key =
        if key = id then (pairs.lookup key).map fun _ => w else pairs.lookup key
  | [], key => by simp [List.lookup]
  | (k, v) :: rest, key => by
    have ih := lookup_set id w rest key
    simp only [List.map_cons]
    by_cases asked : key = k
    · subst asked
      by_cases here : key = id
      · subst here
        simp [List.lookup_cons_self]
      · simp [List.lookup_cons_self, here]
    · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
      by_cases here : k = id
      · subst here
        have : (key == k) = false := other
        simp only [↓reduceIte, List.lookup_cons, this]
        exact ih
      · simp only [here, ↓reduceIte, List.lookup_cons, other]
        exact ih

theorem lookup_drop {β : Type} (id : Id) :
    ∀ (pairs : List (Id × β)) (key : Id),
      (pairs.filter fun entry => entry.1 != id).lookup key =
        if key = id then none else pairs.lookup key
  | [], key => by simp [List.lookup]
  | (k, v) :: rest, key => by
    have ih := lookup_drop id rest key
    simp only [List.filter_cons]
    by_cases here : k = id
    · subst here
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases asked : key = k
      · simp [asked]
      · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
        simp [asked, List.lookup_cons, other]
    · have keep : (k != id) = true := by simpa using here
      simp only [keep, ↓reduceIte]
      by_cases asked : key = k
      · subst asked
        simp [List.lookup_cons_self, here]
      · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
        simp only [List.lookup_cons, other]
        exact ih

theorem setWatch_watching (s : State) (id : Id) (w : Watch) (key : Id) :
    (s.setWatch id w).watching key =
      if key = id then (s.watching key).map fun _ => w else s.watching key :=
  lookup_set id w s.watches key

theorem dropWatch_watching (s : State) (id : Id) (key : Id) :
    (s.dropWatch id).watching key = if key = id then none else s.watching key :=
  lookup_drop id s.watches key

@[simp]
theorem queueTurn_watching (s : State) (t : Turn) (key : Id) :
    (s.queueTurn t).watching key = s.watching key := rfl

@[simp]
theorem dropTurn_watching (s : State) (t : Turn) (key : Id) :
    (s.dropTurn t).watching key = s.watching key := rfl

theorem lookup_append_one {β : Type} (id : Id) (w : β) :
    ∀ (pairs : List (Id × β)) (key : Id),
      (pairs ++ [(id, w)]).lookup key = (pairs.lookup key).or (if key = id then some w else none)
  | [], key => by
    by_cases asked : key = id
    · subst asked
      simp [List.lookup_cons_self]
    · have other : (key == id) = false := beq_eq_false_iff_ne.mpr asked
      simp [List.lookup_cons, other, asked, List.lookup]
  | (k, v) :: rest, key => by
    have ih := lookup_append_one id w rest key
    by_cases asked : key = k
    · subst asked
      simp [List.lookup_cons_self]
    · have other : (key == k) = false := beq_eq_false_iff_ne.mpr asked
      simp only [List.cons_append, List.lookup_cons, other]
      exact ih

theorem watched_eq (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    ∃ ws qs,
      (watched s id screen left).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold watched
  split
  all_goals exact ⟨_, _, rfl⟩

theorem flushed_eq (s : State) (id : Id) :
    ∃ ws qs,
      (flushed s id).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold flushed
  split
  all_goals
    first
    | exact ⟨_, _, rfl⟩
    | (split <;> exact ⟨_, _, rfl⟩)

theorem unwatched_eq (s : State) (id : Id) (found : Api.Found) (said : Log String) :
    ∃ ws qs,
      (unwatched s id found said).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold unwatched
  split
  all_goals
    first
    | exact dropWatch_eq _ _
    | exact ⟨s.watches, s.queue, rfl⟩

theorem watched_watching (s : State) (id : Id) (screen : Screen) (left : Log Line) (key : Id) :
    ((watched s id screen left).1.watching key).isSome = (s.watching key).isSome := by
  unfold watched
  split
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rfl

theorem flushed_watching (s : State) (id : Id) (key : Id) :
    ((flushed s id).1.watching key).isSome = (s.watching key).isSome := by
  unfold flushed
  split
  · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · split
    · rfl
    · rw [dropTurn_watching, setWatch_watching]; split <;> simp
  · rfl

theorem unwatched_watching (s : State) (id : Id) (found : Api.Found) (said : Log String) (key : Id)
    (held : ((unwatched s id found said).1.watching key).isSome) : (s.watching key).isSome := by
  unfold unwatched at held
  split at held
  all_goals
    first
    | exact held
    | ( rw [dropWatch_watching] at held
        split at held
        · simp at held
        · exact held)

theorem readAttach_eq (s : State) (id : Id) (bytes : List UInt8) :
    ∃ ws qs,
      (readAttach s id bytes).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold readAttach
  split
  all_goals exact ⟨_, _, rfl⟩

theorem read_watching (s : State) (id : Id) (bytes : List UInt8) (key : Id) :
    ((readAttach s id bytes).1.watching key).isSome = (s.watching key).isSome := by
  unfold readAttach
  split
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rfl

theorem changed_eq (id : Id) (records : List Record) (gone : List String) :
    changed id records gone = update id records gone := toValue_changed _

theorem Screen.changed_eq (id : Id) (u : Screen.Update) (closed : Option Result) :
    Screen.changed id u closed = Screen.update id u closed := toValue_screenChanged _

theorem Log.changed_eq (id : Id) (log : Log Line) (closed : Option Result) :
    Log.changed id log closed = Log.update id log closed := toValue_historyChanged _

theorem update_names (id : Id) (records : List Record) (gone : List String) :
    member? "subscription" (changed id records gone) = some id.value := by
  simp [changed_eq, update, Changed.json, member?_tableOf, List.lookup]

theorem screen_update_names (id : Id) (u : Screen.Update) (closed : Option Result) :
    member? "subscription" (Screen.changed id u closed) = some id.value := by
  simp only [Screen.changed, toValue_screenChanged, ScreenChanged.json, member?_tableOf, optional]
  cases closed <;> cases u.cursor <;> simp [List.lookup]

theorem log_update_names (id : Id) (log : Log Line) (closed : Option Result) :
    member? "subscription" (Log.changed id log closed) = some id.value := by
  simp only [Log.changed, toValue_historyChanged, HistoryChanged.json, member?_tableOf, optional]
  cases closed <;> simp [List.lookup]

theorem table_update_names (id : Id) (f : Table.Frame) (closed : Option Result) :
    member? "subscription" (Table.update id f closed) = some id.value := by
  cases closed <;>
    simp [Table.update, Table.Frame.lead, Table.Frame.head, Table.Frame.tail, member?_tableOf,
      optional, List.lookup]

theorem step_writable (s : State) (version : String) (id : Id) (told latest : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id)
    (was : s.told = some told) (now : s.latest = some latest) :
    (step s .writable).2 =
        (if changes told latest = [] ∧ removed told latest = [] then []
        else [.notify "sessions/changed" (update id (changes told latest) (removed told latest))]) ∧
      (step s .writable).1.subscription = some id ∧
      (step s .writable).1.told = some latest ∧ (step s .writable).1.latest = some latest := by
  obtain ⟨stage, open?, toldRecords, latestRecords, watches⟩ := s
  simp only [State.phase, State.subscription, State.told, State.latest] at ready subscribed was now
  subst ready subscribed was now
  exact
    ⟨by
      simp only [step, changed_eq]; rfl, rfl, rfl, rfl⟩

theorem step_opened (s : State) (version : String) (id : Id) (records : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id) :
    (step s (.opened id records)).2 = [] ∧
      (step s (.opened id records)).1.subscription = some id ∧
      (step s (.opened id records)).1.told = some records ∧
      (step s (.opened id records)).1.latest = some records := by
  have opened :
    step s (.opened id records) =
      ({ s with
          toldRecords := some records, latestRecords := some records },
        []) := by
    simp [step, ready, subscribed]
  rw [opened]
  exact ⟨rfl, subscribed, rfl, rfl⟩

theorem step_sampled (s : State) (version : String) (id : Id) (told records : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id)
    (was : s.told = some told) :
    (step s (.sampled records)).2 = [] ∧
      (step s (.sampled records)).1.subscription = some id ∧
      (step s (.sampled records)).1.told = some told ∧
      (step s (.sampled records)).1.latest = some records := by
  obtain ⟨stage, open?, toldRecords, latestRecords, watches⟩ := s
  simp only [State.phase, State.subscription, State.told] at ready subscribed was
  subst ready subscribed was
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem watched_screen_opens (s : State) (version : String) (id : Id) (screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked false)) :
    (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
      (step s (.watched id screen left)).1.watching id = some (.screen screen screen) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, asked, setWatch_watching]

theorem watched_screen (s : State) (version : String) (id : Id) (told latest screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.screen told latest)) :
    (step s (.watched id screen left)).2 = [] ∧
      (step s (.watched id screen left)).1.watching id = some (.screen told screen) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, holds, setWatch_watching]

theorem flush_screen (s : State) (version : String) (id : Id) (told latest : Screen)
    (ready : s.phase = .ready version) (holds : s.watching id = some (.screen told latest)) :
    (step s (.flush id)).2 =
        (if told = latest then []
        else [.notify "session/screen/changed" (Screen.update id (Screen.changes told latest))]) ∧
      (step s (.flush id)).1.watching id = some (.screen latest latest) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching, Screen.changed_eq]

theorem watched_history_opens (s : State) (version : String) (id : Id) (screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked true)) :
    (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
      (step s (.watched id screen left)).1.watching id =
        some (.history (Log.append historyCap {} left)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, asked, setWatch_watching]

theorem watched_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (screen : Screen) (left : Log Line) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.history pending)) :
    (step s (.watched id screen left)).2 = [] ∧
      (step s (.watched id screen left)).1.watching id =
        some (.history (Log.append historyCap pending left)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, holds, setWatch_watching]

theorem flush_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (ready : s.phase = .ready version) (holds : s.watching id = some (.history pending)) :
    (step s (.flush id)).2 =
        (if pending.tail = [] ∧ pending.dropped = 0 then []
        else [.notify "session/history/changed" (Log.update id pending)]) ∧
      (step s (.flush id)).1.watching id = some (.history {}) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching, Log.changed_eq]

theorem find_filter_keyed (keep : Record → Bool) (key : String) :
    ∀ (records : List Record),
      (records.map Record.key).Nodup →
        (records.filter keep).find? (·.key == key) = (records.find? (·.key == key)).filter keep
  | [], _ => rfl
  | record :: rest, keyed => by
    simp only [List.map_cons, List.nodup_cons] at keyed
    obtain ⟨fresh, keyed⟩ := keyed
    have ih := find_filter_keyed keep key rest keyed
    by_cases here : record.key = key
    · have later : rest.find? (·.key == key) = none := by
        rw [List.find?_eq_none]
        intro other member same
        apply fresh
        exact
          List.mem_map.mpr
            ⟨other, member, by
              simp at same; rw [same, here]⟩
      rw [later] at ih
      by_cases kept : keep record = true
      · simp [kept, here, Option.filter]
      · simp [kept, here, ih, Option.filter]
    · by_cases kept : keep record = true
      · simp [kept, here, ih]
      · simp [kept, here, ih]

theorem View.converges (told latest : List Record) (keyed : (latest.map Record.key).Nodup)
    (key : String) :
    (View.apply (View.of told) (changes told latest) (removed told latest) key).map Record.reading =
      (View.of latest key).map Record.reading := by
  unfold View.apply View.of changes
  rw [find_filter_keyed _ key latest keyed]
  split
  · rename_i gone
    have none : latest.find? (·.key == key) = none := by
      simp only [removed, List.contains_iff_mem, List.mem_filter, Bool.not_eq_true',
        List.any_eq_false] at gone
      rw [List.find?_eq_none]
      intro record member same
      exact absurd same (by simpa using gone.2 record member)
    rw [none]
  · rename_i gone
    cases found : latest.find? (·.key == key) with
    | none =>
      have untold : told.find? (·.key == key) = none := by
        rw [List.find?_eq_none]
        intro record member same
        apply gone
        simp only [removed, List.contains_iff_mem, List.mem_filter, List.mem_map, Bool.not_eq_true',
          List.any_eq_false]
        refine ⟨⟨record, member, by simpa using same⟩, fun other inLatest hit => ?_⟩
        rw [List.find?_eq_none] at found
        exact found other inLatest hit
      simp [untold]
    | some
      latestRecord =>
      have sameKey : latestRecord.key = key := by simpa using List.find?_some found
      by_cases differs :
        ((told.find? (·.key == latestRecord.key)).map Record.reading != some latestRecord.reading) =
          true
      · simp [Option.filter, differs]
      · simp only [Option.filter, differs, Bool.false_eq_true, ↓reduceIte, Option.none_or]
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at differs
        rw [sameKey] at differs
        rw [differs]
        rfl

theorem Log.push_fits {α : Type} (cap : Nat) (log : Log α) (entry : α)
    (fits : log.tail.length ≤ cap) :
    (Log.push cap log entry).tail = (log.tail ++ [entry]).drop (log.tail.length + 1 - cap) ∧
      (Log.push cap log entry).dropped = log.dropped + (log.tail.length + 1 - cap) := by
  unfold Log.push
  split
  · rename_i room
    simp only [List.length_append, List.length_singleton] at room
    simp [Nat.sub_eq_zero_of_le room]
  · rename_i full
    simp only [List.length_append, List.length_singleton] at full
    have one : log.tail.length + 1 - cap = 1 := by omega
    simp [one]

theorem Log.fold_push {α : Type} (cap : Nat) :
    ∀ (entries : List α) (log : Log α),
      log.tail.length ≤ cap →
        (entries.foldl (Log.push cap) log).tail =
            (log.tail ++ entries).drop ((log.tail ++ entries).length - cap) ∧
          (entries.foldl (Log.push cap) log).dropped =
            log.dropped + ((log.tail ++ entries).length - cap)
  | [], log, fits => by simp [Nat.sub_eq_zero_of_le fits]
  | entry :: rest, log, fits => by
    obtain ⟨tail, dropped⟩ := Log.push_fits cap log entry fits
    have fits' : (Log.push cap log entry).tail.length ≤ cap := by
      rw [tail, List.length_drop, List.length_append, List.length_singleton]
      omega
    obtain ⟨ih₁, ih₂⟩ := Log.fold_push cap rest (Log.push cap log entry) fits'
    have pushed :
      (Log.push cap log entry).tail ++ rest =
        (log.tail ++ entry :: rest).drop (log.tail.length + 1 - cap) := by
      rw [tail, show log.tail ++ entry :: rest = (log.tail ++ [entry]) ++ rest by simp,
        List.drop_append_of_le_length (l₁ := log.tail ++ [entry])
          (by
            rw [List.length_append, List.length_singleton]; omega)]
    have size :
      ((Log.push cap log entry).tail ++ rest).length =
        log.tail.length + 1 + rest.length - (log.tail.length + 1 - cap) := by
      rw [pushed, List.length_drop, List.length_append, List.length_cons]
      omega
    simp only [List.foldl_cons]
    refine ⟨?_, ?_⟩
    · rw [ih₁, pushed, List.drop_drop, ← pushed, size, List.length_append, List.length_cons]
      congr 1
      omega
    · rw [ih₂, dropped, size, List.length_append, List.length_cons]
      omega

end Linger.App.Serve
