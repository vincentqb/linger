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

/-! # The watches a connection holds

What a watch's look, a free writer's update, a watch's end and a read of an attach's connection
change of a connection, and the ids it then holds a watch under; the updates the spec states, each
naming its subscription. The sessions table's subscriber first holds its subscription's listing, a
later listing sends nothing and replaces the latest records, and a free writer sends
`sessions/changed` exactly when the latest records differ from those it told; a screen's and a
history's looks and updates do likewise. An update brings a view to the latest records, and a log
keeps the last entries, at most its cap, and counts the ones before them. -/

namespace Linger.App.Serve

open ExactJSON (Value toValue)

/-! ## Watches held -/

/-- A watch set or dropped, or one more asked for, leaves the rest of a connection as it was. -/
theorem setWatch_eq (s : State) (id : Id) (w : Watch Session.Wire.Decoder) :
    ∃ ws, s.setWatch id w = { s with watches := ws } := ⟨_, rfl⟩

/-- A watch dropped, with its turn, leaves the rest of a connection as it was. -/
theorem dropWatch_eq (s : State) (id : Id) :
    ∃ ws qs,
      s.dropWatch id =
        { s with
          watches := ws, queue := qs } := ⟨_, _, rfl⟩

/-- Looking up a key among pairs, one of which is set to a value under its key. -/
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

/-- Looking up a key among pairs less those under one key. -/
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

/-- What a connection holds for a watch once one is set: the watch, where it held one, and for
every other id what it held. -/
theorem setWatch_watching (s : State) (id : Id) (w : Watch Session.Wire.Decoder) (key : Id) :
    (s.setWatch id w).watching key =
      if key = id then (s.watching key).map fun _ => w else s.watching key :=
  lookup_set id w s.watches key

/-- What a connection holds once a watch is dropped: none for it, and for every other id what it
held. -/
theorem dropWatch_watching (s : State) (id : Id) (key : Id) :
    (s.dropWatch id).watching key = if key = id then none else s.watching key :=
  lookup_drop id s.watches key

/-- What a connection holds once a turn is queued: what it held. -/
@[simp]
theorem queueTurn_watching (s : State) (t : Turn) (key : Id) :
    (s.queueTurn t).watching key = s.watching key := rfl

/-- What a connection holds once a turn is taken: what it held. -/
@[simp]
theorem dropTurn_watching (s : State) (t : Turn) (key : Id) :
    (s.dropTurn t).watching key = s.watching key := rfl

/-- Looking up a key among pairs, one more appended. -/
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

/-- A watch's look sets the watch it finds and queues its turn, and nothing else. -/
theorem watched_eq (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    ∃ ws qs,
      (watched s id screen left).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold watched
  split
  all_goals exact ⟨_, _, rfl⟩

/-- A free writer's update of a watch sets the watch it finds and takes its turn, and nothing
else. -/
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

/-- A watch's end drops the watch it finds, with its turn, and nothing else. -/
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

/-- A watch's look holds a watch under an id exactly where the connection held one. -/
theorem watched_watching (s : State) (id : Id) (screen : Screen) (left : Log Line) (key : Id) :
    ((watched s id screen left).1.watching key).isSome = (s.watching key).isSome := by
  unfold watched
  split
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rw [queueTurn_watching, setWatch_watching]; split <;> simp
  · rfl

/-- A free writer's update holds a watch under an id exactly where the connection held one. -/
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

/-- A watch's end holds a watch under an id only where the connection held one. -/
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

/-- A read of an attach's connection sets the attach and queues its turn, or drops it with its
turn, and nothing else. -/
theorem streamed_eq (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    ∃ ws qs,
      (streamed s id readOnly link dec pending bytes said).1 =
        { s with
          watches := ws, queue := qs } := by
  simp only [streamed]
  split
  · exact dropWatch_eq _ _
  · split
    · exact dropWatch_eq _ _
    · exact ⟨_, _, rfl⟩

/-- A read of an attach's connection, as a connection takes it, sets the attach and queues its
turn, or drops it with its turn, and nothing else. -/
theorem readAttach_eq (s : State) (id : Id) (bytes : List UInt8) (said : Log String) :
    ∃ ws qs,
      (readAttach s id bytes said).1 =
        { s with
          watches := ws, queue := qs } := by
  unfold readAttach
  split
  · exact streamed_eq _ _ _ _ _ _ _ _
  · exact streamed_eq _ _ _ _ _ _ _ _
  · exact ⟨_, s.queue, rfl⟩
  · split
    · exact ⟨_, s.queue, rfl⟩
    · exact ⟨_, s.queue, rfl⟩
  · exact ⟨s.watches, s.queue, rfl⟩

/-- A read of an attach's connection holds a watch under an id only where the connection held
one. -/
theorem streamed_watching (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) (key : Id)
    (held : ((streamed s id readOnly link dec pending bytes said).1.watching key).isSome) :
    (s.watching key).isSome := by
  simp only [streamed] at held
  split at held
  · rw [dropWatch_watching] at held
    split at held
    · simp at held
    · exact held
  · split at held
    · rw [dropWatch_watching] at held
      split at held
      · simp at held
      · exact held
    · rw [queueTurn_watching, setWatch_watching] at held
      split at held
      · simpa using held
      · exact held

/-- A read of an attach's connection, as a connection takes it, holds a watch under an id only
where the connection held one. -/
theorem read_watching (s : State) (id : Id) (bytes : List UInt8) (said : Log String) (key : Id)
    (held : ((readAttach s id bytes said).1.watching key).isSome) : (s.watching key).isSome := by
  unfold readAttach at held
  split at held
  · exact streamed_watching s id _ _ {} [] bytes said key held
  · exact streamed_watching s id _ _ _ _ bytes said key held
  · rw [setWatch_watching] at held
    split at held
    · simpa using held
    · exact held
  · split at held
    all_goals
      rw [setWatch_watching] at held
      split at held
      · simpa using held
      · exact held
  · exact held

/-- The sessions table's update is the one the spec states. -/
theorem changed_eq (id : Id) (records : List Record) (gone : List String) :
    changed id records gone = update id records gone := toValue_changed _

/-- A screen's update, its last too, is the one the spec states. -/
theorem Screen.changed_eq (id : Id) (u : Screen.Update) (closed : Option Result) :
    Screen.changed id u closed = Screen.update id u closed := toValue_screenChanged _

/-- A history's update, its last too, is the one the spec states. -/
theorem Log.changed_eq (id : Id) (log : Log Line) (closed : Option Result) :
    Log.changed id log closed = Log.update id log closed := toValue_historyChanged _

/-- An update's params name the subscription they update. -/
theorem update_names (id : Id) (records : List Record) (gone : List String) :
    member? "subscription" (changed id records gone) = some id.value := by
  simp [changed_eq, update, Changed.json, member?_tableOf, List.lookup]

/-- A screen's update names its subscription, closed or not. -/
theorem screen_update_names (id : Id) (u : Screen.Update) (closed : Option Result) :
    member? "subscription" (Screen.changed id u closed) = some id.value := by
  simp only [Screen.changed, toValue_screenChanged, ScreenChanged.json, member?_tableOf, optional]
  cases closed <;> cases u.cursor <;> simp [List.lookup]

/-- A history's update names its subscription, closed or not. -/
theorem log_update_names (id : Id) (log : Log Line) (closed : Option Result) :
    member? "subscription" (Log.changed id log closed) = some id.value := by
  simp only [Log.changed, toValue_historyChanged, HistoryChanged.json, member?_tableOf, optional]
  cases closed <;> simp [List.lookup]

/-- A table's update names its subscription, closed or not. -/
theorem table_update_names (id : Id) (f : Table.Frame) (closed : Option Result) :
    member? "subscription" (Table.update id f closed) = some id.value := by
  cases closed <;>
    simp [Table.update, Table.Frame.lead, Table.Frame.head, Table.Frame.tail, member?_tableOf,
      optional, List.lookup]

/-- **What a free writer sends the subscriber**: `sessions/changed`, exactly when the latest
records differ from what it last told the subscriber, with the records that differ and the keys
that went; then it has told the latest. -/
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

/-- **The subscription's own listing is the table its subscriber first holds.** -/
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

/-- **A later listing sends nothing and replaces the latest records**, keeping what the
subscriber was told. -/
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

/-! ## A watch's table and log -/

/-- **A screen's first look answers its request with the screen**, which its subscriber then
holds. -/
theorem watched_screen_opens (s : State) (version : String) (id : Id) (screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked false)) :
    (step s (.watched id screen left)).2 = [.answer id (result .done screen.shows)] ∧
      (step s (.watched id screen left)).1.watching id = some (.screen screen screen) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, asked, setWatch_watching]

/-- **A screen's later look sends nothing and replaces its latest screen**, keeping what its
subscriber was told. -/
theorem watched_screen (s : State) (version : String) (id : Id) (told latest screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.screen told latest)) :
    (step s (.watched id screen left)).2 = [] ∧
      (step s (.watched id screen left)).1.watching id = some (.screen told screen) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, holds, setWatch_watching]

/-- **What a free writer sends a screen's subscriber**: its changes, exactly when the latest look
differs from what the subscriber was told; then it has told the latest. -/
theorem flush_screen (s : State) (version : String) (id : Id) (told latest : Screen)
    (ready : s.phase = .ready version) (holds : s.watching id = some (.screen told latest)) :
    (step s (.flush id)).2 =
        (if told = latest then []
        else [.notify "session/screen/changed" (Screen.update id (Screen.changes told latest))]) ∧
      (step s (.flush id)).1.watching id = some (.screen latest latest) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching, Screen.changed_eq]

/-- **A history's first look answers its request**, and keeps the lines that left since. -/
theorem watched_history_opens (s : State) (version : String) (id : Id) (screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked true)) :
    (step s (.watched id screen left)).2 = [.answer id (result .done {})] ∧
      (step s (.watched id screen left)).1.watching id =
        some (.history (Log.append historyCap {} left)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, asked, setWatch_watching]

/-- **A history's later look sends nothing and adds the lines that left to its log.** -/
theorem watched_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (screen : Screen) (left : Log Line) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.history pending)) :
    (step s (.watched id screen left)).2 = [] ∧
      (step s (.watched id screen left)).1.watching id =
        some (.history (Log.append historyCap pending left)) := by
  refine ⟨?_, ?_⟩ <;> simp [step, watched, ready, holds, setWatch_watching]

/-- **What a free writer sends a history's subscriber**: its log since the last update, when it
holds a line or a drop; then it holds none. -/
theorem flush_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (ready : s.phase = .ready version) (holds : s.watching id = some (.history pending)) :
    (step s (.flush id)).2 =
        (if pending.tail = [] ∧ pending.dropped = 0 then []
        else [.notify "session/history/changed" (Log.update id pending)]) ∧
      (step s (.flush id)).1.watching id = some (.history {}) := by
  refine ⟨?_, ?_⟩ <;> simp [step, flushed, ready, holds, setWatch_watching, Log.changed_eq]

/-- The first record under a key that a filter keeps, of records no two of which share a key:
the first under it, if the filter keeps it. -/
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

/-- **An update brings a view to the latest records**: applying the records that differ from
`told` and the keys that went gives, under every key, the latest record, read without the clock,
when no two latest records share a key. -/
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

/-- Pushing onto a log within its cap: its tail with the entry, less the first when it held as
many as its cap already, which it counts. -/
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

/-- **A log keeps the last entries, at most its cap, and counts the ones before them.** -/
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
