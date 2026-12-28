module

import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve

/-! # A connection's frame: the watches an event keeps and the effects it owns

An event keeps every watch a connection holds but those it names (`WatchesKept`): a line names the
watch a request of its own asks for and those its calls end or are a control of, any other event
of a watch names that watch, and a request's answer, a listing and the writer's being free name
none. Each effect an event writes is one it owns (`EffectsNamed`): a line's calls each write only
what `Quiet` admits and what the call owns (`CallOwns`), the answer of a watch not answered yet
that it unsubscribes or, an attach's or a table's, detaches, the answers of the controls the link
of a watch it ends awaits, and the messages of a control; any other event writes only of the watch
it names, of the kinds `Event.Owns` admits there, or a response, or `sessions/changed` once the
connection told records and holds the latest. Both hold at every state, reached or not
(`frame_step`). -/

namespace Linger.App.Serve

open ExactJSON (Value)

/-! ## A call's frame -/

/-- The requests that ask for a watch of a session's terminal. -/
abbrev watchMethods : List String :=
  ["session/screen", "session/history", "session/attach", "session/table"]

/-- What a call owns of what it writes, from a connection at `s`: the answer to the request of a
watch held there not answered yet (`Watch.Unanswered`) that it unsubscribes, or of an attach or a
table asked for that it detaches; messages handed to the session of the attach or the table it is a
control of (`Method.control?`); the answer of a control that the link of a watch it ends
(`Method.ends?`) awaits (`Link.awaits`); and anything else, which `Quiet` bounds. -/
def CallOwns (s : State) (m : Method) : Effect → Prop
  | .answer id _ =>
    (m = .«sessions/unsubscribe» id ∧ ∃ w, s.watching id = some w ∧ w.Unanswered) ∨
      m = .«session/detach» none (some id) ∧
        ((∃ readOnly host, s.watching id = some (.attaching readOnly host)) ∨
          ∃ readOnly host, s.watching id = some (.tabling readOnly host))
  | .forward id .. => m.control? = some id
  | .reply n _ =>
    ∃ id w link, s.watching id = some w ∧ w.link? = some link ∧ n ∈ link.awaits ∧ m.ends? = some id
  | _ => True

/-- What a call does to a connection's watches, from `s` to `s'`, writing `effects`, the line
holding it as `ctx` says: every watch is as it was, but the one the call opens (`Opens`), the one
it ends, which it holds no more, and the one it is a control of, when the line holds it alone as a
request; and each effect is one the call owns (`CallOwns`). -/
structure Framed (ctx : Option (Option Id)) (m : Method) (s s' : State) (effects : List Effect) :
    Prop where
  /-- Every watch is as it was, but those the call opens, ends or is a control of. -/
  kept :
    ∀ id,
      s'.watching id = s.watching id ∨
        Opens ctx s m id watchMethods ∨
        m.ends? = some id ∧ s'.watching id = none ∨ m.control? = some id ∧ ∃ n, ctx = some (some n)
  /-- Each effect is one the call owns. -/
  owns : ∀ e ∈ effects, CallOwns s m e

/-- A call that changes nothing and writes nothing is framed. -/
theorem Framed.idle {ctx : Option (Option Id)} {m : Method} {s : State} : Framed ctx m s s [] :=
  ⟨fun _ => .inl rfl, fun _ held => by cases held⟩

/-- A watch set holds every other watch as it was. -/
theorem setWatch_other (s : State) (id : Id) (w : Watch) {key : Id} (other : key ≠ id) :
    (s.setWatch id w).watching key = s.watching key := by rw [setWatch_watching, ite_eq_right other]

/-- A watch dropped holds every other watch as it was. -/
theorem dropWatch_other (s : State) (id : Id) {key : Id} (other : key ≠ id) :
    (s.dropWatch id).watching key = s.watching key := by rw [dropWatch_watching, ite_eq_right other]

/-- A watch dropped is held no more. -/
theorem dropWatch_self (s : State) (id : Id) : (s.dropWatch id).watching id = none := by
  rw [dropWatch_watching, ite_eq_left rfl]

/-- The controls a link awaits, settled, are answered, each one it awaits. -/
theorem settle_awaits (link : Link) :
    ∀ e ∈ link.settle, ∃ n answer, e = .reply n answer ∧ n ∈ link.awaits := by
  intro e held
  obtain ⟨a, within, rfl⟩ := List.mem_map.mp held
  exact ⟨a.asker, _, rfl, List.mem_map.mpr ⟨a, within, rfl⟩⟩

/-- `sessions/unsubscribe` of a key, of the call that unsubscribes it, framed. -/
theorem unsubscribe_framed (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (same : m = .«sessions/unsubscribe» key) :
    Framed ctx m s (unsubscribe s key).1 (unsubscribe s key).2.1 := by
  have ends : m.ends? = some key := by
    subst same
    rfl
  unfold unsubscribe
  split
  · refine ⟨fun id => ?_, fun e held => ?_⟩
    · by_cases same : id = key
      · subst same
        exact .inr (.inr (.inl ⟨ends, dropWatch_self _ _⟩))
      · left
        rw [dropWatch_other _ _ same]
        split <;> rfl
    · dsimp only at held
      split at held
      · rename_i heq
        rw [List.mem_singleton.mp held]
        exact .inl ⟨same, _, heq, trivial⟩
      · rename_i heq
        rw [List.mem_singleton.mp held]
        exact .inl ⟨same, _, heq, trivial⟩
      · rename_i heq
        rw [List.mem_singleton.mp held]
        exact .inl ⟨same, _, heq, trivial⟩
      · rename_i w _ _ _ heq
        cases linked : w.link? with
        | none =>
          rw [linked] at held
          cases held
        | some link =>
          rw [linked] at held
          obtain ⟨n, answer, rfl, within⟩ := settle_awaits link e held
          exact ⟨key, w, link, heq, linked, within, ends⟩
      · cases held
  · exact Framed.idle

/-- A watch dropped by a call that ends it, writing what the call owns, framed. -/
theorem dropped_framed (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (effects : List Effect) (ends : m.ends? = some key) (owns : ∀ e ∈ effects, CallOwns s m e) :
    Framed ctx m s (s.dropWatch key) effects := by
  refine ⟨fun id => ?_, owns⟩
  by_cases same : id = key
  · subst same
    exact .inr (.inr (.inl ⟨ends, dropWatch_self _ _⟩))
  · exact .inl (dropWatch_other _ _ same)

/-- A control of a writable attach or table, framed. -/
theorem forward_framed (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id) (w : Watch)
    (link : Link) (control : Control) (controls : m.control? = some key) :
    Framed ctx m s (forward s ctx key w link control).1 (forward s ctx key w link control).2.1 := by
  unfold forward
  split
  · rename_i n
    split
    · exact Framed.idle
    · exact Framed.idle
    · split
      · refine ⟨fun id => ?_, fun e held => ?_⟩
        · by_cases same : id = key
          · subst same
            exact .inr (.inr (.inr ⟨controls, n, rfl⟩))
          · exact .inl (setWatch_other _ _ _ same)
        · rw [List.mem_singleton.mp held]
          exact controls
      · exact Framed.idle
  · refine ⟨fun _ => .inl rfl, fun e held => ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp held
    exact controls
  · exact Framed.idle

/-- A request of an attach's or a table's conversation, framed, of a call that is `session/detach`
of the attach or the table when it detaches and is a control of it when it does not. -/
theorem converse_framed (ctx : Option (Option Id)) (m : Method) (s : State) (key : Id)
    (detach : Bool) (control : Except String Control)
    (ends : detach = true → m = .«session/detach» none (some key))
    (controls : detach = false → m.control? = some key) :
    Framed ctx m s (converse s ctx key detach control).1
      (converse s ctx key detach control).2.1 := by
  have ends' : detach = true → m.ends? = some key := fun detaching => by
    have same := ends detaching
    subst same
    rfl
  unfold converse
  cases control with
  | error why => exact Framed.idle
  | ok control =>
    dsimp only
    cases held : s.watching key with
    | none => exact Framed.idle
    | some w =>
      cases w with
      | attaching =>
        dsimp only
        split
        · rename_i detaching
          refine dropped_framed ctx m s key _ (ends' detaching) fun e sent => ?_
          rw [List.mem_singleton.mp sent]
          exact .inr ⟨ends detaching, .inl ⟨_, _, held⟩⟩
        · exact Framed.idle
      | tabling =>
        dsimp only
        split
        · rename_i detaching
          refine dropped_framed ctx m s key _ (ends' detaching) fun e sent => ?_
          rw [List.mem_singleton.mp sent]
          exact .inr ⟨ends detaching, .inr ⟨_, _, held⟩⟩
        · exact Framed.idle
      | stream _ _ link
      | table _ _ _ _ _ link =>
        dsimp only [Watch.converses, Watch.link?]
        split
        · rename_i detaching
          refine dropped_framed ctx m s key _ (ends' detaching) fun e sent => ?_
          obtain ⟨n, answer, rfl, within⟩ := settle_awaits link e sent
          exact ⟨key, _, link, held, rfl, within, ends' detaching⟩
        · rename_i staying
          simp only [Bool.not_eq_true] at staying
          split
          · exact Framed.idle
          · exact forward_framed ctx m s key _ link control (controls staying)
      | _ => exact Framed.idle

/-- A call of a method `methods` lists, performed as its command line's request, framed. -/
theorem performs_framed (ctx : Option (Option Id)) (limit : Nat) (m : Method) (s : State)
    (call : Call) (called : m.call? = some call) (req : Api.Request) (bytes : List UInt8)
    (host : Option String) (ready : ∃ version, s.stage = .ready version) :
    Framed ctx m s (performs s ctx limit call.method req bytes host).1
      (performs s ctx limit call.method req bytes host).2.1 := by
  unfold performs
  split
  · rename_i subscribing
    split
    · rename_i id
      split
      · split
        · exact
            ⟨fun _ => .inl rfl, fun e held => by
              rw [List.mem_singleton.mp held]; trivial⟩
        · exact Framed.idle
      · rename_i other
        split
        · refine
            ⟨fun id' => ?_, fun e held => by
              rw [List.mem_singleton.mp held]; trivial⟩
          by_cases same : id' = id
          · subst same
            refine .inr (.inl ⟨rfl, ready, call, called, ?_⟩)
            have spoken :
              call.method = "sessions/subscribe" ∨
                call.method = "session/screen" ∨
                call.method = "session/history" ∨
                call.method = "session/attach" ∨ call.method = "session/table" := by
              simpa [subscribes, or_assoc] using subscribing
            rcases spoken with h | h | h | h | h
            · exact absurd h other
            · simp [h]
            · simp [h]
            · simp [h]
            · simp [h]
          · left
            change (s.watches ++ [(id, _)]).lookup id' = s.watches.lookup id'
            rw [lookup_append_one, ite_eq_right same]
            cases s.watches.lookup id' <;> rfl
        · exact Framed.idle
    · exact Framed.idle
  · split
    · exact
        ⟨fun _ => .inl rfl, fun e held => by
          rw [List.mem_singleton.mp held]; trivial⟩
    · exact Framed.idle

/-- A ready connection's call, framed. -/
theorem readyCall_framed (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method)
    (ready : ∃ version, s.stage = .ready version) :
    Framed ctx m s (readyCall ctx limit s m).1 (readyCall ctx limit s m).2.1 := by
  unfold readyCall
  split
  all_goals
    first
    | exact unsubscribe_framed ctx _ s _ rfl
    | exact converse_framed ctx _ s _ false _ (fun h => by cases h) fun _ => rfl
    | exact converse_framed ctx _ s _ true _ (fun _ => rfl) fun h => by cases h
    | exact Framed.idle
    | skip
  split
  · rename_i call called
    split
    · exact performs_framed ctx limit _ s call called _ _ _ ready
    · exact Framed.idle
  · exact Framed.idle

/-- **A call, framed.** -/
theorem handleCall_framed (ctx : Option (Option Id)) (limit : Nat) (s : State) (m : Method) :
    Framed ctx m s (handleCall ctx limit s m).1 (handleCall ctx limit s m).2.1 := by
  unfold handleCall
  split
  · exact Framed.idle
  · exact Framed.idle
  · split
    · exact readyCall_framed ctx limit s _ ⟨_, ‹_›⟩
    · exact Framed.idle

/-- What a call owns at a state it owns at one that held every watch the state holds. -/
theorem CallOwns.back {s s' : State} {m : Method} {e : Effect}
    (shrinks : ∀ id w, s'.watching id = some w → s.watching id = some w) (owns : CallOwns s' m e) :
    CallOwns s m e := by
  cases e with
  | answer id r =>
    rcases owns with ⟨same, w, hw, un⟩ | ⟨same, held⟩
    · exact .inl ⟨same, w, shrinks id w hw, un⟩
    · rcases held with ⟨readOnly, host, hw⟩ | ⟨readOnly, host, hw⟩
      · exact .inr ⟨same, .inl ⟨readOnly, host, shrinks id _ hw⟩⟩
      · exact .inr ⟨same, .inr ⟨readOnly, host, shrinks id _ hw⟩⟩
  | reply n r =>
    obtain ⟨id, w, link, held, linked, within, ends⟩ := owns
    exact ⟨id, w, link, shrinks id w held, linked, within, ends⟩
  | _ => exact owns

/-- **A batch's calls, framed**: every watch is as it was, or held no more after a call that ends
it, and each effect is one a call owns at the state before them. -/
theorem handleCalls_batch (limit : Nat) :
    ∀ (s : State) (ms : List Method),
      (∀ id,
          (handleCalls none limit s ms).1.watching id = s.watching id ∨
            (handleCalls none limit s ms).1.watching id = none ∧ ∃ m ∈ ms, m.ends? = some id) ∧
        ∀ e ∈ (handleCalls none limit s ms).2.1, ∃ m ∈ ms, CallOwns s m e
  | s, [] => ⟨fun _ => .inl rfl, fun _ held => by cases held⟩
  | s, m :: ms => by
    have first := handleCall_framed none limit s m
    obtain ⟨kept, owns⟩ := handleCalls_batch limit (handleCall none limit s m).1 ms
    have dropped :
      ∀ id,
        (handleCall none limit s m).1.watching id = s.watching id ∨
          m.ends? = some id ∧ (handleCall none limit s m).1.watching id = none := by
      intro id
      rcases first.kept id with same | ⟨alone, -⟩ | gone | ⟨-, n, alone⟩
      · exact .inl same
      · cases alone
      · exact .inr gone
      · cases alone
    have shrinks :
      ∀ id w, (handleCall none limit s m).1.watching id = some w → s.watching id = some w := by
      intro id w held
      rcases dropped id with same | ⟨-, gone⟩
      · rw [← same]
        exact held
      · rw [gone] at held
        cases held
    refine ⟨fun id => ?_, fun e held => ?_⟩
    · show
        (handleCalls none limit (handleCall none limit s m).1 ms).1.watching id = _ ∨
          (handleCalls none limit (handleCall none limit s m).1 ms).1.watching id = none ∧ _
      rcases kept id with same | ⟨gone, m', within, ends⟩
      · rw [same]
        rcases dropped id with same' | ⟨ends, gone⟩
        · exact .inl same'
        · exact .inr ⟨gone, m, List.mem_cons_self, ends⟩
      · exact .inr ⟨gone, m', List.mem_cons_of_mem _ within, ends⟩
    · change
        e ∈
          (handleCall none limit s m).2.1 ++
            (handleCalls none limit (handleCall none limit s m).1 ms).2.1 at held
      rcases List.mem_append.mp held with here | later
      · exact ⟨m, List.mem_cons_self, first.owns e here⟩
      · obtain ⟨m', within, owned⟩ := owns e later
        exact ⟨m', List.mem_cons_of_mem _ within, CallOwns.back shrinks owned⟩

/-- **A line's calls, framed**: every watch is as it was, but those the line names, and each
effect is one a call of the line owns at the state before it. -/
theorem calls_frame (s : State) (read : Except ExactJSON.ReadError Value) (limit : Nat) :
    (∀ id,
        (handleCalls (single read) limit s (Calls Method.reader read)).1.watching id =
            s.watching id ∨
          Event.Names Method.reader id (.received read)) ∧
      ∀ e ∈ (handleCalls (single read) limit s (Calls Method.reader read)).2.1,
        ∃ m ∈ Calls Method.reader read, CallOwns s m e := by
  cases hs : single read with
  | none =>
    obtain ⟨kept, owns⟩ := handleCalls_batch limit s (Calls Method.reader read)
    refine ⟨fun id => ?_, owns⟩
    rcases kept id with same | ⟨-, m, within, ends⟩
    · exact .inl same
    · exact .inr (.inr ⟨m, within, .inl ends⟩)
  | some asked =>
    obtain ⟨v, method, params, rfl, request⟩ := single_some hs
    have calls := Calls_request Method.reader request
    cases hm : Method.reader.fromValue? (.tableOf [(method, params)]) with
    | error e =>
      rw [hm] at calls
      rw [calls]
      exact ⟨fun _ => .inl rfl, fun _ held => by cases held⟩
    | ok m =>
      rw [hm] at calls
      have within : m ∈ Calls Method.reader (.ok v) := by
        rw [calls]
        exact List.mem_singleton_self m
      rw [calls]
      have framed := handleCall_framed (some asked) limit s m
      refine ⟨fun id => ?_, fun e held => ?_⟩
      · rw [handleCalls_one]
        rcases framed.kept id with same | opens | ⟨ends, -⟩ | ⟨controls, -⟩
        · exact .inl same
        · rw [← hs] at opens
          obtain ⟨v', method', params', version, -, same, request', named⟩ :=
            opens_request within opens
          refine .inr (.inl ⟨v', params', same, ?_⟩)
          simp only [watchMethods, List.mem_cons, List.not_mem_nil, or_false] at named
          rcases named with rfl | rfl | rfl | rfl
          · exact .inl request'
          · exact .inr (.inl request')
          · exact .inr (.inr (.inl request'))
          · exact .inr (.inr (.inr request'))
        · exact .inr (.inr ⟨m, within, .inl ends⟩)
        · exact .inr (.inr ⟨m, within, .inr controls⟩)
      · change e ∈ (handleCall (some asked) limit s m).2.1 ++ [] at held
        rw [List.append_nil] at held
        exact ⟨m, List.mem_singleton_self m, framed.owns e held⟩

/-- A quiet effect of a line that a call of the line owns is one the line owns. -/
theorem line_owns (s : State) (read : Except ExactJSON.ReadError Value) (e : Effect)
    (told latest : Option (List Record)) (quiet : Quiet (single read) s e)
    (owned : ∃ m ∈ Calls Method.reader read, CallOwns s m e) :
    Event.Owns Method.reader told latest s.watching (.received read) e := by
  obtain ⟨m, within, owns⟩ := owned
  cases e with
  | respond r => exact .inl ⟨read, rfl⟩
  | answer id r =>
    rcases owns with ⟨rfl, w, hw, un⟩ | ⟨rfl, kind⟩
    · exact .inr (.inl ⟨read, rfl, .inl ⟨within, w, hw, un⟩⟩)
    · exact .inr (.inl ⟨read, rfl, .inr ⟨within, kind⟩⟩)
  | notify method params => exact quiet.elim
  | perform asker method request input client =>
    cases asker with
    | call t => exact ⟨read, rfl⟩
    | stream id =>
      obtain ⟨-, alone⟩ := quiet
      obtain ⟨v, method', params, rfl, request'⟩ := single_some alone
      exact ⟨v, method', params, rfl, request'⟩
  | forward id asker messages => exact ⟨read, rfl, m, within, owns⟩
  | reply n r =>
    obtain ⟨id, w, link, held, linked, within', ends⟩ := owns
    exact ⟨id, w, link, held, linked, within', .inl ⟨read, rfl, m, within, ends⟩⟩

/-- A line's handling holds the watches its calls leave, and writes what they write and its
response. -/
theorem handleLine_parts (s : State) (read : Except ExactJSON.ReadError Value) :
    (handleLine s read).1.watches =
        (handleCalls (single read) (s.nextTicket + maxAsks) s
            (Calls Method.reader read)).1.watches ∧
      ∀ e ∈ (handleLine s read).2,
        e ∈ (handleCalls (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)).2.1 ∨
          ∃ r, e = .respond r := by
  unfold handleLine
  dsimp only
  split
  · exact ⟨rfl, fun e held => .inl held⟩
  · split
    · exact ⟨rfl, fun e held => .inl held⟩
    · refine ⟨rfl, fun e held => ?_⟩
      rcases List.mem_append.mp held with held | held
      · exact .inl held
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp held
        exact .inr ⟨r, rfl⟩

/-- **A line keeps every watch but those it names, and writes only effects it owns.** -/
theorem line_frame (s : State) (read : Except ExactJSON.ReadError Value) :
    WatchesKept Method.reader State.watching step s (.received read) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.received read) := by
  unfold WatchesKept EffectsNamed
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · rw [hstep]
    refine ⟨fun id => .inl ?_, fun e held => ?_⟩
    · show (greet s asked m).1.watches.lookup id = s.watches.lookup id
      rw [(greet_keeps s asked m).2]
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp held
      exact .inl ⟨read, rfl⟩
  · rw [hstep]
    obtain ⟨watches, written⟩ := handleLine_parts s read
    obtain ⟨kept, owns⟩ := calls_frame s read (s.nextTicket + maxAsks)
    have facts :=
      handleCalls_handled (single read) (s.nextTicket + maxAsks) s (Calls Method.reader read)
    refine ⟨fun id => ?_, fun e held => ?_⟩
    · show (handleLine s read).1.watches.lookup id = s.watches.lookup id ∨ _
      rw [watches]
      exact kept id
    · rcases written e held with called | ⟨r, rfl⟩
      · exact line_owns s read e _ _ (facts.quiet e called) (owns e called)
      · exact .inl ⟨read, rfl⟩

/-! ## Every other event's frame -/

/-- A watch's look holds every other watch as it was. -/
theorem watched_other (s : State) (id : Id) (screen : Screen) (left : Log Line) {key : Id}
    (other : key ≠ id) : (watched s id screen left).1.watching key = s.watching key := by
  unfold watched
  split <;> simp only [queueTurn_watching, setWatch_watching, other, ↓reduceIte]

/-- A table's look holds every other watch as it was. -/
theorem tabled_other (s : State) (id : Id) (look : Table.Look) {key : Id} (other : key ≠ id) :
    (tabled s id look).1.watching key = s.watching key := by
  unfold tabled
  split <;> simp only [queueTurn_watching, setWatch_watching, other, ↓reduceIte]

/-- A free writer's update of a watch holds every other watch as it was. -/
theorem flushed_other (s : State) (id : Id) {key : Id} (other : key ≠ id) :
    (flushed s id).1.watching key = s.watching key := by
  unfold flushed
  split
  all_goals
    first
    | rfl
    | split <;> simp only [dropTurn_watching, setWatch_watching, other, ↓reduceIte]

/-- A watch's end holds every other watch as it was. -/
theorem unwatched_other (s : State) (id : Id) (found : Api.Found) (said : Log String) {key : Id}
    (other : key ≠ id) : (unwatched s id found said).1.watching key = s.watching key := by
  unfold unwatched
  split <;> simp only [dropWatch_watching, other, ↓reduceIte]

/-- What an attach client writes of an attach's session holds every other watch as it was. -/
theorem readAttach_other (s : State) (id : Id) (bytes : List UInt8) {key : Id} (other : key ≠ id) :
    (readAttach s id bytes).1.watching key = s.watching key := by
  unfold readAttach
  split <;> simp only [queueTurn_watching, setWatch_watching, other, ↓reduceIte]

/-- A parting holds every other watch as it was. -/
theorem parted_other (s : State) (id : Id) (last : Option Table.Look) {key : Id}
    (other : key ≠ id) : (parted s id last).1.watching key = s.watching key := by
  unfold parted
  split
  · split <;> simp only [queueTurn_watching, setWatch_watching, other, ↓reduceIte]
  · split <;> simp only [queueTurn_watching, setWatch_watching, other, ↓reduceIte]
  all_goals simp only [setWatch_watching, other, ↓reduceIte]

/-- A session's answer holds every other watch as it was. -/
theorem replied_other (s : State) (id asker : Id) (answer : Except ExactJSON.RPC.Error Value)
    {key : Id} (other : key ≠ id) :
    (replied s id asker answer).1.watching key = s.watching key := by
  unfold replied
  split
  · split
    · simp only [setWatch_watching, other, ↓reduceIte]
    · rfl
  · rfl

/-- A notification of a method other than `sessions/changed` and `serve/pending`, naming an open
watch, at its flush or its end, is owned. -/
theorem owns_notify_open {told latest : Option (List Record)} {watching : Id → Option Watch}
    {ev : Event} {method : String} {params : Value} {id : Id} {w : Watch}
    (other : method ≠ "sessions/changed") (unpending : method ≠ "serve/pending")
    (names : member? "subscription" params = some id.value)
    (heard : ev = .flush id ∨ ∃ found said, ev = .unwatched id found said)
    (held : watching id = some w) (opened : w.Open) :
    Event.Owns Method.reader told latest watching ev (.notify method params) :=
  ⟨fun same => absurd same other, fun same => absurd same unpending, fun _ _ =>
    ⟨id, names, heard, w, held, opened⟩⟩

/-- The input's end, framed: it keeps every watch and writes nothing. -/
theorem ended_frame (s : State) :
    WatchesKept Method.reader State.watching step s .ended ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s .ended := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun _ => .inl rfl, fun e held => ?_⟩
  simp only [step] at held
  cases held

/-- A request's answer, framed: it keeps every watch and writes responses, or the answer to a
subscription's request. -/
theorem answered_frame (s : State) (asker : Asker) (found : Api.Found) (shows : Shows) :
    WatchesKept Method.reader State.watching step s (.answered asker found shows) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.answered asker found shows) := by
  unfold WatchesKept EffectsNamed
  cases asker with
  | call t =>
    refine ⟨fun id => .inl ?_, fun e held => ?_⟩
    · simp only [step]
      split <;> rfl
    · obtain ⟨r, rfl, -⟩ := call_effects s t found shows e held
      exact .inr ⟨t, found, shows, rfl⟩
  | stream id =>
    refine ⟨fun key => .inl ?_, fun e held => ?_⟩
    · simp only [step]
      split
      · split <;> rfl
      · rfl
    · simp only [step] at held
      split at held
      · split at held
        · rw [List.mem_singleton.mp held]
          exact .inl ⟨found, shows, rfl⟩
        · cases held
      · cases held

/-- A listing's opening, framed: it keeps every watch and writes nothing. -/
theorem opened_frame (s : State) (id : Id) (rows : List Record) :
    WatchesKept Method.reader State.watching step s (.opened id rows) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.opened id rows) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => .inl ?_, fun e held => ?_⟩
  · simp only [step]
    split
    · split <;> rfl
    · rfl
  · simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held

/-- A later listing, framed: it keeps every watch and writes nothing. -/
theorem sampled_frame (s : State) (rows : List Record) :
    WatchesKept Method.reader State.watching step s (.sampled rows) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s (.sampled rows) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => .inl ?_, fun e held => ?_⟩
  · simp only [step]
    split
    · split <;> rfl
    · rfl
  · simp only [step] at held
    split at held
    · split at held <;> cases held
    · cases held

/-- The writer's being free, framed: it keeps every watch and writes at most `sessions/changed`,
once it told records and holds the latest. -/
theorem writable_frame (s : State) :
    WatchesKept Method.reader State.watching step s .writable ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s .writable := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => .inl ?_, fun e held => ?_⟩
  · simp only [step]
    split <;> rfl
  · simp only [step] at held
    split at held
    · next version id told latest hp hs ht hl =>
        split at held
        · cases held
        · rw [List.mem_singleton.mp held]
          refine
            ⟨fun _ => ⟨rfl, ?_, ?_⟩, fun same => absurd same (by decide), fun other =>
              absurd rfl other⟩
          · show s.told.isSome = true
            rw [ht]
            rfl
          · show s.latest.isSome = true
            rw [hl]
            rfl
    · cases held

/-- A watch's look, framed: it keeps every other watch and writes at most the answer to the watch's
request. -/
theorem watched_frame (s : State) (id : Id) (screen : Screen) (left : Log Line) :
    WatchesKept Method.reader State.watching step s (.watched id screen left) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.watched id screen left) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (watched_other s id screen left (Ne.symm same))
  · change e ∈ (watched s id screen left).2 at held
    unfold watched at held
    split at held
    all_goals
      first
      | (cases held; done)
      | ( rename_i hw
          rw [List.mem_singleton.mp held]
          exact .inr (.inr (.inl ⟨_, _, rfl, _, hw⟩)))

/-- A table's look, framed: it keeps every other watch and writes at most the answer to the
table's request. -/
theorem tabled_frame (s : State) (id : Id) (look : Table.Look) :
    WatchesKept Method.reader State.watching step s (.tabled id look) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.tabled id look) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (tabled_other s id look (Ne.symm same))
  · change e ∈ (tabled s id look).2 at held
    unfold tabled at held
    split at held
    all_goals
      first
      | (cases held; done)
      | ( rename_i hw
          rw [List.mem_singleton.mp held]
          exact .inr (.inr (.inr (.inl ⟨_, rfl, _, _, hw⟩))))

/-- A free writer's update of a watch, framed: it keeps every other watch and writes at most the
watch's update, which names it. -/
theorem flush_frame (s : State) (id : Id) :
    WatchesKept Method.reader State.watching step s (.flush id) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s (.flush id) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (flushed_other s id (Ne.symm same))
  · change e ∈ (flushed s id).2 at held
    unfold flushed at held
    split at held
    all_goals
      first
      | (cases held; done)
      | ( rename_i hw
          split at held
          · cases held
          · rw [List.mem_singleton.mp held]
            refine owns_notify_open (by decide) (by decide) ?_ (.inl rfl) hw trivial
            first
            | exact screen_update_names _ _ _
            | exact log_update_names _ _ _
            | exact output_update_names _ _ _
            | exact table_update_names _ _ _)

/-- A watch's end, framed: it keeps every other watch and writes the answer to the watch's
request, the answers of the controls its link awaits, or its last update, which names it. -/
theorem unwatched_frame (s : State) (id : Id) (found : Api.Found) (said : Log String) :
    WatchesKept Method.reader State.watching step s (.unwatched id found said) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.unwatched id found said) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (unwatched_other s id found said (Ne.symm same))
  · change e ∈ (unwatched s id found said).2 at held
    unfold unwatched at held
    split at held
    all_goals
      first
      | (cases held; done)
      | ( rename_i hw
          rw [List.mem_singleton.mp held]
          exact .inr (.inr (.inr (.inr (.inl ⟨⟨_, _, rfl⟩, _, hw, trivial⟩)))))
      | ( rename_i hw
          rw [List.mem_singleton.mp held]
          refine owns_notify_open (by decide) (by decide) ?_ (.inr ⟨_, _, rfl⟩) hw trivial
          first
          | exact screen_update_names _ _ _
          | exact log_update_names _ _ _)
      | ( rename_i hw
          rcases List.mem_append.mp held with settled | sent
          · obtain ⟨n, answer, rfl, within⟩ := settle_awaits _ e settled
            exact ⟨id, _, _, hw, rfl, within, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
          · rw [List.mem_singleton.mp sent]
            refine owns_notify_open (by decide) (by decide) ?_ (.inr ⟨_, _, rfl⟩) hw trivial
            first
            | exact table_update_names _ _ _
            | exact output_update_names _ _ _)

/-- What an attach client writes of an attach's session, framed: it keeps every other watch and
writes at most the answer to the attach's request. -/
theorem read_frame (s : State) (id : Id) (bytes : List UInt8) :
    WatchesKept Method.reader State.watching step s (.read id bytes) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.read id bytes) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (readAttach_other s id bytes (Ne.symm same))
  · change e ∈ (readAttach s id bytes).2 at held
    unfold readAttach at held
    split at held
    · rename_i hw
      rw [List.mem_singleton.mp held]
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨bytes, rfl, _, _, hw⟩)))))
    · cases held
    · cases held

/-- A parting, framed: it keeps every other watch and writes at most the answer to a table's
request and the answers of the controls its link awaits. -/
theorem parted_frame (s : State) (id : Id) (last : Option Table.Look) :
    WatchesKept Method.reader State.watching step s (.parted id last) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.parted id last) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (parted_other s id last (Ne.symm same))
  · change e ∈ (parted s id last).2 at held
    unfold parted at held
    split at held
    · rename_i hw
      split at held
      · rw [List.mem_singleton.mp held]
        exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, _, _, hw⟩)))))
      · cases held
    · rename_i hw
      split at held
      all_goals
        obtain ⟨n, answer, rfl, within⟩ := settle_awaits _ e held
        exact ⟨id, _, _, hw, rfl, within, .inr (.inl ⟨_, rfl⟩)⟩
    · cases held
    · rename_i hw
      obtain ⟨n, answer, rfl, within⟩ := settle_awaits _ e held
      exact ⟨id, _, _, hw, rfl, within, .inr (.inl ⟨_, rfl⟩)⟩
    · cases held

/-- A session's answer, framed: it keeps every other watch and writes at most the answer of the
control it answers, one the watch's link awaits. -/
theorem replied_frame (s : State) (id asker : Id) (answer : Except ExactJSON.RPC.Error Value) :
    WatchesKept Method.reader State.watching step s (.replied id asker answer) ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s
        (.replied id asker answer) := by
  unfold WatchesKept EffectsNamed
  refine ⟨fun key => ?_, fun e held => ?_⟩
  · by_cases same : id = key
    · exact .inr same
    · exact .inl (replied_other s id asker answer (Ne.symm same))
  · change e ∈ (replied s id asker answer).2 at held
    unfold replied at held
    split at held
    · rename_i w _ hw
      split at held
      · rename_i link linked
        obtain ⟨heard, rfl, within⟩ := hear_replies _ asker _ link.awaiting e held
        exact ⟨id, w, link, hw, linked, within, .inr (.inr (.inr ⟨_, rfl⟩))⟩
      · cases held
    · cases held

/-- What a clock's tick does: it keeps every watch, and writes at most that the connection still
works on its requests, which only a tick owns. -/
theorem ticked_frame (s : State) :
    WatchesKept Method.reader State.watching step s .ticked ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s .ticked := by
  refine ⟨fun id => .inl (by rw [step_ticked_state]), fun e held => ?_⟩
  obtain rfl := step_ticked_mem held
  show
    Event.Owns Method.reader (State.told s) (State.latest s) (State.watching s) .ticked
      (.notify "serve/pending" (.tableOf []))
  exact ⟨fun same => absurd same (by decide), fun _ => rfl, fun _ unpending => absurd rfl unpending⟩

/-- **linger's connection keeps every watch but those an event names, and writes only effects the
event owns**, at every state. -/
theorem frame_step (s : State) (ev : Event) :
    WatchesKept Method.reader State.watching step s ev ∧
      EffectsNamed Method.reader State.told State.latest State.watching step s ev := by
  cases ev with
  | received read => exact line_frame s read
  | ended => exact ended_frame s
  | answered asker found shows => exact answered_frame s asker found shows
  | opened id rows => exact opened_frame s id rows
  | sampled rows => exact sampled_frame s rows
  | writable => exact writable_frame s
  | watched id screen left => exact watched_frame s id screen left
  | tabled id look => exact tabled_frame s id look
  | flush id => exact flush_frame s id
  | unwatched id found said => exact unwatched_frame s id found said
  | read id bytes => exact read_frame s id bytes
  | parted id last => exact parted_frame s id last
  | replied id asker answer => exact replied_frame s id asker answer
  | ticked => exact ticked_frame s

/-- **linger's connection meets the watches' and the effects' frame** at every state it holds. -/
theorem frame_reached :
    Reached State.init step fun s =>
      ∀ ev,
        WatchesKept Method.reader State.watching step s ev ∧
          EffectsNamed Method.reader State.told State.latest State.watching step s ev :=
  fun _ ev => frame_step _ ev

end Linger.App.Serve
