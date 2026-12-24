module

public import Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Table
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Subscriptions.Tables

/-! # `serve`'s writer takes updates in their turn

Every state linger's connection reaches keeps its turns (`queue_reached`, `Queue`): they are
distinct, each of a ready connection's open subscription or open watch, and every update that may
be due has its turn. So at every state it reaches, each update due has its turn, the writer's
taking the first leaves the others in their order, and every other event keeps some of the turns,
in their order, and queues behind them only turns it did not hold (`updates_in_turn_holds`). From
that alone, at any connection that takes updates in their turn, an update that stays due is sent
within `maxWatches + 1` of the writer's turns (`UpdatesInTurn.wait_bounded`). The kills'
connections each break one of these: one queues no turn, one takes a watch's, the sessions table's
or the newest turn first, one gives each turn twice, one gives the sessions table a turn at every
state a subscription is open, and one a watch it does not hold. -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)

/-! ## Each event keeps the turns -/

/-- Turns kept are kept by a watch's look. -/
theorem Queue.watched {s : State} (q : Queue s) (id : Id) (screen : Screen) (left : Log Line) :
    Queue (Serve.watched s id screen left).1 := by
  unfold Serve.watched
  split
  all_goals
    first
    | exact q
    | (rename_i ph held; exact q.look ⟨_, ph⟩ held (by trivial))

/-- Turns kept are kept by a table's look. -/
theorem Queue.tabled {s : State} (q : Queue s) (id : Id) (look : Table.Look) :
    Queue (Serve.tabled s id look).1 := by
  unfold Serve.tabled
  split
  all_goals
    first
    | exact q
    | (rename_i ph held; exact q.look ⟨_, ph⟩ held (by trivial))

/-- Turns kept are kept by the writer's flush of a watch. -/
theorem Queue.flushed {s : State} (q : Queue s) (id : Id) : Queue (Serve.flushed s id).1 := by
  unfold Serve.flushed
  split
  · rename_i _ held
    exact
      q.flush held
        (by
          intro o; exact o rfl)
  · rename_i _ held
    exact
      q.flush held
        (by
          intro o; exact o ⟨rfl, rfl⟩)
  · rename_i _ held
    exact
      q.flush held
        (by
          intro o; exact o rfl)
  · rename_i _ held
    split
    · rename_i same
      simp only [Table.Grid.held_eq, decide_eq_true_eq, Bool.and_eq_true] at same
      exact
        q.taken held
          (by
            intro o; exact o same)
    · exact
        q.flush held
          (by
            intro o; exact o ⟨rfl, rfl⟩)
  · exact q

/-- Turns kept are kept by a watch's end. -/
theorem Queue.unwatched {s : State} (q : Queue s) (id : Id) (found : Api.Found)
    (said : Log String) : Queue (Serve.unwatched s id found said).1 := by
  unfold Serve.unwatched
  split <;>
    first
    | exact q.dropWatch id
    | exact q

/-- Turns kept are kept by a read of an attach's connection, at a ready connection that holds the
attach. -/
theorem Queue.streamed {s : State} (q : Queue s) {id : Id} {w : Watch Session.Wire.Decoder}
    (ready : ∃ v, s.stage = .ready v) (held : s.watching id = some w) (readOnly : Bool)
    (link : Link) (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    Queue (Serve.streamed s id readOnly link dec pending bytes said).1 := by
  unfold Serve.streamed
  dsimp only
  split
  · exact q.dropWatch id
  · split
    · exact q.dropWatch id
    · exact q.look ready held (by trivial)

/-- Turns kept are kept by a read of an attach's or a table's connection. -/
theorem Queue.readAttach {s : State} (q : Queue s) (id : Id) (bytes : List UInt8)
    (said : Log String) : Queue (Serve.readAttach s id bytes said).1 := by
  unfold Serve.readAttach
  split
  · rename_i ph held
    exact q.streamed ⟨_, ph⟩ held _ _ _ _ _ _
  · rename_i ph held
    exact q.streamed ⟨_, ph⟩ held _ _ _ _ _ _
  · rename_i _ held
    exact
      q.set held
        (by
          intro o; exact False.elim o)
        (by
          intro o; exact o)
  · rename_i _ held
    split
    · exact
        q.set held
          (by
            intro o; exact o)
          (by
            intro _; trivial)
    · exact
        q.set held
          (by
            intro o; exact o)
          (by
            intro _; trivial)
  · exact q

/-- Turns kept are kept by a parting of an attach's or a table's connection. -/
theorem Queue.parted {s : State} (q : Queue s) (id : Id) (last : Option Table.Look) :
    Queue (Serve.parted s id last).1 := by
  unfold Serve.parted
  split
  · rename_i ph held
    split
    · exact q.look ⟨_, ph⟩ held (by trivial)
    · exact
        q.set held
          (by
            intro o; exact False.elim o)
          (by
            intro o; exact o)
  · rename_i ph held
    split <;> exact q.look ⟨_, ph⟩ held (by trivial)
  · rename_i _ held
    exact
      q.set held
        (by
          intro o; exact False.elim o)
        (by
          intro o; exact o)
  · rename_i _ held
    exact
      q.set held
        (by
          intro o; exact o)
        (by
          intro _; trivial)
  · exact q

/-- Turns kept are kept by a host's answer on a bridge. -/
theorem Queue.replied {s : State} (q : Queue s) (id : Id)
    (answer : Except ExactJSON.RPC.Error ExactJSON.Value) :
    Queue (Serve.replied s id answer).1 := by
  unfold Serve.replied
  split
  · rename_i _ held
    split
    · exact q.withLink _ held
    · exact q
  · exact q

/-- **Turns kept are kept by every event.** -/
theorem Queue.step {s : State} (q : Queue s) (ev : Event) : Queue (Serve.step s ev).1 := by
  cases ev with
  | received read => exact (received_turned s read).2 q
  | ended => exact q
  | ticked =>
    rw [step_ticked_state]
    exact q
  | answered asker found shows =>
    cases asker <;> simp only [Serve.step] <;> split <;> (try split) <;>
      exact q.of rfl rfl (fun _ h => h) rfl rfl rfl
  | opened id records =>
    simp only [Serve.step]
    split
    · split
      · exact q.opened records
      · exact q
    · exact q
  | sampled records =>
    simp only [Serve.step]
    split
    · rename_i ph
      split
      · rename_i guard
        exact q.sampled records ⟨_, ph⟩ guard.1 guard.2
      · exact q
    · exact q
  | writable =>
    simp only [Serve.step]
    split
    · rename_i now
      exact q.toldLatest now
    · exact q
  | watched id screen left => exact q.watched id screen left
  | tabled id look => exact q.tabled id look
  | flush id => exact q.flushed id
  | unwatched id found said => exact q.unwatched id found said
  | read id bytes said => exact q.readAttach id bytes said
  | parted id last => exact q.parted id last
  | replied id answer => exact q.replied id answer

/-- **Every state linger's connection reaches keeps its turns.** -/
theorem queue_reached : Reached State.init step Queue := by
  intro evs
  suffices kept : ∀ s, Queue s → Queue (evs.foldl (fun s ev => (step s ev).1) s) from
    kept State.init Queue.init
  induction evs with
  | nil => exact fun _ q => q
  | cons ev rest ih => exact fun s q => ih _ (q.step ev)

/-! ## What the writer finds due -/

/-- When the writer sends records, the connection is ready, its subscription open, and it holds the
records last told and the latest. -/
theorem writable_sends {s : State} (sends : (step s .writable).2 ≠ []) :
    ∃ v id was now,
      s.stage = .ready v ∧
        s.open? = some id ∧ s.toldRecords = some was ∧ s.latestRecords = some now := by
  simp only [step] at sends
  split at sends
  · rename_i v id was now ph sub told latest
    exact ⟨v, id, was, now, ph, sub, told, latest⟩
  · exact absurd rfl sends

/-- When the writer's flush of a watch sends something, the connection holds the watch, and the
watch owes its subscriber an update. -/
theorem flush_sends {s : State} {id : Id} (sends : (step s (.flush id)).2 ≠ []) :
    ∃ w, s.watching id = some w ∧ w.Owes := by
  simp only [step, Serve.flushed] at sends
  split at sends
  · rename_i _ held
    exact
      ⟨_, held, by
        intro same; exact sends (by simp [same])⟩
  · rename_i _ held
    exact
      ⟨_, held, by
        intro same; exact sends (by simp [same])⟩
  · rename_i _ held
    exact
      ⟨_, held, by
        intro same; exact sends (by simp [same])⟩
  · rename_i _ held
    exact
      ⟨_, held, by
        intro same; exact sends (by simp [same, Table.Grid.held_eq])⟩
  · exact absurd rfl sends

/-! ## The writer's turn -/

/-- Turns less the first, when they are distinct, are the others. -/
theorem drop_first {t : Turn} {rest : List Turn} (nodup : (t :: rest).Nodup) :
    (t :: rest).filter (· != t) = rest := by
  have fresh := (List.nodup_cons.mp nodup).1
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [List.filter_eq_self]
  intro u mem
  have other : u ≠ t := fun same =>
    fresh
      (by
        rw [← same]; exact mem)
  simpa using other

/-- The writer's telling the records takes the sessions table's turn and leaves the others. -/
theorem writable_queue {s : State} {v : String} {id : Id} {was now : List Record}
    (ph : s.stage = .ready v) (sub : s.open? = some id) (told : s.toldRecords = some was)
    (latest : s.latestRecords = some now) :
    (step s .writable).1.queue = s.queue.filter (· != .table) := by
  simp only [step, State.phase, State.subscription, State.told, State.latest, ph, sub, told, latest]

/-- The writer's flush of an open watch of a ready connection takes the watch's turn and leaves the
others. -/
theorem flushed_queue {s : State} {v : String} {id : Id} {w : Watch Session.Wire.Decoder}
    (ph : s.stage = .ready v) (held : s.watching id = some w) (opened : w.Open) :
    (Serve.flushed s id).1.queue = s.queue.filter (· != .watch id) := by
  unfold Serve.flushed
  rw [show s.phase = .ready v from ph, held]
  cases w <;>
    first
    | rfl
    | (dsimp only; split <;> rfl)
    | exact False.elim opened

/-! ## What other events add -/

/-- **Turns that grow from `old` to `new`**: some of `old`, in their order, then turns `old` did not
hold. -/
def Grows (old new : List Turn) : Prop :=
  ∃ kept added, kept.Sublist old ∧ new = kept ++ added ∧ ∀ t ∈ added, t ∉ old

/-- Turns as they were grow. -/
theorem Grows.refl (ts : List Turn) : Grows ts ts := ⟨ts, [], List.Sublist.refl _, by simp, by simp⟩

/-- Some of the turns, in their order, grow from them. -/
theorem Grows.sublist {old new : List Turn} (sub : new.Sublist old) : Grows old new :=
  ⟨new, [], sub, by simp, by simp⟩

/-- Turns with one queued grow from them. -/
theorem Grows.enqueue (ts : List Turn) (t : Turn) : Grows ts (enqueue ts t) := by
  rcases enqueue_cases ts t with same | ⟨fresh, more⟩
  · rw [same]
    exact Grows.refl ts
  · refine ⟨ts, [t], List.Sublist.refl _, more, fun u mem => ?_⟩
    rw [List.mem_singleton] at mem
    rw [mem]
    exact fresh

/-- A read of an attach's connection grows the turns. -/
theorem grows_streamed (s : State) (id : Id) (readOnly : Bool) (link : Link)
    (dec : Session.Wire.Decoder) (pending bytes : List UInt8) (said : Log String) :
    Grows s.queue (Serve.streamed s id readOnly link dec pending bytes said).1.queue := by
  unfold Serve.streamed
  dsimp only
  split
  · exact Grows.sublist List.filter_sublist
  · split
    · exact Grows.sublist List.filter_sublist
    · exact Grows.enqueue _ _

/-- **Every event but the writer's grows the turns.** -/
theorem grows_step (s : State) (ev : Event) (other : ev.writer = false) :
    Grows s.queue (step s ev).1.queue := by
  cases ev with
  | received read => exact Grows.sublist (received_turned s read).1
  | ended => exact Grows.refl _
  | ticked =>
    rw [step_ticked_state]
    exact Grows.refl _
  | answered asker found shows =>
    cases asker <;> simp only [step] <;> split <;> (try split) <;> exact Grows.refl _
  | opened id records =>
    simp only [step]
    split
    · split <;> exact Grows.refl _
    · exact Grows.refl _
  | sampled records =>
    simp only [step]
    split
    · split
      · exact Grows.enqueue _ _
      · exact Grows.refl _
    · exact Grows.refl _
  | writable => exact absurd other (by decide)
  | watched id screen
    left =>
    show Grows s.queue (Serve.watched s id screen left).1.queue
    unfold Serve.watched
    split <;>
      first
      | exact Grows.enqueue _ _
      | exact Grows.refl _
  | tabled id look =>
    show Grows s.queue (Serve.tabled s id look).1.queue
    unfold Serve.tabled
    split <;>
      first
      | exact Grows.enqueue _ _
      | exact Grows.refl _
  | flush id => exact absurd other (by simp [Event.writer])
  | unwatched id found
    said =>
    show Grows s.queue (Serve.unwatched s id found said).1.queue
    unfold Serve.unwatched
    split <;>
      first
      | exact Grows.sublist List.filter_sublist
      | exact Grows.refl _
  | read id bytes said =>
    show Grows s.queue (Serve.readAttach s id bytes said).1.queue
    unfold Serve.readAttach
    split
    · exact grows_streamed _ _ _ _ _ _ _ _
    · exact grows_streamed _ _ _ _ _ _ _ _
    · exact Grows.refl _
    · split <;> exact Grows.refl _
    · exact Grows.refl _
  | parted id last =>
    show Grows s.queue (Serve.parted s id last).1.queue
    unfold Serve.parted
    split
    · split
      · exact Grows.enqueue _ _
      · exact Grows.refl _
    · split <;> exact Grows.enqueue _ _
    all_goals
      first
      | exact Grows.enqueue _ _
      | exact Grows.refl _
  | replied id answer =>
    show Grows s.queue (Serve.replied s id answer).1.queue
    unfold Serve.replied
    split
    · split <;> exact Grows.refl _
    · exact Grows.refl _

/-! ## linger's connection takes updates in their turn -/

/-- The turns of a connection that keeps its turns and holds at most `maxWatches` watches are at
most `maxWatches + 1`: the sessions table's and one for each watch. -/
theorem turns_length {s : State} (q : Queue s) (keyed : Keyed s) :
    s.queue.length ≤ maxWatches + 1 := by
  have sub : s.queue ⊆ .table :: s.watches.map (fun p => Turn.watch p.1) := by
    intro t mem
    cases t with
    | table => exact List.mem_cons_self
    | watch key =>
      obtain ⟨-, w, held, -⟩ := q.watch key mem
      have some : (s.watches.lookup key).isSome := Option.isSome_iff_exists.mpr ⟨w, held⟩
      obtain ⟨p, at_, same⟩ := List.lookup_isSome_iff.mp some
      exact
        List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨p, at_, congrArg Turn.watch (beq_iff_eq.mp same).symm⟩)
  have bound := q.nodup.length_le_of_subset sub
  simp only [List.length_cons, List.length_map] at bound
  have := keyed.2
  omega

/-- **A connection that keeps its turns and holds at most `maxWatches` watches takes updates in
their turn**, at its state. -/
theorem turns_hold (s : State) (q : Queue s) (keyed : Keyed s) :
    (impl.turns s).Nodup ∧
      (impl.turns s).length ≤ maxWatches + 1 ∧
      (∀ t ∈ impl.turns s,
        (t = .table ∧ (impl.subscription s).isSome) ∨
          ∃ id, t = .watch id ∧ (impl.watching s id).isSome) ∧
      (∀ t, t.Due impl s → t ∈ impl.turns s) ∧
      (∀ t rest, impl.turns s = t :: rest → impl.turns (impl.step s t.event).1 = rest) ∧
      ∀ ev,
        ev.writer = false →
          ∃ kept added,
            kept.Sublist (impl.turns s) ∧
              impl.turns (impl.step s ev).1 = kept ++ added ∧ ∀ t ∈ added, t ∉ impl.turns s := by
  refine
    ⟨q.nodup, turns_length q keyed, fun t mem => ?_, fun t due => ?_, fun t rest first => ?_,
      fun ev other => grows_step s ev other⟩
  · cases t with
    | table => exact .inl ⟨rfl, (q.table mem).2.1⟩
    | watch id =>
      obtain ⟨-, w, held, -⟩ := q.watch id mem
      exact .inr ⟨id, rfl, Option.isSome_iff_exists.mpr ⟨w, held⟩⟩
  · cases t with
    | table =>
      obtain ⟨sends, ne⟩ := due
      obtain ⟨v, id, was, now, -, sub, told, latest⟩ := writable_sends sends
      refine q.told id was now sub told latest fun same => ne ?_
      show s.toldRecords = s.latestRecords
      rw [told, latest, same]
    | watch id =>
      obtain ⟨w, held, owes⟩ := flush_sends due
      exact q.owed id w held owes
  · have nodup : (t :: rest).Nodup := by
      have := q.nodup
      change (impl.turns s).Nodup at this
      rwa [first] at this
    have mem : t ∈ s.queue := by
      change t ∈ impl.turns s
      rw [first]
      exact List.mem_cons_self
    cases t with
    | table =>
      obtain ⟨⟨v, ph⟩, sub, told, latest⟩ := q.table mem
      obtain ⟨id, sub⟩ := Option.isSome_iff_exists.mp sub
      obtain ⟨was, told⟩ := Option.isSome_iff_exists.mp told
      obtain ⟨now, latest⟩ := Option.isSome_iff_exists.mp latest
      show (step s .writable).1.queue = rest
      rw [writable_queue ph sub told latest]
      change (impl.turns s).filter (· != .table) = rest
      rw [first]
      exact drop_first nodup
    | watch id =>
      obtain ⟨⟨v, ph⟩, w, held, opened⟩ := q.watch id mem
      show (Serve.flushed s id).1.queue = rest
      rw [flushed_queue ph held opened]
      change (impl.turns s).filter (· != .watch id) = rest
      rw [first]
      exact drop_first nodup

/-- **linger's connection takes updates in their turn.** -/
theorem updates_in_turn_holds : UpdatesInTurn impl := fun evs =>
  turns_hold (reach State.init step evs) (queue_reached evs) (keyed_reached evs)

/-! ## How long an update waits -/

/-- How many of the turns `ts` are ahead of `t`: those before the first that is `t`. -/
def aheadOf (t : Turn) : List Turn → Nat
  | [] => 0
  | u :: us => if u = t then 0 else aheadOf t us + 1

/-- Behind another turn, one more turn is ahead of `t`. -/
theorem aheadOf_cons_ne {t u : Turn} {us : List Turn} (ne : u ≠ t) :
    aheadOf t (u :: us) = aheadOf t us + 1 := by simp [aheadOf, ne]

/-- Behind `t` itself, no turn is ahead of it. -/
theorem aheadOf_cons_self (t : Turn) (us : List Turn) : aheadOf t (t :: us) = 0 := by simp [aheadOf]

/-- Fewer turns are ahead of one the turns hold than they hold. -/
theorem aheadOf_lt {t : Turn} : ∀ {ts : List Turn}, t ∈ ts → aheadOf t ts < ts.length
  | [], mem => absurd mem List.not_mem_nil
  | u :: us, mem => by
    by_cases same : u = t
    · rw [same, aheadOf_cons_self]
      simp
    · have rest : t ∈ us := (List.mem_cons.mp mem).resolve_left fun h => same h.symm
      have := aheadOf_lt rest
      rw [aheadOf_cons_ne same, List.length_cons]
      omega

/-- Turns added after `t` put none ahead of it. -/
theorem aheadOf_append {t : Turn} :
    ∀ {kept : List Turn} (added : List Turn), t ∈ kept → aheadOf t (kept ++ added) = aheadOf t kept
  | [], _, mem => absurd mem List.not_mem_nil
  | u :: us, added, mem => by
    by_cases same : u = t
    · rw [same, List.cons_append, aheadOf_cons_self, aheadOf_cons_self]
    · have rest : t ∈ us := (List.mem_cons.mp mem).resolve_left fun h => same h.symm
      rw [List.cons_append, aheadOf_cons_ne same, aheadOf_cons_ne same, aheadOf_append added rest]

/-- Some of distinct turns, in their order, put no more turns ahead of one they hold. -/
theorem aheadOf_sublist {t : Turn} {kept ts : List Turn} (sub : kept.Sublist ts) :
    ts.Nodup → t ∈ kept → aheadOf t kept ≤ aheadOf t ts := by
  induction sub with
  | slnil => exact fun _ mem => absurd mem List.not_mem_nil
  | cons a sub ih =>
    intro nodup mem
    have nd := List.nodup_cons.mp nodup
    have ne : a ≠ t := fun same =>
      nd.1
        (by
          rw [same]; exact sub.subset mem)
    rw [aheadOf_cons_ne ne]
    exact Nat.le_succ_of_le (ih nd.2 mem)
  | cons_cons a _ ih =>
    intro nodup mem
    by_cases same : a = t
    · rw [same, aheadOf_cons_self, aheadOf_cons_self]
      exact Nat.le_refl 0
    · have nd := List.nodup_cons.mp nodup
      have rest := (List.mem_cons.mp mem).resolve_left fun h => same h.symm
      rw [aheadOf_cons_ne same, aheadOf_cons_ne same]
      exact Nat.succ_le_succ (ih nd.2 rest)

/-- The state a run and one more event reach is the one that event leaves. -/
theorem reach_append_one {σ : Type} (init : σ) (next : σ → Event → σ × List Effect)
    (evs : List Event) (ev : Event) :
    reach init next (evs ++ [ev]) = (next (reach init next evs) ev).1 :=
  reach_append init next evs [ev]

/-- **An update that stays due is sent within `maxWatches + 1` of the writer's turns**, at every
connection that takes updates in their turn: from any state it reaches, through events before each
of which the update is due and at each of the writer's the writer takes the first turn, another
(`Turn.Waits`), the writer takes at most `maxWatches` turns, so that the next it takes is the
update's, unless its watch ends or the update stops being due. -/
theorem UpdatesInTurn.wait_bounded {W : Session.Wire.Codec} {M : Machine W} (h : UpdatesInTurn M)
    (t : Turn) (pre evs : List Event) (waits : t.Waits M (reach M.init M.step pre) evs) :
    (evs.filter Event.writer).length ≤ maxWatches := by
  have ahead :
    ∀ (later start : List Event),
      t.Waits M (reach M.init M.step start) later →
        t ∈ M.turns (reach M.init M.step start) →
        (later.filter Event.writer).length ≤ aheadOf t (M.turns (reach M.init M.step start)) := by
    intro later
    induction later with
    | nil => exact fun _ _ _ => Nat.zero_le _
    | cons ev rest ih =>
      intro start waits mem
      obtain ⟨nodup, -, -, -, head, other⟩ := h start
      have next := reach_append_one M.init M.step start ev
      cases writer : ev.writer with
      | false =>
        rw [List.filter_cons_of_neg (p := Event.writer) (a := ev) (by simp [writer])]
        cases rest with
        | nil => exact Nat.zero_le _
        | cons ev' rest' =>
          obtain ⟨kept, added, sub, turns, fresh⟩ := other ev writer
          have waits' : t.Waits M (reach M.init M.step (start ++ [ev])) (ev' :: rest') := by
            rw [next]
            exact waits.2.2
          have mem' := (h (start ++ [ev])).2.2.2.1 t waits'.1
          have bound := ih (start ++ [ev]) waits' mem'
          rw [next, turns] at mem' bound
          have kept_mem : t ∈ kept := by
            rcases List.mem_append.mp mem' with k | a
            · exact k
            · exact absurd mem (fresh t a)
          rw [aheadOf_append added kept_mem] at bound
          exact Nat.le_trans bound (aheadOf_sublist sub nodup kept_mem)
      | true =>
        obtain ⟨first, others, turns, ne, taken⟩ := waits.2.1 writer
        rw [List.filter_cons_of_pos (p := Event.writer) (a := ev) writer, List.length_cons, turns,
          aheadOf_cons_ne ne]
        cases rest with
        | nil => exact Nat.succ_le_succ (Nat.zero_le _)
        | cons ev'
          rest' =>
          have waits' : t.Waits M (reach M.init M.step (start ++ [ev])) (ev' :: rest') := by
            rw [next]
            exact waits.2.2
          have mem' := (h (start ++ [ev])).2.2.2.1 t waits'.1
          have bound := ih (start ++ [ev]) waits' mem'
          rw [next, taken, head first others turns] at bound
          exact Nat.succ_le_succ bound
  cases evs with
  | nil => exact Nat.zero_le _
  | cons ev evs =>
    have mem := (h pre).2.2.2.1 t waits.1
    exact
      Nat.le_trans (ahead _ pre waits mem)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (aheadOf_lt mem) (h pre).2.1))

/-! ## The kills -/

/-- `session/screen` of the session `b`, as the request 3. -/
def screen3Line : Event :=
  .received (.ok (request (.integer 3) "session/screen" (.tableOf [("name", .string "b")])))

/-- `session/screen` of the session `b` reads as its call. -/
theorem screen3_read :
    Method.reader.fromValue? (.tableOf [("session/screen", .tableOf [("name", .string "b")])]) =
      .ok (.«session/screen» "b") := Method.reader_json (.«session/screen» "b")

/-- The run that opens a screen watch, 2, shows it blank and asks for another, 3. -/
def asked3Run : List Event :=
  cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}, screen3Line]

/-- **A screen watch 2, shown blank, and another, 3, asked for**: 2's first look queued its turn. -/
theorem reach_asked3 :
    reach State.init step asked3Run =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .screen blankScreen blankScreen), (.integer 3, .asked false)],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      asked3Run =
        (cleanHandshake ++ [screenLine, .watched (.integer 2) blankScreen {}]) ++ [screen3Line]
      from rfl,
    reach_append, reach_shown]
  show (step _ screen3Line).1 = _
  unfold screen3Line
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) screen3_read rfl protocolVersion rfl
      (by rfl)]
  rfl

/-- The run that opens the sessions table, then asks for a screen watch, 3. -/
def opened3Run : List Event :=
  cleanHandshake ++ [subscribeLine, .opened (.integer 2) [], screen3Line]

/-- **The sessions table open, having told no records, and a screen watch 3 asked for.** -/
theorem reach_opened3 :
    reach State.init step opened3Run =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
         listing := [.integer 2], toldRecords := some [], latestRecords := some [],
         watches := [(.integer 3, .asked false)] } :
        StateRec) := by
  rw [show
      opened3Run = (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) ++ [screen3Line]
      from rfl,
    reach_append, reach_opened]
  show (step _ screen3Line).1 = _
  unfold screen3Line
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) screen3_read rfl protocolVersion rfl
      (by rfl)]
  rfl

/-- The run that opens the sessions table, then a screen watch, 3, shown blank. -/
def subscribed3Run : List Event := opened3Run ++ [.watched (.integer 3) blankScreen {}]

/-- **The sessions table open, having told no records, and a screen watch 3, shown blank**: 3's
first look queued its turn. -/
theorem reach_subscribed3 :
    reach State.init step subscribed3Run =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
         listing := [.integer 2], toldRecords := some [], latestRecords := some [],
         watches := [(.integer 3, .screen blankScreen blankScreen)],
         queue := [.watch (.integer 3)] } :
        StateRec) := by
  rw [subscribed3Run, reach_append, reach_opened3]
  simp [reach, step, watched, State.phase, State.watching, State.setWatch, State.queueTurn, enqueue]

/-- Turns that grow from `[a]` do not put another turn ahead of `a`. -/
theorem not_grows_ahead {a b : Turn} (ne : b ≠ a) : ¬Grows [a] [b, a] := by
  rintro ⟨kept, added, sub, turns, fresh⟩
  cases kept with
  | nil =>
    rw [List.nil_append] at turns
    rw [← turns] at fresh
    exact fresh a (by simp) (List.mem_singleton_self a)
  | cons x rest =>
    rw [List.cons_append, List.cons.injEq] at turns
    have mem : x ∈ [a] := sub.subset List.mem_cons_self
    rw [List.mem_singleton] at mem
    exact ne (turns.1.trans mem)

/-- A connection that takes updates in their turn puts no turn ahead of one it holds alone, at an
event other than the writer's. -/
theorem UpdatesInTurn.not_ahead {W : Session.Wire.Codec} {M : Machine W} (h : UpdatesInTurn M)
    (evs : List Event) (ev : Event) (other : ev.writer = false) {a b : Turn} (ne : b ≠ a)
    (before : M.turns (reach M.init M.step evs) = [a])
    (after : M.turns (M.step (reach M.init M.step evs) ev).1 = [b, a]) : False := by
  obtain ⟨kept, added, sub, turns, fresh⟩ := (h evs).2.2.2.2.2 ev other
  rw [before] at sub fresh
  rw [after] at turns
  exact not_grows_ahead ne ⟨kept, added, sub, turns, fresh⟩

/-- The run that opens a table, whose first look found `blankGrid`. -/
def tabledRun : List Event :=
  cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }]

/-- **A writer that finds no update due** leaves a table's first frame without its turn. -/
theorem UpdatesInTurn.rejects_unqueued : ¬UpdatesInTurn (Machine.unqueued impl) := by
  intro h
  have sends : (step (reach State.init step tabledRun) (.flush (.integer 2))).2 ≠ [] := by
    rw [tabledRun, reach_tabled]
    simp [step, flushed, State.phase, State.watching, Table.Grid.held]
  exact List.not_mem_nil ((h tabledRun).2.2.2.1 (.watch (.integer 2)) sends)

/-- **A writer that takes watch 3's update before every other** puts 3's first turn ahead of 2's,
which came first. -/
theorem UpdatesInTurn.rejects_favouring : ¬UpdatesInTurn (Machine.favouring (.integer 3) impl) :=
  fun h =>
  h.not_ahead (a := .watch (.integer 2)) (b := .watch (.integer 3)) asked3Run
    (.watched (.integer 3) blankScreen {}) rfl (by decide)
    (by
      show foremost (.watch (.integer 3)) (reach State.init step asked3Run).queue = _
      rw [reach_asked3]
      decide)
    (by
      show
        foremost (.watch (.integer 3))
            (step (reach State.init step asked3Run)
                (.watched (.integer 3) blankScreen {})).1.queue =
          _
      rw [reach_asked3]
      decide)

/-- **A writer that takes the sessions table's update before any watch's** puts the table's turn
ahead of a watch's that came first. -/
theorem UpdatesInTurn.rejects_tableFirst : ¬UpdatesInTurn (Machine.tableFirst impl) := fun h =>
  h.not_ahead (a := .watch (.integer 3)) (b := .table) subscribed3Run (.sampled []) rfl (by decide)
    (by
      show foremost .table (reach State.init step subscribed3Run).queue = _
      rw [reach_subscribed3]
      decide)
    (by
      show foremost .table (step (reach State.init step subscribed3Run) (.sampled [])).1.queue = _
      rw [reach_subscribed3]
      decide)

/-- **A writer that takes the update that came last first** puts 3's first turn ahead of 2's. -/
theorem UpdatesInTurn.rejects_newestFirst : ¬UpdatesInTurn (Machine.newestFirst impl) := fun h =>
  h.not_ahead (a := .watch (.integer 2)) (b := .watch (.integer 3)) asked3Run
    (.watched (.integer 3) blankScreen {}) rfl (by decide)
    (by
      show (reach State.init step asked3Run).queue.reverse = _
      rw [reach_asked3]
      decide)
    (by
      show
        (step (reach State.init step asked3Run)
              (.watched (.integer 3) blankScreen {})).1.queue.reverse =
          _
      rw [reach_asked3]
      decide)

/-- **A connection that gives each update two turns** holds a table's first turn twice. -/
theorem UpdatesInTurn.rejects_repeated : ¬UpdatesInTurn (Machine.repeated impl) := by
  intro h
  have nodup :
    ((reach State.init step tabledRun).queue ++ (reach State.init step tabledRun).queue).Nodup :=
    (h tabledRun).1
  rw [tabledRun, reach_tabled] at nodup
  exact absurd nodup (by decide)

/-- The run that opens the sessions table, having told no records. -/
def openedRun : List Event := cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]

/-- **A writer that takes the sessions table's update at every turn while a subscription is open**
keeps its turn when it took it, having told the records. -/
theorem UpdatesInTurn.rejects_alwaysTable : ¬UpdatesInTurn (Machine.alwaysTable impl) := by
  intro h
  have head :
    (Machine.alwaysTable impl).turns (reach State.init step openedRun : State) = [.table] →
      (Machine.alwaysTable impl).turns (step (reach State.init step openedRun) .writable).1 = [] :=
    (h openedRun).2.2.2.2.1 .table []
  rw [openedRun, reach_opened] at head
  exact absurd (head (by decide)) (by decide)

/-- **A writer that takes the update of a watch the connection does not hold** holds its turn at
the first state. -/
theorem UpdatesInTurn.rejects_ghost : ¬UpdatesInTurn (Machine.ghost (.integer 0) impl) := by
  intro h
  rcases (h []).2.2.1 (.watch (.integer 0)) (List.mem_singleton_self _) with ⟨same, -⟩ |
    ⟨id, same, held⟩
  · cases same
  · cases same
    exact absurd held (by decide)

end Linger.App.Serve
