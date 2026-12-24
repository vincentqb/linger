module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
public import Linger.App.CoreSpec.JsonRpc
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Machine
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Count
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Request.Counts
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches
import Linger.App.CoreCode.Json
import Linger.App.CoreCode.Cli
import Terminal.CoreCode.Mediation

/-! # The lines in flight

What a connection waits on is the tickets its lines wait on, `State.lines`, and the listings its
subscriptions wait on, `State.listings`. A line adds the tickets of the requests it performs, the
latest, and the listings of the subscriptions it opens; the answer of a ticket takes it from its
line, dropping the line once it waits on none, and the answer of a listing takes it from the
listings; every other event keeps both. At every state a connection holds, no line waits on no
ticket and no ticket is waited on twice (`Waiting`), so a run that hears each line while it waits on
fewer than `maxInFlight` waits on fewer than `maxInFlight + maxAsks` (`lines_bounded_holds`). A
line's responses are the same whatever events come between it and its answers, so long as none
answers one of its tickets (`responds_amid`). -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)

/-! ## A line's answer -/

/-- A line waits for the request performed under `t` exactly when `t` is among its tickets. -/
theorem holds_iff (t : Nat) (p : Pending) :
    p.holds t = true ↔ t ∈ p.slots.filterMap Slot.ticket? := by
  obtain ⟨read, slots⟩ := p
  simp only [Pending.holds, List.any_eq_true, List.mem_filterMap]
  constructor
  · rintro ⟨slot, held, hit⟩
    refine ⟨slot, held, ?_⟩
    cases slot <;> simp_all [Slot.ticket?]
  · rintro ⟨slot, held, hit⟩
    refine ⟨slot, held, ?_⟩
    cases slot <;> simp_all [Slot.ticket?]

/-- The answer of a ticket no line waits for changes no line and writes nothing. -/
theorem answerLine_absent (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ pending : List Pending,
      (∀ p ∈ pending, p.holds t = false) → answerLine t found shows pending = (pending, [])
  | [], _ => rfl
  | p :: rest, absent => by
    have here : p.holds t = false := absent p (List.mem_cons.mpr (.inl rfl))
    have more :=
      answerLine_absent t found shows rest fun q held => absent q (List.mem_cons.mpr (.inr held))
    simp only [answerLine, here, Bool.false_eq_true, ↓reduceIte, more]

/-- The answer of a ticket the lines before `rest` do not wait for is its answer of `rest`, after
them. -/
theorem answerLine_append (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ before rest : List Pending,
      (∀ q ∈ before, q.holds t = false) →
        answerLine t found shows (before ++ rest) =
          (before ++ (answerLine t found shows rest).1, (answerLine t found shows rest).2)
  | [], rest, _ => rfl
  | q :: before, rest, absent => by
    have here : q.holds t = false := absent q (List.mem_cons.mpr (.inl rfl))
    have more :=
      answerLine_append t found shows before rest fun q' held =>
        absent q' (List.mem_cons.mpr (.inr held))
    simp only [List.cons_append, answerLine, here, Bool.false_eq_true, ↓reduceIte, more]

/-- The answer of a ticket a line does not wait for keeps the line, between the lines before and
after it. -/
theorem answerLine_keeps (t : Nat) (found : Api.Found) (shows : Shows) (p : Pending)
    (other : p.holds t = false) :
    ∀ before after : List Pending,
      ∃ before' after', (answerLine t found shows (before ++ p :: after)).1 = before' ++ p :: after'
  | [], after => by
    refine ⟨[], (answerLine t found shows after).1, ?_⟩
    simp only [List.nil_append, answerLine, other, Bool.false_eq_true, ↓reduceIte]
  | q :: before, after => by
    obtain ⟨before', after', same⟩ := answerLine_keeps t found shows p other before after
    by_cases held : q.holds t = true
    · by_cases waits : (q.slots.map (Slot.fill t found shows)).any Slot.waits = true
      · refine ⟨{ q with slots := q.slots.map (Slot.fill t found shows) } :: before, after, ?_⟩
        simp only [List.cons_append, answerLine, held, waits, ↓reduceIte]
      · refine ⟨before, after, ?_⟩
        simp only [List.cons_append, answerLine, held, waits, Bool.false_eq_true, ↓reduceIte]
    · refine ⟨q :: before', after', ?_⟩
      simp only [Bool.not_eq_true] at held
      simp only [List.cons_append, answerLine, held, Bool.false_eq_true, ↓reduceIte, same]

/-- A line that waits on a ticket is kept by dropping the lines left empty. -/
theorem filter_keep {l : List Nat} (ls : List (List Nat)) (hl : l ≠ []) :
    (l :: ls).filter (· ≠ []) = l :: ls.filter (· ≠ []) :=
  List.filter_cons_of_pos (by simpa using hl)

/-- A line left empty is dropped. -/
theorem filter_drop {l : List Nat} (ls : List (List Nat)) (hl : l = []) :
    (l :: ls).filter (· ≠ []) = ls.filter (· ≠ []) := List.filter_cons_of_neg (by simp [hl])

/-- Lines that do not wait on `t`, none of them empty, are kept whole by taking `t` from each and
dropping those left empty. -/
theorem erase_absent (t : Nat) :
    ∀ ls : List (List Nat),
      (∀ l ∈ ls, l ≠ []) → (∀ l ∈ ls, t ∉ l) → (ls.map (·.erase t)).filter (· ≠ []) = ls
  | [], _, _ => rfl
  | l :: ls, nonempty, absent => by
    have hl : l ≠ [] := nonempty l (List.mem_cons.mpr (.inl rfl))
    have ht : t ∉ l := absent l (List.mem_cons.mpr (.inl rfl))
    rw [List.map_cons, List.erase_of_not_mem ht, filter_keep _ hl,
      erase_absent t ls (fun l' h => nonempty l' (List.mem_cons.mpr (.inr h)))
        (fun l' h => absent l' (List.mem_cons.mpr (.inr h)))]

/-- Taking a ticket from lines and dropping those left empty leaves a part of their tickets. -/
theorem erased_sublist (t : Nat) :
    ∀ ls : List (List Nat), (((ls.map (·.erase t)).filter (· ≠ [])).flatten).Sublist ls.flatten
  | [] => List.Sublist.slnil
  | l :: ls => by
    have ih := erased_sublist t ls
    rw [List.map_cons, List.filter_cons]
    split
    · rw [List.flatten_cons, List.flatten_cons]
      exact List.erase_sublist.append ih
    · rw [List.flatten_cons]
      exact ih.trans (List.sublist_append_right _ _)

/-- **The answer of a ticket takes it from the lines**, of lines none of which waits on no ticket
and no two of which wait on one ticket: the line that waits on it waits on it no more, and is
dropped once it waits on no ticket. -/
theorem answerLine_lines (t : Nat) (found : Api.Found) (shows : Shows) :
    ∀ pending : List Pending,
      (∀ p ∈ pending, p.slots.filterMap Slot.ticket? ≠ []) →
        (pending.map (·.slots.filterMap Slot.ticket?)).flatten.Nodup →
        (answerLine t found shows pending).1.map (·.slots.filterMap Slot.ticket?) =
          ((pending.map (·.slots.filterMap Slot.ticket?)).map (·.erase t)).filter (· ≠ [])
  | [], _, _ => rfl
  | p :: rest, nonempty, nodup => by
    rw [List.map_cons, List.flatten_cons] at nodup
    have pn : (p.slots.filterMap Slot.ticket?).Nodup := (List.nodup_append.mp nodup).1
    have restNodup : (rest.map (·.slots.filterMap Slot.ticket?)).flatten.Nodup :=
      (List.nodup_append.mp nodup).2.1
    have restNonempty : ∀ q ∈ rest, q.slots.filterMap Slot.ticket? ≠ [] := fun q held =>
      nonempty q (List.mem_cons.mpr (.inr held))
    have here : p.slots.filterMap Slot.ticket? ≠ [] := nonempty p (List.mem_cons.mpr (.inl rfl))
    have ih := answerLine_lines t found shows rest restNonempty restNodup
    by_cases held : p.holds t = true
    · have mem : t ∈ p.slots.filterMap Slot.ticket? := (holds_iff t p).mp held
      have absent : ∀ l ∈ rest.map (·.slots.filterMap Slot.ticket?), t ∉ l := by
        intro l lmem tl
        exact (List.nodup_append.mp nodup).2.2 t mem t (List.mem_flatten.mpr ⟨l, lmem, tl⟩) rfl
      have restNonempty' : ∀ l ∈ rest.map (·.slots.filterMap Slot.ticket?), l ≠ [] := by
        intro l lmem
        obtain ⟨q, qmem, rfl⟩ := List.mem_map.mp lmem
        exact restNonempty q qmem
      have kept := erase_absent t _ restNonempty' absent
      have filled :
        ((p.slots.map (Slot.fill t found shows)).filterMap Slot.ticket?) =
          (p.slots.filterMap Slot.ticket?).erase t := by
        rw [fill_tickets, ← pn.erase_eq_filter]
      by_cases waits : (p.slots.map (Slot.fill t found shows)).any Slot.waits = true
      · have left : (p.slots.filterMap Slot.ticket?).erase t ≠ [] := by
          rw [← filled]
          exact (waits_tickets _).mp waits
        simp only [answerLine, held, waits, ↓reduceIte, List.map_cons]
        rw [filter_keep _ left, kept, filled]
      · have left : (p.slots.filterMap Slot.ticket?).erase t = [] := by
          rw [← filled]
          exact no_tickets _ (by simpa using waits)
        simp only [answerLine, held, waits, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        rw [filter_drop _ left, kept]
    · have notMem : t ∉ p.slots.filterMap Slot.ticket? := fun mem => held ((holds_iff t p).mpr mem)
      simp only [Bool.not_eq_true] at held
      simp only [answerLine, held, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [List.erase_of_not_mem notMem, filter_keep _ here, ih]

/-! ## A line heard -/

/-- The handshake's calls keep the lines that wait, the listings, the next ticket and a ready
connection's version. -/
theorem greet_kept (s : State) (asked : Option Id) (m : Method) :
    (greet s asked m).1.pending = s.pending ∧
      (greet s asked m).1.listing = s.listing ∧
      (greet s asked m).1.nextTicket = s.nextTicket ∧
      ∀ v, s.stage = .ready v → (greet s asked m).1.stage = .ready v := by
  rcases greet_cases s asked m with ⟨_, _, _, _, _, _, fresh, _, _, h⟩ | ⟨_, _, _, negotiated, h⟩ |
      ⟨_, h⟩ <;>
    rw [h]
  · exact
      ⟨rfl, rfl, rfl, fun v ready => by
        rw [fresh] at ready; cases ready⟩
  · exact
      ⟨rfl, rfl, rfl, fun v ready => by
        rw [negotiated] at ready; cases ready⟩
  · exact ⟨rfl, rfl, rfl, fun _ ready => ready⟩

/-- Responses perform no subscription's listing. -/
theorem subscribing_respond (l : List Value) : subscribing (l.map Effect.respond) = [] := by
  simp [subscribing]

/-- A line that holds its call alone holds at most one call. -/
theorem calls_single {read : Except ExactJSON.ReadError Value} {asked : Option Id}
    (h : single read = some asked) : (Calls Method.reader read).length ≤ 1 := by
  obtain ⟨v, method, params, rfl, hr⟩ := single_some h
  rw [Calls_request Method.reader hr]
  split <;> simp

/-- A line whose calls' slots hold a subscription's holds its call alone, so it waits on no
ticket. -/
theorem streams_tickets {read : Except ExactJSON.ReadError Value} {limit : Nat} {s s' : State}
    {effects : List Effect} {slots : List Slot}
    (facts : HandledAll (single read) limit (Calls Method.reader read) s s' effects slots)
    (st : slots.any Slot.streams = true) : slots.filterMap Slot.ticket? = [] := by
  have alone : ∃ id, single read = some (some id) := by
    rcases facts.streams st with ⟨id, method, request, input, client, held⟩ |
      ⟨key, asker, messages, held | held⟩
    · exact ⟨id, (facts.quiet _ held).2⟩
    · exact ⟨asker, (facts.quiet _ held).2⟩
    · exact ⟨asker, (facts.quiet _ held).2⟩
  obtain ⟨id, hid⟩ := alone
  have short : slots.length ≤ 1 := by
    rw [facts.length]
    exact calls_single hid
  rcases slots with _ | ⟨slot, _ | ⟨slot', rest⟩⟩
  · rfl
  · cases slot <;> simp_all [Slot.streams, Slot.ticket?]
  · simp at short

/-- The effects of calls that a line does not hold alone open no subscription's listing. -/
theorem subscribing_quiet {ctx : Option (Option Id)} {s : State}
    (lone : ∀ id, ctx ≠ some (some id)) :
    ∀ {effects : List Effect}, (∀ e ∈ effects, Quiet ctx s e) → subscribing effects = []
  | [], _ => rfl
  | e :: effects, quiet => by
    have rest := subscribing_quiet lone fun e' held => quiet e' (List.mem_cons.mpr (.inr held))
    have here := quiet e (List.mem_cons.mpr (.inl rfl))
    cases e with
    | perform asker method request input client =>
      cases asker with
      | call t => simp_all [subscribing]
      | stream id => exact absurd here.2 (lone id)
    | _ => simp_all [subscribing]

/-- The tickets and the listings effects perform are among the requests they perform. -/
theorem asks_performed :
    ∀ effects : List Effect,
      (tickets effects).length + (subscribing effects).length ≤ (performed effects).length
  | [] => Nat.le_refl _
  | e :: effects => by
    have ih := asks_performed effects
    cases e with
    | perform asker method request input client =>
      cases asker with
      | call
        t =>
        simp only [tickets, subscribing, performed, List.filterMap_cons, List.length_cons] at ih ⊢
        omega
      | stream
        id =>
        simp only [tickets, subscribing, performed, List.filterMap_cons, List.length_cons] at ih ⊢
        split <;> (try simp only [List.length_cons]) <;> omega
    | _ => simpa [tickets, subscribing, performed] using ih

/-- **A line performs at most `maxAsks` requests and listings.** -/
theorem received_asks_all (s : State) (read : Except ExactJSON.ReadError Value) :
    (tickets (step s (.received read)).2).length +
        (subscribing (step s (.received read)).2).length ≤
      maxAsks := by
  by_cases lone : ∃ id, single read = some (some id)
  · obtain ⟨id, hid⟩ := lone
    have counted := (count_step s (.received read)).2.1.length_le
    have calls : ((Event.received read).requests Method.reader Call.request?).length ≤ 1 := by
      simp only [Event.requests]
      exact Nat.le_trans (List.length_filterMap_le _ _) (calls_single hid)
    have := asks_performed (step s (.received read)).2
    simp only [maxAsks]
    omega
  · have lone' : ∀ id, single read ≠ some (some id) := fun id h => lone ⟨id, h⟩
    rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
    · rw [hstep, tickets_respond, subscribing_respond]
      simp [maxAsks]
    · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
      have quiet := subscribing_quiet lone' facts.quiet
      have asked := received_asks s read
      rw [hstep] at asked ⊢
      rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at asked ⊢
      · rw [quiet]
        simpa using asked
      · rw [quiet]
        simpa using asked
      · rw [subscribing_append, subscribing_respond, quiet]
        simpa using asked

/-- What a line does to the lines that wait and the listings, from `s` to `s'`, writing
`effects`. -/
structure LineHeard (s s' : State) (effects : List Effect) : Prop where
  /-- The line waits, the latest, on the tickets of the requests it performs, when it performs
  any. -/
  lines : State.lines s' = (if tickets effects = [] then [] else [tickets effects]) ++ State.lines s
  /-- The listings it performs follow those that waited. -/
  listing : s'.listing = s.listing ++ subscribing effects
  /-- Its tickets are the next ones, in turn. -/
  range : tickets effects = List.range' s.nextTicket (s'.nextTicket - s.nextTicket)
  /-- The next ticket only grows. -/
  grows : s.nextTicket ≤ s'.nextTicket
  /-- A ready connection stays ready in its version. -/
  stage : ∀ v, s.stage = .ready v → s'.stage = .ready v
  /-- A connection that is not ready after the line was not before, and the line performs
  nothing. -/
  unready :
    (∀ v, s'.stage ≠ .ready v) →
      (∀ v, s.stage ≠ .ready v) ∧ tickets effects = [] ∧ subscribing effects = []

/-- **What a line does to the lines that wait and the listings.** -/
theorem line_heard (s : State) (read : Except ExactJSON.ReadError Value) :
    LineHeard s (step s (.received read)).1 (step s (.received read)).2 := by
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · obtain ⟨pending, listing, next, stage⟩ := greet_kept s asked m
    rw [hstep]
    refine { lines := ?_, listing := ?_, range := ?_, grows := ?_, stage := stage, unready := ?_ }
    · simp only [tickets_respond, ↓reduceIte, List.nil_append, State.lines, pending]
    · rw [subscribing_respond, List.append_nil, listing]
    · rw [tickets_respond, next, Nat.sub_self, List.range'_zero]
    · exact Nat.le_of_eq next.symm
    · intro unready
      refine ⟨fun v ready => unready v (stage v ready), tickets_respond _, subscribing_respond _⟩
  · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
    have range : tickets effects = List.range' s.nextTicket (s'.nextTicket - s.nextTicket) := by
      rw [facts.tickets, facts.range]
    have stage : ∀ v, s.stage = .ready v → s'.stage = .ready v := fun v ready => by
      rw [facts.stage]
      exact ready
    have unready : (∀ v, s'.stage ≠ .ready v) → (∀ v, s.stage ≠ .ready v) ∧ effects = [] := fun h =>
      by
      have was : ∀ v, s.stage ≠ .ready v := fun v ready => h v (stage v ready)
      exact ⟨was, (facts.unready was).1⟩
    rw [hstep]
    rcases form with ⟨st, h⟩ | ⟨st, wt, h⟩ | ⟨st, wt, h⟩ <;> rw [h]
    · have empty : tickets effects = [] := by
        rw [facts.tickets]
        exact streams_tickets facts st
      refine
        { lines := ?_, listing := facts.listing, range := range, grows := facts.grows,
          stage := stage, unready := ?_ }
      · simp only [empty, ↓reduceIte, List.nil_append, State.lines, facts.pending]
      · intro h
        obtain ⟨was, quiet⟩ := unready h
        subst quiet
        exact ⟨was, rfl, rfl⟩
    · have waited : slots.filterMap Slot.ticket? ≠ [] := (waits_tickets slots).mp wt
      refine
        { lines := ?_, listing := facts.listing, range := range, grows := facts.grows,
          stage := stage, unready := ?_ }
      · simp only [State.lines, List.map_cons, facts.pending, facts.tickets, waited, ↓reduceIte,
          List.singleton_append]
      · intro h
        obtain ⟨was, quiet⟩ := unready h
        subst quiet
        exact ⟨was, rfl, rfl⟩
    · have empty : tickets effects = [] := by
        rw [facts.tickets]
        exact no_tickets slots wt
      refine
        { lines := ?_, listing := ?_, range := ?_, grows := facts.grows, stage := stage,
          unready := ?_ }
      · simp only [tickets_append, tickets_respond, List.append_nil, empty, ↓reduceIte,
          List.nil_append, State.lines, facts.pending]
      · rw [subscribing_append, subscribing_respond, List.append_nil, facts.listing]
      · rw [tickets_append, tickets_respond, List.append_nil]
        exact range
      · intro h
        obtain ⟨was, quiet⟩ := unready h
        subst quiet
        exact ⟨was, by simp [tickets_respond], by simp [subscribing_respond]⟩

/-! ## Every other event -/

/-- An event that is no line and no answer keeps the lines that wait, the listings, the next ticket
and the handshake. -/
theorem other_kept (s : State) (ev : Event) (notLine : ∀ read, ev ≠ .received read)
    (notAnswer : ∀ asker found shows, ev ≠ .answered asker found shows) :
    (step s ev).1.pending = s.pending ∧
      (step s ev).1.listing = s.listing ∧
      (step s ev).1.nextTicket = s.nextTicket ∧ (step s ev).1.stage = s.stage := by
  cases ev with
  | received read => exact absurd rfl (notLine read)
  | ended => exact ⟨rfl, rfl, rfl, rfl⟩
  | ticked =>
    rw [step_ticked_state]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | answered asker found shows => exact absurd rfl (notAnswer asker found shows)
  | opened id records =>
    simp only [step]
    split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | sampled records =>
    simp only [step]
    split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | writable =>
    simp only [step]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | watched id screen left =>
    obtain ⟨ws, qs, h⟩ := watched_eq s id screen left
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | tabled id grid =>
    obtain ⟨ws, qs, h⟩ := tabled_eq s id grid
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | flush id =>
    obtain ⟨ws, qs, h⟩ := flushed_eq s id
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | unwatched id found said =>
    obtain ⟨ws, qs, h⟩ := unwatched_eq s id found said
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | read id bytes said =>
    obtain ⟨ws, qs, h⟩ := readAttach_eq s id bytes said
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | parted id last =>
    obtain ⟨ws, qs, h⟩ := parted_eq s id last
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | replied id answer =>
    obtain ⟨ws, h⟩ := replied_eq s id answer
    simp only [step]
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- An event is a line, the answer of a ticket, the answer of a listing, or none of these. -/
theorem event_kind (ev : Event) :
    (∃ read, ev = .received read) ∨
      (∃ t found shows, ev = .answered (.call t) found shows) ∨
      (∃ id found shows, ev = .answered (.stream id) found shows) ∨
      ((∀ read, ev ≠ .received read) ∧ ∀ asker found shows, ev ≠ .answered asker found shows) := by
  cases ev with
  | received read => exact .inl ⟨read, rfl⟩
  | answered asker found shows =>
    cases asker with
    | call t => exact .inr (.inl ⟨t, found, shows, rfl⟩)
    | stream id => exact .inr (.inr (.inl ⟨id, found, shows, rfl⟩))
  | _ => exact .inr (.inr (.inr ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩))

/-- The answer of a ticket: a ready connection's answers the lines that wait, and any other's
changes nothing and writes nothing. -/
theorem answered_call_cases (s : State) (t : Nat) (found : Api.Found) (shows : Shows) :
    (∃ v,
        s.stage = .ready v ∧
          step s (.answered (.call t) found shows) =
            ({ s with pending := (answerLine t found shows s.pending).1 },
              (answerLine t found shows s.pending).2)) ∨
      ((∀ v, s.stage ≠ .ready v) ∧ step s (.answered (.call t) found shows) = (s, [])) := by
  cases hs : s.stage with
  | ready v => exact .inl ⟨v, rfl, by simp only [step, State.phase, hs]⟩
  | fresh => exact .inr ⟨fun _ h => (by cases h), by simp only [step, State.phase, hs]⟩
  | negotiated v => exact .inr ⟨fun _ h => (by cases h), by simp only [step, State.phase, hs]⟩

/-- The answer of a listing: a ready connection's answers the subscription that waits on it, and
any other's changes nothing and writes nothing. -/
theorem answered_stream_cases (s : State) (id : Id) (found : Api.Found) (shows : Shows) :
    (∃ v,
        s.stage = .ready v ∧
          step s (.answered (.stream id) found shows) =
            if id ∈ s.listing then
              ({ s with listing := s.listing.erase id }, [.answer id (result found shows)])
            else (s, [])) ∨
      ((∀ v, s.stage ≠ .ready v) ∧ step s (.answered (.stream id) found shows) = (s, [])) := by
  cases hs : s.stage with
  | ready v => exact .inl ⟨v, rfl, by simp only [step, State.phase, hs]⟩
  | fresh => exact .inr ⟨fun _ h => (by cases h), by simp only [step, State.phase, hs]⟩
  | negotiated v => exact .inr ⟨fun _ h => (by cases h), by simp only [step, State.phase, hs]⟩

/-! ## The lines that wait -/

/-- **What linger's connection waits on, at every state it holds**: each line waits on a ticket,
no ticket is waited on twice, each is below the next, and a connection that is not ready waits on
nothing. -/
structure Waiting (s : State) : Prop where
  /-- Each line waits on a ticket. -/
  nonempty : ∀ line ∈ State.lines s, line ≠ []
  /-- No ticket is waited on twice. -/
  nodup : (State.lines s).flatten.Nodup
  /-- Each ticket waited on is below the next. -/
  below : ∀ t ∈ (State.lines s).flatten, t < s.nextTicket
  /-- A connection that is not ready waits on nothing. -/
  unready : (∀ v, s.stage ≠ .ready v) → State.lines s = [] ∧ s.listing = []

/-- A connection before any message waits on nothing. -/
theorem Waiting.init : Waiting State.init where
  nonempty _ h := by simp [State.lines, State.init] at h
  nodup := by simp [State.lines, State.init]
  below _ h := by simp [State.lines, State.init] at h
  unready _ := ⟨rfl, rfl⟩

/-- What waits is kept by a state that keeps what waits. -/
theorem Waiting.congr {s s' : State} (w : Waiting s) (pending : s'.pending = s.pending)
    (listing : s'.listing = s.listing) (next : s'.nextTicket = s.nextTicket)
    (stage : s'.stage = s.stage) : Waiting s' := by
  have lines : State.lines s' = State.lines s := by simp only [State.lines, pending]
  exact
    { nonempty := lines ▸ w.nonempty
      nodup := lines ▸ w.nodup
      below := fun t held => next ▸ w.below t (lines ▸ held)
      unready := fun h => by
        rw [lines, listing]
        exact w.unready (stage ▸ h) }

/-- **What waits after a line.** -/
theorem Waiting.heard {s s' : State} {effects : List Effect} (w : Waiting s)
    (heard : LineHeard s s' effects) : Waiting s' := by
  have fresh : ∀ t ∈ tickets effects, s.nextTicket ≤ t ∧ t < s'.nextTicket := by
    intro t held
    rw [heard.range, List.mem_range'_1] at held
    have := heard.grows
    omega
  have nodupTickets : (tickets effects).Nodup := by
    rw [heard.range]
    exact List.nodup_range'
  by_cases empty : tickets effects = []
  · have lines : State.lines s' = State.lines s := by
      rw [heard.lines]
      simp [empty]
    refine
      { nonempty := lines ▸ w.nonempty, nodup := lines ▸ w.nodup
        below := fun t held => Nat.lt_of_lt_of_le (w.below t (lines ▸ held)) heard.grows
        unready := fun h => ?_ }
    obtain ⟨was, -, quiet⟩ := heard.unready h
    rw [lines, heard.listing, quiet, List.append_nil]
    exact w.unready was
  · have lines : State.lines s' = tickets effects :: State.lines s := by
      rw [heard.lines]
      simp [empty]
    refine { nonempty := ?_, nodup := ?_, below := ?_, unready := ?_ }
    · intro line held
      rw [lines] at held
      rcases List.mem_cons.mp held with rfl | held
      · exact empty
      · exact w.nonempty line held
    · rw [lines, List.flatten_cons]
      refine List.nodup_append.mpr ⟨nodupTickets, w.nodup, fun a ha b hb same => ?_⟩
      have := (fresh a ha).1
      have := w.below b hb
      omega
    · intro t held
      rw [lines, List.flatten_cons] at held
      rcases List.mem_append.mp held with held | held
      · exact (fresh t held).2
      · exact Nat.lt_of_lt_of_le (w.below t held) heard.grows
    · intro h
      exact absurd (heard.unready h).2.1 empty

/-- **What waits after any event.** -/
theorem Waiting.after {s : State} (w : Waiting s) (ev : Event) : Waiting (step s ev).1 := by
  rcases event_kind ev with ⟨read, rfl⟩ | ⟨t, found, shows, rfl⟩ | ⟨id, found, shows, rfl⟩ |
    ⟨notLine, notAnswer⟩
  · exact w.heard (line_heard s read)
  · rcases answered_call_cases s t found shows with ⟨v, ready, h⟩ | ⟨-, h⟩
    · rw [h]
      have nonempty : ∀ p ∈ s.pending, p.slots.filterMap Slot.ticket? ≠ [] := fun p held =>
        w.nonempty _ (List.mem_map.mpr ⟨p, held, rfl⟩)
      have lines :
        State.lines { s with pending := (answerLine t found shows s.pending).1 } =
          ((State.lines s).map (·.erase t)).filter (· ≠ []) :=
        answerLine_lines t found shows s.pending nonempty w.nodup
      have sub := erased_sublist t (State.lines s)
      refine { nonempty := ?_, nodup := ?_, below := ?_, unready := ?_ }
      · intro line held
        rw [lines] at held
        exact of_decide_eq_true (List.mem_filter.mp held).2
      · rw [lines]
        exact sub.nodup w.nodup
      · intro t' held
        rw [lines] at held
        exact w.below t' (sub.subset held)
      · intro h
        exact absurd ready (h v)
    · rw [h]
      exact w
  · rcases answered_stream_cases s id found shows with ⟨v, ready, h⟩ | ⟨-, h⟩
    · rw [h]
      split
      · refine { nonempty := w.nonempty, nodup := w.nodup, below := w.below, unready := ?_ }
        intro h'
        exact absurd ready (h' v)
      · exact w
    · rw [h]
      exact w
  · obtain ⟨pending, listing, next, stage⟩ := other_kept s ev notLine notAnswer
    exact w.congr pending listing next stage

/-- **linger's connection waits as `Waiting` says at every state it holds.** -/
theorem waiting_reached : Reached State.init step Waiting := by
  intro evs
  suffices h : ∀ s : State, Waiting s → Waiting (reach s step evs) from h _ Waiting.init
  induction evs with
  | nil => exact fun _ w => w
  | cons ev evs ih => exact fun s w => ih _ (w.after ev)

/-! ## The lines in flight, bounded -/

/-- **What linger's connection does to what it waits on**, at a state where it waits as `Waiting`
says: `LinesBounded`'s steps, of linger's connection. -/
theorem lined (s : State) (w : Waiting s) :
    (∀ line ∈ State.lines s, line ≠ []) ∧
      (State.lines s).flatten.Nodup ∧
      (∀ read,
        State.lines (step s (.received read)).1 =
            (if tickets (step s (.received read)).2 = [] then []
              else [tickets (step s (.received read)).2]) ++
              State.lines s ∧
          State.listings (step s (.received read)).1 =
            State.listings s ++ subscribing (step s (.received read)).2) ∧
      (∀ ticket found shows,
        ticket ∈ (State.lines s).flatten →
          State.lines (step s (.answered (.call ticket) found shows)).1 =
              ((State.lines s).map (·.erase ticket)).filter (· ≠ []) ∧
            State.listings (step s (.answered (.call ticket) found shows)).1 = State.listings s) ∧
      (∀ ticket found shows,
        ticket ∉ (State.lines s).flatten →
          step s (.answered (.call ticket) found shows) = (s, [])) ∧
      (∀ id found shows,
        id ∈ State.listings s →
          State.listings (step s (.answered (.stream id) found shows)).1 =
              (State.listings s).erase id ∧
            State.lines (step s (.answered (.stream id) found shows)).1 = State.lines s) ∧
      (∀ id found shows,
        id ∉ State.listings s → step s (.answered (.stream id) found shows) = (s, [])) ∧
      ∀ ev,
        (∀ read, ev ≠ .received read) →
          (∀ asker found shows, ev ≠ .answered asker found shows) →
          State.lines (step s ev).1 = State.lines s ∧
            State.listings (step s ev).1 = State.listings s := by
  refine
    ⟨w.nonempty, w.nodup, fun read => ⟨(line_heard s read).lines, (line_heard s read).listing⟩, ?_,
      ?_, ?_, ?_, ?_⟩
  · intro ticket found shows held
    rcases answered_call_cases s ticket found shows with ⟨v, ready, h⟩ | ⟨unready, h⟩
    · rw [h]
      have nonempty : ∀ p ∈ s.pending, p.slots.filterMap Slot.ticket? ≠ [] := fun p held =>
        w.nonempty _ (List.mem_map.mpr ⟨p, held, rfl⟩)
      exact ⟨answerLine_lines ticket found shows s.pending nonempty w.nodup, rfl⟩
    · rw [(w.unready unready).1] at held
      simp at held
  · intro ticket found shows absent
    rcases answered_call_cases s ticket found shows with ⟨v, ready, h⟩ | ⟨-, h⟩
    · have quiet : ∀ p ∈ s.pending, p.holds ticket = false := by
        intro p held
        cases hp : p.holds ticket with
        | false => rfl
        | true =>
          exact
            absurd
              (List.mem_flatten.mpr
                ⟨_, List.mem_map.mpr ⟨p, held, rfl⟩, (holds_iff ticket p).mp hp⟩)
              absent
      rw [h, answerLine_absent ticket found shows s.pending quiet]
    · exact h
  · intro id found shows held
    have held' : id ∈ s.listing := held
    rcases answered_stream_cases s id found shows with ⟨v, ready, h⟩ | ⟨unready, h⟩
    · rw [h]
      simp only [held', ↓reduceIte]
      exact ⟨rfl, rfl⟩
    · rw [(w.unready unready).2] at held'
      cases held'
  · intro id found shows absent
    have absent' : id ∉ s.listing := absent
    rcases answered_stream_cases s id found shows with ⟨v, ready, h⟩ | ⟨-, h⟩
    · rw [h]
      simp only [absent', ↓reduceIte]
    · exact h
  · intro ev notLine notAnswer
    obtain ⟨pending, listing, -, -⟩ := other_kept s ev notLine notAnswer
    exact ⟨by simp only [State.lines, pending], listing⟩

/-- A run with room heard each line before its last event with room too. -/
theorem Roomy.prefix {σ : Type} {init : σ} {next : σ → Event → σ × List Effect}
    {lines : σ → List (List Nat)} {listings : σ → List Id} {evs : List Event} {ev : Event}
    (roomy : Roomy init next lines listings (evs ++ [ev])) :
    Roomy init next lines listings evs := by
  intro n read held
  have lt : n < evs.length := (List.getElem?_eq_some_iff.mp held).1
  have same :=
    roomy n read
      (by
        rw [List.getElem?_append_left lt]; exact held)
  rwa [List.take_append_of_le_length (Nat.le_of_lt lt)] at same

/-- **A run with room waits on fewer than `maxInFlight + maxAsks`**, of linger's connection, at every
state it reaches. -/
theorem roomy_bound (evs : List Event)
    (roomy : Roomy State.init step State.lines State.listings evs) :
    awaiting State.lines State.listings (reach State.init step evs) < maxInFlight + maxAsks := by
  rw [← List.reverse_reverse evs] at roomy ⊢
  generalize evs.reverse = rs at roomy ⊢
  induction rs with
  | nil => simp [awaiting, reach, State.lines, State.listings, State.init, maxInFlight, maxAsks]
  | cons ev rs ih =>
    rw [List.reverse_cons] at roomy ⊢
    generalize rs.reverse = evs at roomy ih ⊢
    have before := ih roomy.prefix
    have reached :
      reach State.init step (evs ++ [ev]) = (step (reach State.init step evs) ev).1 := by
      simp [reach, List.foldl_append]
    obtain ⟨-, -, heard, called, uncalled, listed, unlisted, other⟩ := lined _ (waiting_reached evs)
    rcases event_kind ev with ⟨read, rfl⟩ | ⟨t, found, shows, rfl⟩ | ⟨id, found, shows, rfl⟩ |
      ⟨notLine, notAnswer⟩
    · have room :
        awaiting State.lines State.listings (reach State.init step evs) < maxInFlight := by
        have := roomy evs.length read (by simp)
        rwa [show (evs ++ [Event.received read]).take evs.length = evs by simp] at this
      have asks := received_asks_all (reach State.init step evs) read
      obtain ⟨lines, listings⟩ := heard read
      rw [reached]
      unfold awaiting at room ⊢
      rw [lines, listings, List.flatten_append, List.length_append, List.length_append]
      have flat :
        (if tickets (step (reach State.init step evs) (.received read)).2 = [] then []
            else [tickets (step (reach State.init step evs) (.received read)).2]).flatten.length =
          (tickets (step (reach State.init step evs) (.received read)).2).length := by
        split <;> simp_all
      rw [flat]
      omega
    · rw [reached]
      by_cases held : t ∈ (State.lines (reach State.init step evs)).flatten
      · obtain ⟨lines, listings⟩ := called t found shows held
        unfold awaiting at before ⊢
        rw [lines, listings]
        have := (erased_sublist t (State.lines (reach State.init step evs))).length_le
        omega
      · rw [uncalled t found shows held]
        exact before
    · rw [reached]
      by_cases held : id ∈ State.listings (reach State.init step evs)
      · obtain ⟨listings, lines⟩ := listed id found shows held
        unfold awaiting at before ⊢
        rw [lines, listings]
        have := List.length_erase_le (l := State.listings (reach State.init step evs)) (a := id)
        omega
      · rw [unlisted id found shows held]
        exact before
    · rw [reached]
      obtain ⟨lines, listings⟩ := other ev notLine notAnswer
      unfold awaiting at before ⊢
      rw [lines, listings]
      exact before

/-! ## A run that hears a request at a ready state -/

/-- **A connection that heard `leanvim`'s `initialize` negotiated its version**, as `leanvim`. -/
theorem reach_leanvim :
    reach State.init step (cleanHandshake.take 1) =
      ({ stage := .negotiated protocolVersion, clientName := "leanvim" } : StateRec) := by
  have clean : cleanName "leanvim" = true := (cleanName_iff _).mpr clientName_leanvim
  have spoken : protocolVersion ∈ versions := List.mem_singleton.mpr rfl
  simp only [reach, cleanHandshake, List.take_succ_cons, List.take_zero, List.foldl_cons,
    List.foldl_nil]
  rw [handshake_line _ _ _ _ _ _ (request?_initialize _ _) (read_initialize _) rfl]
  simp only [greet, init_phase, clean, spoken, ↓reduceIte]
  rfl

/-- `session/kill` of the session `a`, as the request 2. -/
def killValue : Value := request (.integer 2) "session/kill" (.tableOf [("name", .string "a")])

/-- The line of the kill. -/
def killLine : Event := .received (.ok killValue)

theorem kill_asked :
    ExactJSON.RPC.request? killValue =
      some (some (.integer 2), "session/kill", .tableOf [("name", .string "a")]) :=
  request?_request _ _ _

/-- **A ready connection's kill waits on the next ticket**, the ticket of the one request it
performs, writing no response and performing nothing but calls. -/
theorem kill_step (s : State) (ready : s.phase = .ready protocolVersion) :
    ∃ e,
      step s killLine =
          ({ s with
              nextTicket := s.nextTicket + 1,
              pending := { read := .ok killValue, slots := [.later s.nextTicket] } :: s.pending },
            e) ∧
        tickets e = [s.nextTicket] ∧
        responses e = [] ∧
        ∀ x ∈ e,
          ∃ t method request input client, x = .perform (.call t) method request input client := by
  have read :
    Method.reader.fromValue? (.tableOf [("session/kill", .tableOf [("name", .string "a")])]) =
      .ok (.«session/kill» "a") :=
    Method.reader_json (.«session/kill» "a")
  have hs := single_request kill_asked
  have hc : Calls Method.reader (.ok killValue) = [.«session/kill» "a"] := by
    rw [Calls_request Method.reader kill_asked, read]
  obtain ⟨req, bytes, parsed⟩ : ∃ r b, Call.request? (.kill { name := "a" }) = .ok (r, b) :=
    ⟨_, _, rfl⟩
  have rc :=
    readyCall_call (ctx := some (some (.integer 2))) (limit := s.nextTicket + maxAsks) (s := s)
      (m := .«session/kill» "a") rfl parsed
  have hp :=
    performs_ticket s (some (some (.integer 2))) (Call.kill { name := "a" }).method req bytes
      (Call.kill { name := "a" }).host rfl
  show ∃ e, received s (.ok killValue) = _ ∧ _
  simp only [received, hs, hc, Method.greets, Bool.false_eq_true, ↓reduceIte, handleLine,
    handleCalls, handleCall_ready (m := .«session/kill» "a") rfl ready, rc, hp, List.append_nil,
    List.any_cons, List.any_nil, Slot.streams, Slot.waits, Bool.or_false]
  refine ⟨_, rfl, rfl, rfl, fun x held => ?_⟩
  rw [List.mem_singleton] at held
  exact ⟨_, _, _, _, _, held⟩

/-- **A connection that heard `leanvim`'s handshake and a kill waits on the kill's ticket, 0.** -/
theorem reach_killed :
    reach State.init step (cleanHandshake ++ [killLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim", nextTicket := 1,
         pending := [{ read := .ok killValue, slots := [.later 0] }] } :
        StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ killLine).1 = _
  obtain ⟨e, he, -⟩ :=
    kill_step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) rfl
  rw [he]

/-- A run that hears `leanvim`'s handshake and then a kill hears each of its lines with room. -/
theorem roomy_killed :
    Roomy State.init step State.lines State.listings (cleanHandshake ++ [killLine]) := by
  intro n read held
  rcases n with _ | _ | _ | n
  · simp [awaiting, reach, State.lines, State.listings, State.init, maxInFlight]
  · rw [show (cleanHandshake ++ [killLine]).take 1 = cleanHandshake.take 1 from rfl, reach_leanvim]
    simp [awaiting, State.lines, State.listings, maxInFlight]
  · rw [show (cleanHandshake ++ [killLine]).take 2 = cleanHandshake from rfl, reach_cleanHandshake]
    simp [awaiting, State.lines, State.listings, maxInFlight]
  · simp [cleanHandshake, killLine] at held

/-- **linger's connection bounds the lines in flight, and answers each request once**
(`LinesBounded`). -/
theorem lines_bounded_holds : LinesBounded impl := by
  refine
    ⟨rfl, rfl, fun evs => lined _ (waiting_reached evs), roomy_bound, cleanHandshake, .ok killValue,
      roomy_killed,
      ⟨protocolVersion, by
        show State.phase (reach State.init step cleanHandshake) = _
        rw [reach_cleanHandshake]
        rfl⟩,
      ?_⟩
  obtain ⟨e, he, ht, -⟩ :=
    kill_step (reach State.init step cleanHandshake)
      (by
        rw [reach_cleanHandshake]; rfl)
  show tickets (step (reach State.init step cleanHandshake) killLine).2 ≠ []
  rw [he, ht]
  exact List.cons_ne_nil _ _

/-! ## A line's answers amid other events -/

/-- A line adds the lines that wait, if any, before those that waited. -/
theorem received_pending (s : State) (read : Except ExactJSON.ReadError Value) :
    ∃ added, (step s (.received read)).1.pending = added ++ s.pending := by
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · rw [hstep]
    exact ⟨[], (greet_kept s asked m).1⟩
  · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
    rw [hstep]
    rcases form with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact ⟨[], facts.pending⟩
    · exact ⟨[{ read, slots }], by simp [facts.pending]⟩
    · exact ⟨[], facts.pending⟩

/-- **What an event does to a line that waits on none of what it answers**: a ready connection keeps
the line, between the lines before and after it, and stays ready in its version. -/
theorem step_keeps (s : State) (p : Pending) (before after : List Pending) (version : String)
    (ready : s.stage = .ready version) (pending : s.pending = before ++ p :: after) (ev : Event)
    (other :
      ∀ t ∈ p.slots.filterMap Slot.ticket?, ∀ found shows, ev ≠ .answered (.call t) found shows) :
    (step s ev).1.stage = .ready version ∧
      ∃ before' after', (step s ev).1.pending = before' ++ p :: after' := by
  rcases event_kind ev with ⟨read, rfl⟩ | ⟨t, found, shows, rfl⟩ | ⟨id, found, shows, rfl⟩ |
    ⟨notLine, notAnswer⟩
  · obtain ⟨added, h⟩ := received_pending s read
    refine ⟨(line_heard s read).stage version ready, added ++ before, after, ?_⟩
    rw [h, pending, List.append_assoc]
  · have absent : p.holds t = false := by
      cases held : p.holds t with
      | false => rfl
      | true => exact absurd rfl (other t ((holds_iff t p).mp held) found shows)
    rcases answered_call_cases s t found shows with ⟨v, -, h⟩ | ⟨unready, -⟩
    · rw [h]
      obtain ⟨before', after', kept⟩ := answerLine_keeps t found shows p absent before after
      refine ⟨ready, before', after', ?_⟩
      show (answerLine t found shows s.pending).1 = _
      rw [pending]
      exact kept
    · exact absurd ready (unready version)
  · rcases answered_stream_cases s id found shows with ⟨v, -, h⟩ | ⟨unready, -⟩
    · rw [h]
      split
      · exact ⟨ready, before, after, pending⟩
      · exact ⟨ready, before, after, pending⟩
    · exact absurd ready (unready version)
  · obtain ⟨kept, -, -, stage⟩ := other_kept s ev notLine notAnswer
    exact ⟨stage.trans ready, before, after, kept.trans pending⟩

/-- **What events do to a line that waits on none of what they answer**: a ready connection keeps
the line, between the lines before and after it, stays ready in its version and waits as `Waiting`
says. -/
theorem reach_keeps (p : Pending) (version : String) :
    ∀ (evs : List Event) (s : State) (before after : List Pending),
      s.stage = .ready version →
        Waiting s →
        s.pending = before ++ p :: after →
        (∀ ev ∈ evs,
          ∀ t ∈ p.slots.filterMap Slot.ticket?,
            ∀ found shows, ev ≠ .answered (.call t) found shows) →
        (reach s step evs).stage = .ready version ∧
          Waiting (reach s step evs) ∧
          ∃ before' after', (reach s step evs).pending = before' ++ p :: after'
  | [], _, before, after, ready, w, pending, _ => ⟨ready, w, before, after, pending⟩
  | ev :: evs, s, before, after, ready, w, pending, other => by
    obtain ⟨ready', before', after', pending'⟩ :=
      step_keeps s p before after version ready pending ev (other ev (List.mem_cons_self ..))
    exact
      reach_keeps p version evs (step s ev).1 before' after' ready' (w.after ev) pending'
        (fun ev' held => other ev' (List.mem_cons_of_mem _ held))

/-- At a state whose tickets are distinct (`Waiting`), a line's tickets are distinct, and no line
before it waits on one of them. -/
theorem line_alone {s : State} (w : Waiting s) {before after : List Pending} {p : Pending}
    (pending : s.pending = before ++ p :: after) :
    (p.slots.filterMap Slot.ticket?).Nodup ∧
      ∀ t ∈ p.slots.filterMap Slot.ticket?, ∀ q ∈ before, q.holds t = false := by
  have nodup := w.nodup
  simp only [State.lines, pending, List.map_append, List.map_cons, List.flatten_append,
    List.flatten_cons] at nodup
  obtain ⟨-, rest, apart⟩ := List.nodup_append.mp nodup
  refine ⟨(List.nodup_append.mp rest).1, fun t held q hq => ?_⟩
  cases hold : q.holds t with
  | false => rfl
  | true =>
    have inBefore : t ∈ (before.map fun p : Pending => p.slots.filterMap Slot.ticket?).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, (holds_iff t q).mp hold⟩
    exact absurd rfl (apart t inBefore t (List.mem_append_left _ held))

/-- **The responses a waiting line gets amid other events**, as the requests it performed answer,
one at a time, in any order of their tickets, each after events that answer none of its tickets:
none until the last answers, and then the one JSON-RPC gives the line, as with no events amid
(`fold_answers`). -/
theorem fold_amid (results : Nat → Api.Found × Shows) (read : Except ExactJSON.ReadError Value)
    (amid : Nat → List Event) (version : String) :
    ∀ (ts : List Nat) (σ : State) (slots : List Slot) (before after : List Pending)
      (acc : List Value),
      σ.stage = .ready version →
        Waiting σ →
        σ.pending = before ++ { read, slots } :: after →
        ts.Perm (slots.filterMap Slot.ticket?) →
        ts ≠ [] →
        slots.any Slot.streams = false →
        (∀ ticket,
          ∀ ev ∈ amid ticket,
            ∀ t ∈ slots.filterMap Slot.ticket?,
              ∀ found shows, ev ≠ .answered (.call t) found shows) →
        (ts.foldl
              (fun (acc : State × List Value) ticket =>
                ((step (reach acc.1 step (amid ticket))
                      (.answered (.call ticket) (results ticket).1 (results ticket).2)).1,
                  acc.2 ++
                    responses
                      (step (reach acc.1 step (amid ticket))
                          (.answered (.call ticket) (results ticket).1 (results ticket).2)).2))
              (σ, acc)).2 =
          acc ++
            (respondIn Method.reader read
                ((slots.map (Slot.settle results)).filterMap Slot.answer?)).toList
  | [], _, _, _, _, _, _, _, _, _, nonempty, _, _ => absurd rfl nonempty
  | t :: ts, σ, slots, before, after, acc, ready, w, pending, perm, _, quiet, untouched => by
    obtain ⟨ready₁, w₁, before₁, after₁, pending₁⟩ :=
      reach_keeps { read, slots } version (amid t) σ before after ready w pending (untouched t)
    rw [List.foldl_cons]
    generalize reach σ step (amid t) = σ₁ at ready₁ w₁ pending₁ ⊢
    have held : t ∈ slots.filterMap Slot.ticket? := perm.subset (List.mem_cons.mpr (.inl rfl))
    have holds := holds_of_ticket (read := read) held
    obtain ⟨nodup, alone⟩ := line_alone w₁ pending₁
    have absent := alone t held
    have erased :
      ts.Perm ((slots.map (Slot.fill t (results t).1 (results t).2)).filterMap Slot.ticket?) := by
      rw [fill_tickets, ← nodup.erase_eq_filter]
      simpa using perm.erase t
    have settled :
      (slots.map (Slot.fill t (results t).1 (results t).2)).map (Slot.settle results) =
        slots.map (Slot.settle results) := by
      rw [List.map_map]
      exact List.map_congr_left fun slot _ => Slot.settle_fill results t slot
    have answered :
      step σ₁ (.answered (.call t) (results t).1 (results t).2) =
        ({ σ₁ with
            pending :=
              before₁ ++ (answerLine t (results t).1 (results t).2 ({ read, slots } :: after₁)).1 },
          (answerLine t (results t).1 (results t).2 ({ read, slots } :: after₁)).2) := by
      rcases answered_call_cases σ₁ t (results t).1 (results t).2 with ⟨v, -, h⟩ | ⟨unready, -⟩
      · rw [h, pending₁, answerLine_append _ _ _ _ _ absent]
      · exact absurd ready₁ (unready version)
    have w₂ := w₁.after (.answered (.call t) (results t).1 (results t).2)
    rw [answered] at w₂ ⊢
    cases wt : (slots.map (Slot.fill t (results t).1 (results t).2)).any Slot.waits with
    | true =>
      have kept :
        answerLine t (results t).1 (results t).2 ({ read, slots } :: after₁) =
          ({ read, slots := slots.map (Slot.fill t (results t).1 (results t).2) } :: after₁,
            []) := by
        simp [answerLine, holds, wt]
      rw [kept] at w₂ ⊢
      have more :=
        fold_amid results read amid version ts
          { σ₁ with
            pending :=
              before₁ ++
                { read, slots := slots.map (Slot.fill t (results t).1 (results t).2) } :: after₁ }
          (slots.map (Slot.fill t (results t).1 (results t).2)) before₁ after₁ (acc ++ responses [])
          ready₁ w₂ rfl erased
          (fun h => by
            subst h
            exact (waits_tickets _).mp wt (List.Perm.nil_eq erased).symm)
          (by
            rw [streams_fill]; exact quiet)
          (fun ticket ev hev t' ht' found shows =>
            untouched ticket ev hev t'
              (by
                rw [fill_tickets] at ht'; exact (List.mem_filter.mp ht').1)
              found shows)
      rw [more, settled]
      simp [responses]
    | false =>
      have ended :
        answerLine t (results t).1 (results t).2 ({ read, slots } :: after₁) =
          (after₁,
            (Pending.response
                  { read, slots := slots.map (Slot.fill t (results t).1 (results t).2) }).toList.map
              Effect.respond) := by
        simp [answerLine, holds, wt]
      rw [ended]
      have none : ts = [] := by
        have empty := no_tickets _ wt
        rw [empty] at erased
        exact List.Perm.eq_nil erased
      subst none
      simp only [List.foldl_nil, responses_respond, Pending.response]
      rw [← settle_quiet results _ wt, settled]

/-- A line that leaves a call waiting is read at a ready connection. -/
theorem waits_ready {ctx : Option (Option Id)} {limit : Nat} {ms : List Method} {s s' : State}
    {effects : List Effect} {slots : List Slot} (facts : HandledAll ctx limit ms s s' effects slots)
    (wt : slots.any Slot.waits = true) : ∃ version, s.stage = .ready version := by
  cases hst : s.stage with
  | ready version => exact ⟨version, rfl⟩
  | fresh
  | negotiated
    _ =>
    obtain ⟨-, all⟩ :=
      facts.unready fun v h => by
        rw [hst] at h; cases h
    exfalso
    obtain ⟨slot, held, waits⟩ := List.any_eq_true.mp wt
    obtain ⟨e, rfl⟩ := all slot held
    cases waits

/-- **A line's responses are the same whatever events come between it and its answers**, so long
as none answers one of its tickets, at a state where linger's connection waits as `Waiting` says,
when the line opens no subscription and hands no control on to await. -/
theorem responds_amid (s : State) (w : Waiting s) (read : Except ExactJSON.ReadError Value)
    (results : Nat → Api.Found × Shows) (order : List Nat) (amid : Nat → List Event)
    (asks :
      ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
        Effect.perform (.stream id) method request input client ∉ (step s (.received read)).2)
    (forwards :
      ∀ (key asker : Id) (messages : List Session.Wire.Msg),
        Effect.relay key (some asker) messages ∉ (step s (.received read)).2 ∧
          Effect.forward key (some asker) messages ∉ (step s (.received read)).2)
    (answering : order.Perm (tickets (step s (.received read)).2))
    (untouched :
      ∀ ticket,
        ∀ ev ∈ amid ticket,
          ∀ t ∈ tickets (step s (.received read)).2,
            ∀ found shows, ev ≠ .answered (.call t) found shows) :
    Responses.amid step s read results order amid = Responses step s read results order := by
  rcases received_line s read with ⟨asked, m, -, -, -, hstep⟩ | hstep
  · have nt : tickets (step s (.received read)).2 = [] := by
      rw [hstep]
      exact tickets_respond _
    rw [nt] at answering
    obtain rfl := List.Perm.eq_nil answering
    rfl
  · obtain ⟨s', effects, slots, facts, form⟩ := handleLine_cases s read
    rcases form with ⟨st, h⟩ | ⟨st, wt, h⟩ | ⟨st, wt, h⟩
    · exfalso
      rcases facts.streams st with ⟨id, method, request, input, client, held⟩ |
        ⟨key, asker, messages, held | held⟩
      · exact
          asks id method request input client
            (by
              rw [hstep, h]; exact held)
      · exact
          (forwards key asker messages).1
            (by
              rw [hstep, h]; exact held)
      · exact
          (forwards key asker messages).2
            (by
              rw [hstep, h]; exact held)
    · obtain ⟨version, hv⟩ := waits_ready facts wt
      have w₀ := w.after (.received read)
      rw [hstep, h] at w₀ answering untouched
      rw [facts.tickets] at answering untouched
      have nonempty : order ≠ [] := by
        intro empty
        subst empty
        exact (waits_tickets slots).mp wt (List.Perm.nil_eq answering).symm
      unfold Responses.amid Responses
      rw [hstep, h]
      exact
        (fold_amid results read amid version order
              { s' with pending := { read, slots } :: s'.pending } slots [] s'.pending _
              (facts.stage.trans hv) w₀ rfl answering nonempty st untouched).trans
          (fold_answers results read s'.pending order
              { s' with pending := { read, slots } :: s'.pending } slots _
              ⟨version, facts.stage.trans hv⟩ rfl answering nonempty st
              (by
                rw [facts.range]; exact List.nodup_range')).symm
    · have nt : tickets (step s (.received read)).2 = [] := by
        rw [hstep, h, tickets_append, tickets_respond, List.append_nil, facts.tickets]
        exact no_tickets slots wt
      rw [nt] at answering
      obtain rfl := List.Perm.eq_nil answering
      rfl

/-! ## The kills -/

/-- **A connection that reads as waiting on no line does not bound its lines as `LinesBounded`
says**: after `leanvim`'s handshake, a kill waits on its ticket, yet it reads as waiting on none. -/
theorem LinesBounded.rejects_unlined : ¬LinesBounded (Machine.unlined impl) := by
  intro h
  have heard := ((h.2.2.1 cleanHandshake).2.2.1 (.ok killValue)).1
  obtain ⟨e, he, ht, -⟩ :=
    kill_step (reach State.init step cleanHandshake)
      (by
        rw [reach_cleanHandshake]; rfl)
  change
    ([] : List (List Nat)) =
      (if tickets (step (reach State.init step cleanHandshake) killLine).2 = [] then []
        else [tickets (step (reach State.init step cleanHandshake) killLine).2]) ++
        [] at heard
  rw [he, ht] at heard
  simp at heard

/-- **A connection that reads each ticket twice does not bound its lines as `LinesBounded`
says**: after `leanvim`'s handshake and a kill, it reads as waiting on the kill's ticket twice. -/
theorem LinesBounded.rejects_doubled : ¬LinesBounded (Machine.doubled impl) := by
  intro h
  have nodup := (h.2.2.1 (cleanHandshake ++ [killLine])).2.1
  change
    ((State.lines (reach State.init step (cleanHandshake ++ [killLine]))).map fun line =>
        line ++ line).flatten.Nodup at nodup
  rw [reach_killed] at nodup
  simp [State.lines, Slot.ticket?] at nodup

/-- **A connection that keeps waiting on an answered ticket does not bound its lines as
`LinesBounded` says**: after `leanvim`'s handshake and a kill, the kill's answer leaves it waiting
on the kill's ticket. -/
theorem LinesBounded.rejects_unerased : ¬LinesBounded (Machine.unerased impl) := by
  intro h
  have same :
    reach (Machine.unerased impl).init (Machine.unerased impl).step (cleanHandshake ++ [killLine]) =
      reach State.init step (cleanHandshake ++ [killLine]) := by
    apply reach_congr
    intro s ev mem
    simp only [cleanHandshake, killLine, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  have lines : (Machine.unerased impl).lines = State.lines := rfl
  have kept :
    ∀ s found shows,
      (Machine.unerased impl).step s (.answered (.call 0) found shows) =
        (s, (step s (.answered (.call 0) found shows)).2) :=
    fun _ _ _ => rfl
  have called := (h.2.2.1 (cleanHandshake ++ [killLine])).2.2.2.1 0 .done {}
  rw [same, lines] at called
  erw [kept] at called
  rw [reach_killed] at called
  have erased := (called (by simp [State.lines, Slot.ticket?])).1
  simp [State.lines, Slot.ticket?] at erased

/-- **A connection that answers a ticket no line waits on does not bound its lines as
`LinesBounded` says**: in a fresh connection, the answer of ticket 0 writes a response. -/
theorem LinesBounded.rejects_reanswering : ¬LinesBounded (Machine.reanswering impl) := by
  intro h
  have lines : (Machine.reanswering impl).lines = State.lines := rfl
  have fresh :
    reach (Machine.reanswering impl).init (Machine.reanswering impl).step [] = State.init := rfl
  have answered :
    (Machine.reanswering impl).step State.init (.answered (.call 0) .done {}) =
      ((step State.init (.answered (.call 0) .done {})).1,
        (reanswerAt State.lines State.init (.answered (.call 0) .done {})).getD
          (step State.init (.answered (.call 0) .done {})).2) :=
    rfl
  have stray := (h.2.2.1 []).2.2.2.2.1 0 .done {}
  rw [fresh, lines, answered] at stray
  have effects := congrArg Prod.snd (stray (by simp [State.lines, State.init]))
  simp [reanswerAt, State.lines, State.init] at effects

/-- **A connection that forgets its lines once its writer was free does not bound its lines as
`LinesBounded` says**: after `leanvim`'s handshake and a kill, the writer's turn leaves it reading
as waiting on no line. -/
theorem LinesBounded.rejects_forgetful : ¬LinesBounded (Machine.forgetful impl) := by
  intro h
  have same :
    reach (Machine.forgetful impl).init (Machine.forgetful impl).step
        (cleanHandshake ++ [killLine]) =
      (reach State.init step (cleanHandshake ++ [killLine]), false) :=
    rfl
  have lines :
    ∀ s : State × Bool, (Machine.forgetful impl).lines s = if s.2 then [] else State.lines s.1 :=
    fun _ => rfl
  have written :
    ∀ s : State,
      (Machine.forgetful impl).step (s, false) .writable =
        (((step s .writable).1, true), (step s .writable).2) :=
    fun _ => rfl
  have kept :=
    ((h.2.2.1 (cleanHandshake ++ [killLine])).2.2.2.2.2.2.2 .writable (fun _ h => by cases h)
        (fun _ _ _ h => by cases h)).1
  rw [same] at kept
  erw [written] at kept
  rw [lines, lines, reach_killed] at kept
  simp [State.lines, Slot.ticket?] at kept

/-- **A connection that forgets its lines once its input ended does not bound its lines as
`LinesBounded` says**: after `leanvim`'s handshake and a kill, the input's end leaves it reading as
waiting on no line. -/
theorem LinesBounded.rejects_forgetfulAtEnd : ¬LinesBounded (Machine.forgetfulAtEnd impl) := by
  intro h
  have same :
    reach (Machine.forgetfulAtEnd impl).init (Machine.forgetfulAtEnd impl).step
        (cleanHandshake ++ [killLine]) =
      (reach State.init step (cleanHandshake ++ [killLine]), false) :=
    rfl
  have lines :
    ∀ s : State × Bool,
      (Machine.forgetfulAtEnd impl).lines s = if s.2 then [] else State.lines s.1 :=
    fun _ => rfl
  have ended :
    ∀ s : State,
      (Machine.forgetfulAtEnd impl).step (s, false) .ended =
        (((step s .ended).1, true), (step s .ended).2) :=
    fun _ => rfl
  have kept :=
    ((h.2.2.1 (cleanHandshake ++ [killLine])).2.2.2.2.2.2.2 .ended (fun _ h => by cases h)
        (fun _ _ _ h => by cases h)).1
  rw [same] at kept
  erw [ended] at kept
  rw [lines, lines, reach_killed] at kept
  simp [State.lines, Slot.ticket?] at kept

/-- **A connection that keeps waiting on an answered listing does not bound its lines as
`LinesBounded` says**: after `leanvim`'s handshake and `sessions/subscribe`, the listing's answer
leaves it waiting on the listing. -/
theorem LinesBounded.rejects_relisting : ¬LinesBounded (Machine.relisting impl) := by
  intro h
  have same :
    reach (Machine.relisting impl).init (Machine.relisting impl).step
        (cleanHandshake ++ [subscribeLine]) =
      reach State.init step (cleanHandshake ++ [subscribeLine]) := by
    apply reach_congr
    intro s ev mem
    simp only [cleanHandshake, subscribeLine, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  have listings : (Machine.relisting impl).listings = State.listings := rfl
  have kept :
    ∀ s found shows,
      (Machine.relisting impl).step s (.answered (.stream (.integer 2)) found shows) =
        (s, (step s (.answered (.stream (.integer 2)) found shows)).2) :=
    fun _ _ _ => rfl
  have listed := (h.2.2.1 (cleanHandshake ++ [subscribeLine])).2.2.2.2.2.1 (.integer 2) .done {}
  rw [same, listings] at listed
  erw [kept] at listed
  rw [reach_subscribed] at listed
  have erased := (listed (by simp [State.listings])).1
  simp [State.listings] at erased

/-- **A connection that answers a listing it does not wait on does not bound its lines as
`LinesBounded` says**: in a fresh connection, the answer of a listing writes an answer. -/
theorem LinesBounded.rejects_unlisted : ¬LinesBounded (Machine.unlisted impl) := by
  intro h
  have listings : (Machine.unlisted impl).listings = State.listings := rfl
  have fresh : reach (Machine.unlisted impl).init (Machine.unlisted impl).step [] = State.init :=
    rfl
  have answered :
    (Machine.unlisted impl).step State.init (.answered (.stream (.integer 7)) .done {}) =
      ((step State.init (.answered (.stream (.integer 7)) .done {})).1,
        (unlistedAt State.listings State.init (.answered (.stream (.integer 7)) .done {})).getD
          (step State.init (.answered (.stream (.integer 7)) .done {})).2) :=
    rfl
  have stray := (h.2.2.1 []).2.2.2.2.2.2.1 (.integer 7) .done {}
  rw [fresh, listings, answered] at stray
  have effects := congrArg Prod.snd (stray (by simp [State.listings, State.init]))
  simp [unlistedAt, State.listings, State.init] at effects

/-! ## The kills of a line's answers amid other events -/

/-- The kill's line leaves the state the kill reaches after `leanvim`'s handshake. -/
theorem killed_reach :
    (step (reach State.init step cleanHandshake) killLine).1 =
      reach State.init step (cleanHandshake ++ [killLine]) := by
  rw [reach_append]
  rfl

/-- **The answer of a kill's ticket answers the kill**: at the state the kill leaves after
`leanvim`'s handshake, the answer of its ticket, 0, writes the kill's response. -/
theorem kill_answered :
    ∃ out,
      responses
          (step (step (reach State.init step cleanHandshake) killLine).1
              (.answered (.call 0) .done {})).2 =
        [out] := by
  have read :
    Method.reader.fromValue? (.tableOf [("session/kill", .tableOf [("name", .string "a")])]) =
      .ok (.«session/kill» "a") :=
    Method.reader_json (.«session/kill» "a")
  have answered := respondIn_one kill_asked read (.ok (result .done {}))
  rw [killed_reach, reach_killed]
  refine ⟨ExactJSON.RPC.response (.integer 2) (.ok (result .done {})), ?_⟩
  simp [step, State.phase, answerLine, Pending.holds, Slot.fill, Slot.waits, Pending.response,
    Slot.answer?, answered, responses]

/-- What the wrong connection `Machine.forgetsAmid` reaches reads as linger's. -/
theorem forgetsAmid_reach (evs : List Event) :
    (reach (Machine.forgetsAmid impl).init (Machine.forgetsAmid impl).step evs).1 =
      reach State.init step evs := by
  suffices h :
    ∀ p : (Machine.forgetsAmid impl).State,
      (reach p (Machine.forgetsAmid impl).step evs).1 = reach p.1 step evs
    from h _
  induction evs with
  | nil =>
    intro p; rfl
  | cons ev evs ih =>
    intro p; exact ih _

/-- What the wrong connection `Machine.unpipelined` reaches reads as linger's. -/
theorem unpipelined_reach (evs : List Event) :
    (reach (Machine.unpipelined impl).init (Machine.unpipelined impl).step evs).1 =
      reach State.init step evs := by
  suffices h :
    ∀ p : (Machine.unpipelined impl).State,
      (reach p (Machine.unpipelined impl).step evs).1 = reach p.1 step evs
    from h _
  induction evs with
  | nil =>
    intro p; rfl
  | cons ev evs ih =>
    intro p; exact ih _

/-- **A connection that forgets the lines that wait at a turn of its writer's does not speak JSON-RPC
as `IsJsonRpc` says**: after `leanvim`'s handshake, a kill answered after a turn of the writer's
gets no response, though answered at once it gets one. -/
theorem IsJsonRpc.rejects_forgetsAmid :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.forgetsAmid impl) Terminal.Mediation.versionNumber
        cli := by
  intro h
  have line := h.2.2.2.2.1 cleanHandshake (.ok killValue) (fun _ => (.done, {})) [0]
  generalize hp :
    reach (Machine.forgetsAmid impl).init (Machine.forgetsAmid impl).step cleanHandshake = p at line
  obtain ⟨s, l⟩ := p
  have hs : s = reach State.init step cleanHandshake :=
    (congrArg Prod.fst hp).symm.trans (forgetsAmid_reach _)
  subst hs
  obtain ⟨e, he, ht, hr, calls⟩ :=
    kill_step (reach State.init step cleanHandshake)
      (by
        rw [reach_cleanHandshake]; rfl)
  obtain ⟨out, answered⟩ := kill_answered
  have performs :
    ∀ x,
      x ∈ (step (reach State.init step cleanHandshake) killLine).2 →
        ∃ t method request input client, x = .perform (.call t) method request input client := by
    rw [he]
    exact calls
  have noStream :
    ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
      Effect.perform (.stream id) method request input client ∉
        (step (reach State.init step cleanHandshake) killLine).2 := by
    intro id method request input client held
    obtain ⟨_, _, _, _, _, same⟩ := performs _ held
    cases same
  have noRelay :
    ∀ (key asker : Id) (messages : List Session.Wire.Msg),
      Effect.relay key (some asker) messages ∉
          (step (reach State.init step cleanHandshake) killLine).2 ∧
        Effect.forward key (some asker) messages ∉
          (step (reach State.init step cleanHandshake) killLine).2 := by
    intro key asker messages
    refine ⟨fun held => ?_, fun held => ?_⟩ <;> obtain ⟨_, _, _, _, _, same⟩ := performs _ held <;>
      cases same
  have perm : [0].Perm (tickets (step (reach State.init step cleanHandshake) killLine).2) := by
    rw [he, ht, reach_cleanHandshake]
  obtain ⟨-, amid⟩ := line noStream noRelay perm
  have zero : responses (step (reach State.init step cleanHandshake) killLine).2 = [] := by
    rw [he]
    exact hr
  have held : 0 ∈ l ++ tickets (step (reach State.init step cleanHandshake) killLine).2 := by
    rw [he, ht, reach_cleanHandshake]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have writes :=
    amid (fun _ => [.writable]) fun _ ev held t _ found shows same => by
      rw [List.mem_singleton] at held
      subst held
      cases same
  have answers := amid (fun _ => []) fun _ ev held => by cases held
  change
    responses (step (reach State.init step cleanHandshake) killLine).2 ++
        responses
          (if 0 ∈ ([] : List Nat) then
            (step (step (step (reach State.init step cleanHandshake) killLine).1 .writable).1
                (.answered (.call 0) .done {})).2
          else []) =
      _ at writes
  change
    responses (step (reach State.init step cleanHandshake) killLine).2 ++
        responses
          (if 0 ∈ l ++ tickets (step (reach State.init step cleanHandshake) killLine).2 then
            (step (step (reach State.init step cleanHandshake) killLine).1
                (.answered (.call 0) .done {})).2
          else []) =
      _ at answers
  simp only [held, ↓reduceIte, zero, answered, List.nil_append] at answers
  simp only [List.not_mem_nil, ↓reduceIte, zero, List.nil_append] at writes
  have both := writes.trans answers.symm
  simp [responses] at both

/-- **A connection that holds the tickets of its latest line alone does not speak JSON-RPC as
`IsJsonRpc` says**: after `leanvim`'s handshake, a kill answered after a second kill gets no
response, though answered at once it gets one. -/
theorem IsJsonRpc.rejects_unpipelined :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.unpipelined impl) Terminal.Mediation.versionNumber
        cli := by
  intro h
  have line := h.2.2.2.2.1 cleanHandshake (.ok killValue) (fun _ => (.done, {})) [0]
  generalize hp :
    reach (Machine.unpipelined impl).init (Machine.unpipelined impl).step cleanHandshake = p at line
  obtain ⟨s, l⟩ := p
  have hs : s = reach State.init step cleanHandshake :=
    (congrArg Prod.fst hp).symm.trans (unpipelined_reach _)
  subst hs
  obtain ⟨e, he, ht, hr, calls⟩ :=
    kill_step (reach State.init step cleanHandshake)
      (by
        rw [reach_cleanHandshake]; rfl)
  obtain ⟨e', he', ht', -, -⟩ :=
    kill_step (step (reach State.init step cleanHandshake) killLine).1
      (by
        rw [killed_reach, reach_killed]; rfl)
  obtain ⟨out, answered⟩ := kill_answered
  have performs :
    ∀ x,
      x ∈ (step (reach State.init step cleanHandshake) killLine).2 →
        ∃ t method request input client, x = .perform (.call t) method request input client := by
    rw [he]
    exact calls
  have noStream :
    ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
      Effect.perform (.stream id) method request input client ∉
        (step (reach State.init step cleanHandshake) killLine).2 := by
    intro id method request input client held
    obtain ⟨_, _, _, _, _, same⟩ := performs _ held
    cases same
  have noRelay :
    ∀ (key asker : Id) (messages : List Session.Wire.Msg),
      Effect.relay key (some asker) messages ∉
          (step (reach State.init step cleanHandshake) killLine).2 ∧
        Effect.forward key (some asker) messages ∉
          (step (reach State.init step cleanHandshake) killLine).2 := by
    intro key asker messages
    refine ⟨fun held => ?_, fun held => ?_⟩ <;> obtain ⟨_, _, _, _, _, same⟩ := performs _ held <;>
      cases same
  have perm : [0].Perm (tickets (step (reach State.init step cleanHandshake) killLine).2) := by
    rw [he, ht, reach_cleanHandshake]
  obtain ⟨-, amid⟩ := line noStream noRelay perm
  have zero : responses (step (reach State.init step cleanHandshake) killLine).2 = [] := by
    rw [he]
    exact hr
  have first : tickets (step (reach State.init step cleanHandshake) killLine).2 = [0] := by
    rw [he, ht, reach_cleanHandshake]
  have second :
    tickets (step (step (reach State.init step cleanHandshake) killLine).1 killLine).2 = [1] := by
    rw [he', ht', killed_reach, reach_killed]
  have pipelined :=
    amid (fun _ => [killLine]) fun _ ev held t _ found shows same => by
      rw [List.mem_singleton] at held
      subst held
      cases same
  have answers := amid (fun _ => []) fun _ ev held => by cases held
  change
    responses (step (reach State.init step cleanHandshake) killLine).2 ++
        responses
          (if
              0 ∈
                if
                    tickets
                        (step (step (reach State.init step cleanHandshake) killLine).1 killLine).2 =
                      [] then
                  if tickets (step (reach State.init step cleanHandshake) killLine).2 = [] then l
                  else tickets (step (reach State.init step cleanHandshake) killLine).2
                else
                  tickets
                    (step (step (reach State.init step cleanHandshake) killLine).1 killLine).2 then
            (step (step (step (reach State.init step cleanHandshake) killLine).1 killLine).1
                (.answered (.call 0) .done {})).2
          else []) =
      _ at pipelined
  change
    responses (step (reach State.init step cleanHandshake) killLine).2 ++
        responses
          (if
              0 ∈
                if tickets (step (reach State.init step cleanHandshake) killLine).2 = [] then l
                else tickets (step (reach State.init step cleanHandshake) killLine).2 then
            (step (step (reach State.init step cleanHandshake) killLine).1
                (.answered (.call 0) .done {})).2
          else []) =
      _ at answers
  simp only [first, second, zero, answered, List.nil_append, reduceCtorEq, ↓reduceIte,
    List.mem_singleton] at answers pipelined
  have both := pipelined.trans answers.symm
  simp [responses] at both

/-- **A connection that writes nothing once its input ended does not speak JSON-RPC as `IsJsonRpc`
says**: after `leanvim`'s handshake, a kill answered after the input's end gets no response, though
answered at once it gets one. -/
theorem IsJsonRpc.rejects_exitsAtEnd :
    ¬IsJsonRpc json ExactJSON.readSpec (Machine.exitsAtEnd impl) Terminal.Mediation.versionNumber
        cli := by
  intro h
  have line := h.2.2.2.2.1 cleanHandshake (.ok killValue) (fun _ => (.done, {})) [0]
  have same :
    reach (Machine.exitsAtEnd impl).init (Machine.exitsAtEnd impl).step cleanHandshake =
      (reach State.init step cleanHandshake, false) :=
    rfl
  rw [same] at line
  obtain ⟨e, he, ht, hr, calls⟩ :=
    kill_step (reach State.init step cleanHandshake)
      (by
        rw [reach_cleanHandshake]; rfl)
  obtain ⟨out, answered⟩ := kill_answered
  have performs :
    ∀ x,
      x ∈ (step (reach State.init step cleanHandshake) killLine).2 →
        ∃ t method request input client, x = .perform (.call t) method request input client := by
    rw [he]
    exact calls
  have noStream :
    ∀ (id : Id) (method : String) (request : Api.Request) (input : List UInt8) (client : String),
      Effect.perform (.stream id) method request input client ∉
        (step (reach State.init step cleanHandshake) killLine).2 := by
    intro id method request input client held
    obtain ⟨_, _, _, _, _, same⟩ := performs _ held
    cases same
  have noRelay :
    ∀ (key asker : Id) (messages : List Session.Wire.Msg),
      Effect.relay key (some asker) messages ∉
          (step (reach State.init step cleanHandshake) killLine).2 ∧
        Effect.forward key (some asker) messages ∉
          (step (reach State.init step cleanHandshake) killLine).2 := by
    intro key asker messages
    refine ⟨fun held => ?_, fun held => ?_⟩ <;> obtain ⟨_, _, _, _, _, same⟩ := performs _ held <;>
      cases same
  have perm : [0].Perm (tickets (step (reach State.init step cleanHandshake) killLine).2) := by
    rw [he, ht, reach_cleanHandshake]
  obtain ⟨-, amid⟩ := line noStream noRelay perm
  have zero : responses (step (reach State.init step cleanHandshake) killLine).2 = [] := by
    rw [he]
    exact hr
  have writes :=
    amid (fun _ => [.ended]) fun _ ev held t _ found shows same => by
      rw [List.mem_singleton] at held
      subst held
      cases same
  have answers := amid (fun _ => []) fun _ ev held => by cases held
  change
    responses (step (reach State.init step cleanHandshake) killLine).2 ++
        responses ([] : List Effect) =
      _ at writes
  change
    responses (step (reach State.init step cleanHandshake) killLine).2 ++
        responses
          (step (step (reach State.init step cleanHandshake) killLine).1
              (.answered (.call 0) .done {})).2 =
      _ at answers
  simp only [zero, answered, List.nil_append] at answers
  simp only [zero, List.nil_append] at writes
  have both := writes.trans answers.symm
  simp [responses] at both

end Linger.App.Serve
