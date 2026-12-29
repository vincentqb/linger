module

public import Linger.App.CoreSpec.Relay
import all Linger.App.CoreCode.Relay

namespace Linger.App.Serve

theorem relay_S : relay.S = Relay.Held := rfl

theorem relay_step : relay.step = Relay.Held.step := rfl

theorem relay_next : relay.next = Relay.Held.next := rfl

theorem relay_reads : relay.reads = Relay.Held.reads := rfl

theorem relay_holds : relay.holds = Relay.Held.bytes := rfl

theorem relay_unsent : relay.unsent = Relay.Held.unsent := rfl

end Linger.App.Serve

namespace Linger.App.Serve.Relay

def Held.ledger (h : Held) : Ledger :=
  { waits := h.waits, admitted := h.admitted, left := h.left, stopped := h.stopped,
    unsent := h.unsent }

def Held.Counts (h : Held) : Prop := h.bytes = h.ledger.holds

theorem Held.next_some {h : Held} {read : List UInt8} (next : h.next = some read) :
    ∃ rest, h.waits = read :: rest := by
  simp only [Held.next] at next
  split at next
  · cases waits : h.waits with
    | nil => simp [waits] at next
    | cons first rest => exact ⟨rest, by simpa [waits] using next⟩
  · cases next

theorem Held.step_ledger {h : Held} (counts : h.Counts) (event : Event) :
    (h.step event).ledger = h.ledger.after event ∧ (h.step event).Counts := by
  cases event with
  | typed read =>
    by_cases closed : (h.left || h.stopped) = true
    · simpa [Held.step, Held.ledger, Ledger.after, Held.Counts, Ledger.holds, closed] using counts
    · simp only [Held.Counts, Ledger.holds, Held.ledger] at counts
      simp [Held.step, Held.ledger, Ledger.after, Held.Counts, Ledger.holds, closed, counts]
  | admitted => exact ⟨rfl, counts⟩
  | wrote =>
    cases next : h.next with
    | none =>
      have ledgerNext : h.ledger.next = none := next
      have after : h.ledger.after .wrote = h.ledger := by simp [Ledger.after, ledgerNext]
      have step : h.step .wrote = h := by simp [Held.step, next]
      rw [step, after]
      exact ⟨rfl, counts⟩
    | some read =>
      have ledgerNext : h.ledger.next = some read := next
      have after : h.ledger.after .wrote = { h.ledger with waits := h.ledger.waits.tail } := by
        simp [Ledger.after, ledgerNext]
      have step :
        h.step .wrote =
          { h with
            waits := h.waits.tail, bytes := h.bytes - read.length } := by
        simp [Held.step, next]
      rw [step, after]
      refine ⟨rfl, ?_⟩
      obtain ⟨rest, waits⟩ := Held.next_some next
      simp only [Held.Counts, Ledger.holds, Held.ledger] at counts ⊢
      rw [waits] at counts ⊢
      simp only [List.map_cons, List.sum_cons, List.tail_cons] at counts ⊢
      omega
  | left => exact ⟨rfl, counts⟩
  | stopped =>
    simp only [Held.Counts] at counts
    simp [Held.step, Held.ledger, Ledger.after, Held.Counts, Ledger.holds, counts]

theorem Held.foldl_ledger (events : List Event) :
    ∀ h : Held,
      h.Counts →
        (events.foldl Held.step h).ledger = events.foldl Ledger.after h.ledger ∧
          (events.foldl Held.step h).Counts := by
  induction events with
  | nil => exact fun _ counts => ⟨rfl, counts⟩
  | cons event events ih =>
    intro h counts
    have stepped := Held.step_ledger counts event
    simpa [List.foldl_cons, stepped.1] using ih (h.step event) stepped.2

theorem after_ledger (events : List Event) :
    Held.ledger (relay.after events) = Ledger.of events ∧ Held.Counts (relay.after events) :=
  Held.foldl_ledger events {} rfl

def Held.Sound (h : Held) (rest : List UInt8) : Prop :=
  h.Counts ∧ rest.length = h.unsent ∧ (h.left = false → h.stopped = false → rest = [])

theorem Held.step_sound {h : Held} {rest : List UInt8} (sound : h.Sound rest) (event : Event) :
    ∃ after : List UInt8,
      (h.step event).Sound after ∧
        h.waits.flatten ++ rest ++ event.bytes =
          (if event = .wrote then h.next.getD [] else []) ++ (h.step event).waits.flatten ++
            after := by
  obtain ⟨counts, length, open_⟩ := sound
  have stepped := Held.step_ledger counts event
  cases event with
  | typed read =>
    by_cases closed : (h.left || h.stopped) = true
    · refine ⟨rest ++ read, ⟨stepped.2, ?_, ?_⟩, ?_⟩
      · simp [Held.step, closed, length]
      · intro left stopped
        simp [Held.step, closed] at left stopped
        simp [left, stopped] at closed
      · simp [Held.step, closed, Event.bytes]
    · have none : rest = [] := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at closed
        exact open_ closed.1 closed.2
      subst none
      refine ⟨[], ⟨stepped.2, ?_, fun _ _ => rfl⟩, ?_⟩
      · simpa [Held.step, closed] using length
      · simp [Held.step, closed, Event.bytes]
  | admitted => exact ⟨rest, ⟨stepped.2, length, open_⟩, by simp [Held.step, Event.bytes]⟩
  | wrote =>
    cases next : h.next with
    | none =>
      refine ⟨rest, ⟨stepped.2, ?_, ?_⟩, ?_⟩
      · simpa [Held.step, next] using length
      · simpa [Held.step, next] using open_
      · simp [Held.step, next, Event.bytes]
    | some read =>
      obtain ⟨tail, waits⟩ := Held.next_some next
      refine ⟨rest, ⟨stepped.2, ?_, ?_⟩, ?_⟩
      · simpa [Held.step, next] using length
      · simpa [Held.step, next] using open_
      · simp [Held.step, next, Event.bytes, waits]
  | left =>
    refine ⟨rest, ⟨stepped.2, length, ?_⟩, by simp [Held.step, Event.bytes]⟩
    intro left
    simp [Held.step] at left
  | stopped =>
    refine ⟨h.waits.flatten ++ rest, ⟨stepped.2, ?_, ?_⟩, ?_⟩
    · simp only [Held.Counts, Ledger.holds, Held.ledger] at counts
      simp [Held.step, List.length_flatten, length, counts, Nat.add_comm]
    · intro _ stopped
      simp [Held.step] at stopped
    · simp [Held.step, Event.bytes]

theorem Held.foldl_sound (events : List Event) :
    ∀ (h : Held) (rest : List UInt8),
      h.Sound rest →
        ∃ after : List UInt8,
          (events.foldl Held.step h).Sound after ∧
            h.waits.flatten ++ rest ++ typed events =
              relay.wrote h events ++ (events.foldl Held.step h).waits.flatten ++ after := by
  induction events with
  | nil => exact fun h rest sound => ⟨rest, sound, by simp [typed, Machine.wrote]⟩
  | cons event events ih =>
    intro h rest sound
    obtain ⟨between, stepped, first⟩ := Held.step_sound sound event
    obtain ⟨after, ended, then_⟩ := ih (h.step event) between stepped
    refine ⟨after, ended, ?_⟩
    have typed_cons : typed (event :: events) = event.bytes ++ typed events := by simp [typed]
    have wrote_cons :
      relay.wrote h (event :: events) =
        (if event = .wrote then h.next.getD [] else []) ++ relay.wrote (h.step event) events :=
      rfl
    rw [typed_cons, wrote_cons, ← List.append_assoc, first, List.foldl_cons]
    simp only [List.append_assoc] at then_ ⊢
    rw [then_]

theorem relay_told : Told relay := by
  refine ⟨fun events => ?_, fun events => ?_, fun events => ?_, fun events => ?_⟩
  · obtain ⟨ledger, counts⟩ := after_ledger events
    exact
      ⟨congrArg Ledger.next ledger, congrArg Ledger.reads ledger, counts.trans (by rw [ledger]),
        congrArg Ledger.unsent ledger⟩
  · obtain ⟨after, _, whole⟩ := Held.foldl_sound events {} [] ⟨rfl, rfl, fun _ _ => rfl⟩
    exact
      ⟨(List.foldl Held.step {} events).waits.flatten ++ after,
        (List.append_assoc ..).symm.trans whole.symm⟩
  · obtain ⟨after, ⟨counts, length, _⟩, whole⟩ :=
      Held.foldl_sound events {} [] ⟨rfl, rfl, fun _ _ => rfl⟩
    have lengths := congrArg List.length whole
    simp only [Held.Counts, Ledger.holds, Held.ledger] at counts
    simp only [List.flatten_nil, List.nil_append, List.append_nil, List.length_append,
      List.length_flatten] at lengths
    change
      (typed events).length =
        (relay.wrote ({} : Held) events).length + (List.foldl Held.step {} events).bytes +
          (List.foldl Held.step {} events).unsent
    rw [lengths, counts, length]
  · simp [Machine.after, List.foldl_append, relay, Held.step]

theorem rejects_untold : ¬Told (Machine.untold relay) := fun told => by
  have counted := (told.1 [.typed [0], .stopped]).2.2.2
  revert counted
  decide

theorem rejects_eager : ¬Told (Machine.eager relay) := fun told => by
  have next := (told.1 [.typed [0]]).1
  revert next
  decide

theorem rejects_greedy : ¬Told (Machine.greedy relay) := fun told => by
  have reads := (told.1 [.left]).2.1
  revert reads
  decide

theorem rejects_idle : ¬Told (Machine.idle relay) := fun told => by
  have next := (told.1 [.typed [0], .admitted]).1
  revert next
  decide

theorem rejects_hasty : ¬Told (Machine.hasty relay) := fun told => by
  have holds := (told.1 [.typed [0], .left]).2.2.1
  simp [Machine.hasty, Machine.after, relay, Held.step, Ledger.of, Ledger.after,
    Ledger.holds] at holds

theorem rejects_skipping : ¬Told (Machine.skipping relay) := fun told => by
  have holds := (told.1 [.typed [0], .typed [1], .admitted, .wrote]).2.2.1
  simp [Machine.skipping, Machine.after, relay, Held.step, Held.next, Ledger.of, Ledger.after,
    Ledger.next, Ledger.holds] at holds

end Linger.App.Serve.Relay
