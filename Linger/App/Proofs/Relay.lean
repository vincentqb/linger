module

public import Linger.App.CoreSpec.Relay
import all Linger.App.CoreCode.Relay

/-! # What is typed at a remote attach is written its host or told

linger's relay holds what the spec's ledger does after every history, with the bytes of the reads
that wait counted as it goes (`Held.Counts`), so that the read it writes next, whether it reads its
client's line and its two counts are the ledger's; what it wrote the host, what waits and what it
counted are what was typed, in that order (`Held.Sound`); and its wrong forms each differ from the
ledger at a history (`remote_typed_told` and its kills). Each field of the bundle is the function
of its name, by which the proofs of the headline that states it read the bundle. -/

namespace Linger.App.Serve

/-- linger's relay holds a `Relay.Held`. -/
theorem relay_S : relay.S = Relay.Held := rfl

/-- linger's relay steps as `Relay.Held.step` does. -/
theorem relay_step : relay.step = Relay.Held.step := rfl

/-- linger's relay writes the host next the read `Relay.Held.next` gives. -/
theorem relay_next : relay.next = Relay.Held.next := rfl

/-- linger's relay reads its client's line while `Relay.Held.reads` says so. -/
theorem relay_reads : relay.reads = Relay.Held.reads := rfl

/-- linger's relay has yet to write the host the bytes `Relay.Held.bytes` counts. -/
theorem relay_holds : relay.holds = Relay.Held.bytes := rfl

/-- linger's relay will never write the host the bytes `Relay.Held.unsent` counts. -/
theorem relay_unsent : relay.unsent = Relay.Held.unsent := rfl

end Linger.App.Serve

namespace Linger.App.Serve.Relay

/-- The ledger a relay's state stands for. -/
def Held.ledger (h : Held) : Ledger :=
  { waits := h.waits, admitted := h.admitted, left := h.left, stopped := h.stopped,
    unsent := h.unsent }

/-- A relay's state counts the bytes of the reads that wait. -/
def Held.Counts (h : Held) : Prop := h.bytes = h.ledger.holds

/-- The read a relay writes next is the first of those that wait. -/
theorem Held.next_some {h : Held} {read : List UInt8} (next : h.next = some read) :
    ∃ rest, h.waits = read :: rest := by
  simp only [Held.next] at next
  split at next
  · cases waits : h.waits with
    | nil => simp [waits] at next
    | cons first rest => exact ⟨rest, by simpa [waits] using next⟩
  · cases next

/-- **A step of linger's relay is the ledger's**, and counts the bytes of the reads that wait as
the state before did. -/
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

/-- **linger's relay holds the ledger of its history**, from any state that counts the bytes of
the reads that wait. -/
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

/-- **linger's relay holds the ledger of its history** (`Ledger.of`). -/
theorem after_ledger (events : List Event) :
    Held.ledger (relay.after events) = Ledger.of events ∧ Held.Counts (relay.after events) :=
  Held.foldl_ledger events {} rfl

/-- What a relay has yet to write and what it counted are the end of what was typed: it counts the
bytes of the reads that wait, `rest` is as long as its count, and it is empty while the client holds
its line and the transport takes. -/
def Held.Sound (h : Held) (rest : List UInt8) : Prop :=
  h.Counts ∧ rest.length = h.unsent ∧ (h.left = false → h.stopped = false → rest = [])

/-- **An event keeps what was typed in order**: what waited, what was counted and what the event
typed are what the relay wrote at it, what waits after it and what is counted then. -/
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

/-- **A history keeps what was typed in order**, from any state: what waited, what was counted and
what the history typed are what the relay wrote in it, what waits after it and what is counted
then. -/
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

/-- **What is typed at a remote attach is written its host, in order, or told**
(`remote_typed_told`), of linger's relay. -/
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

/-- **A relay that counts nothing of what it will never write** tells none of a read typed before
its transport stopped. -/
theorem rejects_untold : ¬Told (Machine.untold relay) := fun told => by
  have counted := (told.1 [.typed [0], .stopped]).2.2.2
  revert counted
  decide

/-- **A relay that writes before the host let its attach in** has a read to write as soon as one is
typed. -/
theorem rejects_eager : ¬Told (Machine.eager relay) := fun told => by
  have next := (told.1 [.typed [0]]).1
  revert next
  decide

/-- **A relay that reads however much waits** reads a line its client let go. -/
theorem rejects_greedy : ¬Told (Machine.greedy relay) := fun told => by
  have reads := (told.1 [.left]).2.1
  revert reads
  decide

/-- **A relay that writes nothing** has no read to write once the host let its attach in. -/
theorem rejects_idle : ¬Told (Machine.idle relay) := fun told => by
  have next := (told.1 [.typed [0], .admitted]).1
  revert next
  decide

/-- **A relay that gives up what waits as its client leaves** holds nothing of a read typed before
that. -/
theorem rejects_hasty : ¬Told (Machine.hasty relay) := fun told => by
  have holds := (told.1 [.typed [0], .left]).2.2.1
  simp [Machine.hasty, Machine.after, relay, Held.step, Ledger.of, Ledger.after,
    Ledger.holds] at holds

/-- **A relay that forgets the read behind each one it wrote** holds nothing of the second of two
reads once it wrote the first. -/
theorem rejects_skipping : ¬Told (Machine.skipping relay) := fun told => by
  have holds := (told.1 [.typed [0], .typed [1], .admitted, .wrote]).2.2.1
  simp [Machine.skipping, Machine.after, relay, Held.step, Held.next, Ledger.of, Ledger.after,
    Ledger.next, Ledger.holds] at holds

end Linger.App.Serve.Relay
