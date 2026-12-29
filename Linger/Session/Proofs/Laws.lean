module

public import Linger.Session.CoreSpec.Laws
public import Linger.Session.CoreSpec.Wrong.Hold
public import Os.WorldSpec

/-! # The four laws, of any parts that keep to their ledgers

The laws of `Linger/Session/CoreSpec/Laws.lean` follow from three headlines: a holder does what its
ledger says (`Hold.HolderExact`), a client does what its ledger says (`Attach.GoesOn`), and the end
of a worker costs the session nothing (`Hold.WorkersCostNothing`). Each law is proved here of any
holder, client and worker that meet those, and each kill of any that do, with the wrong part in
place of one. These statements read no implementation.

* `programUntouched_of_exact`: what a holder that keeps to its ledger does over a history is what
  the ledger says at each thing it hears (`trace_did`), of which the bytes given are those the
  thing brings and the asks those it asks (`does_given`, `does_asked`).
* `typedArrives_of_exact`: what a client that keeps to its ledger typed is what the ledger types
  (`wrote_typedOver`), and what such a holder gave of a line is what it heard typed on it
  (`gaveOn_typedOn`).
* `viewsTrue_of_exact`: such a holder tells a start as a worker comes, the ledger's
  (`did_starts`); a worker takes it up as the session all the rounds before led to (`resumed`);
  and what the rounds stepped only grows (`before_foldl`).
* `newestKept_of_exact`: what such a holder would tell a worker that came is what waits in its
  ledger (`owes_waiting`), whose last is what it read last (`keeps_last`); a round that takes all
  its worker was told has it tell all that waits (`does_round`), and a worker that was never late
  is told each thing as it is read (`does_read`), of a ledger sound over its history (`Sound`).
* `nothingWaitsBelow_of_exact`: what the two ledgers say at what is typed (`client_typed`,
  `does_typed`), and what the holder's reads and hears of a thing that is not its keyboard's
  (`hears_hear`), of its patience's end (`reads_late`) and of a thing it did not read
  (`reads_hear`).
* `noWorkerKeeps_of_exact`: what such a holder awaits is its ledger's wait, one exactly while the
  ledger awaits its worker (`wait_isSome`): what begins it (`wait_read`, `wait_opened`,
  `wait_needs`), what ends it (`wait_kept`, `wait_taken`, `wait_answered`), how long it lasts and
  what begins it anew (`wait_bounds`), and that a ledger ends a worker at a wait's end and never
  else (`does_silent`, `bury_silent`).
* Each kill is a short history on which its wrong part and the ledger differ. -/

public section

namespace Linger.Session.Laws

/-! ## Traces and lists -/

/-- A trace one event longer ends in the state that event leaves. -/
private theorem trace_snoc {S E F : Type} (step : S → E → S × List F) (s : S) (pre : List E)
    (e : E) : (trace step s (pre ++ [e])).1 = (step (trace step s pre).1 e).1 := by
  induction pre generalizing s with
  | nil => rfl
  | cons _ pre ih => exact ih _

/-- The bytes of a byte array that is empty: none. -/
private theorem bytes_of_empty {b : ByteArray} (none : b.isEmpty = true) : b.data.toList = [] := by
  have size : b.size = 0 := by simpa [ByteArray.isEmpty] using none
  exact List.eq_nil_of_length_eq_zero size

/-- What is left of sizes sums to no more than all of them. -/
private theorem sum_drop_le (sizes : List Nat) (n : Nat) : (sizes.drop n).sum ≤ sizes.sum := by
  induction sizes generalizing n with
  | nil => simp
  | cons a sizes ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.drop_succ_cons, List.sum_cons]
      exact Nat.le_trans (ih n) (Nat.le_add_left _ _)

/-- A key a person types. -/
private def key : ByteArray := ⟨#[97]⟩

private theorem key_full : key.isEmpty = false := rfl

private theorem key_bytes : key.data.toList = [97] := rfl

/-! ## A holder that keeps to its ledger -/

/-- What a holder that keeps to its ledger does over all it hears, from what its history came
to. -/
private def did (N : Hold.Notes) (l : Hold.Ledger) : List Hold.Event → List Hold.Effect
  | [] => []
  | e :: rest => l.does N e ++ did N (l.hear N e) rest

/-- What a history one thing longer comes to. -/
private theorem after_snoc (N : Hold.Notes) (exe : String) (own : Bool) (base : ByteArray)
    (heard : List Hold.Event) (e : Hold.Event) :
    Hold.Ledger.after N exe own base (heard ++ [e]) =
      (Hold.Ledger.after N exe own base heard).hear N e := by
  simp [Hold.Ledger.after]

/-- What a holder keeps once it heard one thing more. -/
private theorem holder_snoc (H : Hold.Holder) (exe : String) (own : Bool) (base : ByteArray)
    (heard : List Hold.Event) (e : Hold.Event) :
    H.after exe own base (heard ++ [e]) = (H.step (H.after exe own base heard) e).1 :=
  trace_snoc H.step _ heard e

/-- What a holder that keeps to its ledger does over what it hears next is what the ledger says at
each thing. -/
private theorem trace_did {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (pre post : List Hold.Event) :
    (trace H.step (H.after exe own base pre) post).2 =
      did N (Hold.Ledger.after N exe own base pre) post := by
  induction post generalizing pre with
  | nil => rfl
  | cons e post ih =>
    have rest := ih (pre ++ [e])
    rw [holder_snoc, after_snoc] at rest
    simp only [trace, did, rest, (exact.2.2 exe own base pre).2.2.2]

/-- What such a holder does over all it hears, from its beginning. -/
private theorem begin_did {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event) :
    (trace H.step (H.begin exe own base) heard).2 =
      did N (Hold.Ledger.begin exe own base) heard := trace_did exact exe own base [] heard

/-- What such a holder does at the first thing it hears. -/
private theorem begin_does {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (e : Hold.Event) :
    (H.step (H.begin exe own base) e).2 = (Hold.Ledger.begin exe own base).does N e :=
  (exact.2.2 exe own base []).2.2.2 e

/-- What a ledger does about its worker once one ended: it starts another, but of a session that is
over. -/
private theorem staffs_died (N : Hold.Notes) (l : Hold.Ledger) (soon : Bool) :
    l.staffs N (.died soon) =
      if l.over then []
      else [.run (l.hear N (.died soon)).next (l.hear N (.died soon)).failed] := rfl

/-- What a ledger does about its worker once a wait for it ended in silence: it ends the one it
awaits, but of a session that is over. -/
private theorem staffs_silent (N : Hold.Notes) (l : Hold.Ledger) :
    l.staffs N .silent = if l.awaits && !l.over then [.bury] else [] := rfl

/-! ## 1. The program -/

/-- The bytes that what a ledger does at a thing gives the program: those the thing brings. -/
private theorem does_given (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event) :
    (l.does N e).flatMap Hold.Effect.given = e.brings := by
  have told (words : List Hold.Told) :
    (words.map Hold.Effect.tell).flatMap Hold.Effect.given = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp [Hold.Effect.given])
  have answered (lines : List (Nat × Nat)) :
    (lines.map fun a => Hold.Effect.answer a.1 a.2).flatMap Hold.Effect.given = [] :=
    List.flatMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have asked (asks : List Hold.Ask) : (asks.map Hold.Effect.ask).flatMap Hold.Effect.given = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp [Hold.Effect.given])
  have staffed : (l.staffs N e).flatMap Hold.Effect.given = [] := by
    cases e with
    | died soon =>
      rewrite [staffs_died]
      split <;> rfl
    | said word => cases word <;> rfl
    | silent =>
      rewrite [staffs_silent]
      split <;> rfl
    | _ => rfl
  have gave (input : ByteArray) :
    (if input.isEmpty then [] else [Hold.Effect.give input]).flatMap Hold.Effect.given =
      input.data.toList := by
    cases none : input.isEmpty
    · simp [Hold.Effect.given]
    · simp [bytes_of_empty none]
  simp only [Hold.Ledger.does, List.flatMap_append, told, answered, staffed, List.append_nil,
    List.nil_append]
  cases e with
  | said word =>
    cases word with
    | round
      r =>
      show
        (r.asks.map Hold.Effect.ask ++
                if r.input.isEmpty then [] else [Hold.Effect.give r.input]).flatMap
            Hold.Effect.given =
          r.input.data.toList
      rewrite [List.flatMap_append, asked, gave]
      rfl
    | _ => rfl
  | typed line input => exact gave input
  | _ => rfl

/-- What what a ledger does at a thing asks of the program: what the thing asks. -/
private theorem does_asked (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event) :
    (l.does N e).flatMap Hold.Effect.asked = e.asks := by
  have told (words : List Hold.Told) :
    (words.map Hold.Effect.tell).flatMap Hold.Effect.asked = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp [Hold.Effect.asked])
  have answered (lines : List (Nat × Nat)) :
    (lines.map fun a => Hold.Effect.answer a.1 a.2).flatMap Hold.Effect.asked = [] :=
    List.flatMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have asks (asks : List Hold.Ask) :
    (asks.map Hold.Effect.ask).flatMap Hold.Effect.asked = asks := by
    induction asks with
    | nil => rfl
    | cons a asks ih => simpa [Hold.Effect.asked] using ih
  have staffed : (l.staffs N e).flatMap Hold.Effect.asked = [] := by
    cases e with
    | died soon =>
      rewrite [staffs_died]
      split <;> rfl
    | said word => cases word <;> rfl
    | silent =>
      rewrite [staffs_silent]
      split <;> rfl
    | _ => rfl
  have gave (input : ByteArray) :
    (if input.isEmpty then [] else [Hold.Effect.give input]).flatMap Hold.Effect.asked = [] := by
    split <;> rfl
  simp only [Hold.Ledger.does, List.flatMap_append, told, answered, staffed, List.append_nil,
    List.nil_append]
  cases e with
  | said word =>
    cases word with
    | round
      r =>
      show
        (r.asks.map Hold.Effect.ask ++
                if r.input.isEmpty then [] else [Hold.Effect.give r.input]).flatMap
            Hold.Effect.asked =
          r.asks
      rewrite [List.flatMap_append, asks, gave, List.append_nil]
      rfl
    | _ => rfl
  | typed line input => exact gave input
  | _ => rfl

/-- **Nothing touches a session's program but what is typed to it and what its rounds give and
ask**, of any holder that does what its ledger says (`Hold.HolderExact`). -/
theorem programUntouched_of_exact {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ProgramUntouched H := by
  intro exe own base heard
  have given (l : Hold.Ledger) (heard : List Hold.Event) :
    (did N l heard).flatMap Hold.Effect.given = heard.flatMap Hold.Event.brings := by
    induction heard generalizing l with
    | nil => rfl
    | cons e heard ih => simp only [did, List.flatMap_append, List.flatMap_cons, does_given, ih]
  have asked (l : Hold.Ledger) (heard : List Hold.Event) :
    (did N l heard).flatMap Hold.Effect.asked = heard.flatMap Hold.Event.asks := by
    induction heard generalizing l with
    | nil => rfl
    | cons e heard ih => simp only [did, List.flatMap_append, List.flatMap_cons, does_asked, ih]
  rw [begin_did exact]
  exact ⟨given _ heard, asked _ heard⟩

/-- What a holder that the program is untouched by does at the first thing it hears: it gives what
the thing brings and asks what it asks. -/
private theorem untouched_one {H : Hold.Holder} (untouched : ProgramUntouched H) (exe : String)
    (own : Bool) (base : ByteArray) (e : Hold.Event) :
    (H.step (H.begin exe own base) e).2.flatMap Hold.Effect.given = e.brings ∧
      (H.step (H.begin exe own base) e).2.flatMap Hold.Effect.asked = e.asks := by
  simpa [trace] using untouched exe own base [e]

/-- Nothing comes of what a filter keeps when nothing comes of each thing it keeps. -/
private theorem flatMap_filter_nil {α β : Type} (f : α → List β) (p : α → Bool) (l : List α)
    (none : ∀ a, p a = true → f a = []) : (l.filter p).flatMap f = [] :=
  List.flatMap_eq_nil_iff.mpr fun a mem => none a (List.mem_filter.mp mem).2

/-- `program_untouched` rejects a holder that does everything twice, of any that does what its
ledger says: the program is given a key twice. -/
theorem not_programUntouched_repeats {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬ProgramUntouched (Hold.Holder.repeats H) := by
  intro wrong
  have twice := (untouched_one wrong "" false .empty (.typed 0 key)).1
  have once := (untouched_one (programUntouched_of_exact exact) "" false .empty (.typed 0 key)).1
  simp only [Hold.Holder.repeats, List.flatMap_append, once] at twice
  simp [Hold.Event.brings, key_bytes] at twice

/-- `program_untouched` rejects a holder that hangs the program up once its worker ends, of any that
does what its ledger says: no round asked that. -/
theorem not_programUntouched_hangsUp {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬ProgramUntouched (Hold.Holder.hangsUp H) := by
  intro wrong
  have asked := (untouched_one wrong "" false .empty (.died false)).2
  have none := (untouched_one (programUntouched_of_exact exact) "" false .empty (.died false)).2
  simp only [Hold.Holder.hangsUp, List.flatMap_cons, none] at asked
  simp [Hold.Effect.asked, Hold.Event.asks] at asked

/-- `program_untouched` rejects a holder that never asks of the program what a round asks, whatever
holder it is otherwise: a round's stop is not asked. -/
theorem not_programUntouched_asksNothing (H : Hold.Holder) :
    ¬ProgramUntouched (Hold.Holder.asksNothing H) := by
  intro wrong
  have asked := (untouched_one wrong "" false .empty (.said (.round { asks := [.stop] }))).2
  rw [show
      ((Hold.Holder.asksNothing H).step ((Hold.Holder.asksNothing H).begin "" false .empty)
              (.said (.round { asks := [.stop] }))).2.flatMap
          Hold.Effect.asked =
        []
      from
      flatMap_filter_nil _ _ _
        (by
          intro eff keep;
          cases eff <;>
            first
            | rfl
            | cases keep)] at asked
  cases asked

/-- `program_untouched` rejects a holder that gives the program nothing, whatever holder it is
otherwise: a key typed is not given. -/
theorem not_programUntouched_givesNothing (H : Hold.Holder) :
    ¬ProgramUntouched (Hold.Holder.givesNothing H) := by
  intro wrong
  have given := (untouched_one wrong "" false .empty (.typed 0 key)).1
  rw [show
      ((Hold.Holder.givesNothing H).step ((Hold.Holder.givesNothing H).begin "" false .empty)
              (.typed 0 key)).2.flatMap
          Hold.Effect.given =
        []
      from
      flatMap_filter_nil _ _ _
        (by
          intro eff keep;
          cases eff <;>
            first
            | rfl
            | cases keep)] at given
  cases given

/-- `program_untouched` rejects a holder that gives the program nothing of what is typed, whatever
holder it is otherwise: a key typed is not given. -/
theorem not_programUntouched_typesNothing (H : Hold.Holder) :
    ¬ProgramUntouched (Hold.Holder.typesNothing H) := by
  intro wrong
  have given := (untouched_one wrong "" false .empty (.typed 0 key)).1
  cases given

/-- `program_untouched` rejects a holder that gives the program what is typed only while a worker is
here, whatever holder it is otherwise: a key typed before any worker came is not given. -/
theorem not_programUntouched_typesThroughWorkers (H : Hold.Holder) :
    ¬ProgramUntouched (Hold.Holder.typesThroughWorkers H) := by
  intro wrong
  have given := (untouched_one wrong "" false .empty (.typed 0 key)).1
  cases given

/-! ## 2. What is typed -/

/-- The effects of a trace, of its first event and of the rest. -/
private theorem trace_cons {S E F : Type} (step : S → E → S × List F) (s : S) (e : E)
    (rest : List E) :
    (trace step s (e :: rest)).2 = (step s e).2 ++ (trace step (step s e).1 rest).2 := rfl

/-- The bytes an effect of a client's types. -/
private def typing : Attach.Effect → List UInt8
  | .type bytes => bytes
  | .tell _ => []
  | .connect => []
  | .over _ => []

/-- The bytes of these keys. -/
private def keys (bytes : List UInt8) : ByteArray := ⟨bytes.toArray⟩

/-- What a client typed is what its effects type. -/
private theorem wrote_eq {P : Type} (C : Attach.Machine P) (s : C.S) (events : List Attach.Event) :
    C.wrote s events = (trace C.step s events).2.flatMap typing :=
  congrArg (fun f : Attach.Effect → List UInt8 => (trace C.step s events).2.flatMap f)
    (funext fun eff => by cases eff <;> rfl)

/-- What a client typed, of the first thing that became of it and of the rest. -/
private theorem wrote_cons {P : Type} (C : Attach.Machine P) (s : C.S) (e : Attach.Event)
    (rest : List Attach.Event) :
    C.wrote s (e :: rest) = (C.step s e).2.flatMap typing ++ C.wrote (C.step s e).1 rest := by
  simp only [wrote_eq, trace_cons, List.flatMap_append]

/-- What a client's ledger does at an event types what the ledger types there, when the event can
become of it. -/
private theorem does_typing {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (l : Attach.Ledger) (e : Attach.Event) :
    (l.does W see edge blank mode e).flatMap typing = if l.can e then l.types W mode e else [] := by
  have told (messages : List Wire.Msg) : (messages.map Attach.Effect.tell).flatMap typing = [] :=
    List.flatMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have typed (bytes : List UInt8) :
    (if bytes.isEmpty then [] else [Attach.Effect.type bytes]).flatMap typing = bytes := by
    cases bytes with
    | nil => rfl
    | cons b bytes => exact List.append_nil (b :: bytes)
  cases can : l.can e with
  | false => simp [Attach.Ledger.does, can]
  | true =>
    simp only [Attach.Ledger.does, can, ↓reduceIte, List.flatMap_append, told, typed]
    cases l.ends W e with
    | some why => simp [typing]
    | none => by_cases parted : e = .parted <;> simp [parted, typing]

/-- What a client keeps once one more thing became of it. -/
private theorem client_snoc {P : Type} (C : Attach.Machine P) (s : C.S) (pre : List Attach.Event)
    (e : Attach.Event) : C.after s (pre ++ [e]) = (C.step (C.after s pre) e).1 := by
  simp [Attach.Machine.after]

/-- What an attach came to once one more thing became of it. -/
private theorem ledger_snoc {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (cols rows : UInt32) (pre : List Attach.Event) (e : Attach.Event) :
    Attach.Ledger.of W see edge blank mode cols rows (pre ++ [e]) =
      (Attach.Ledger.of W see edge blank mode cols rows pre).after W see edge blank mode e := by
  simp [Attach.Ledger.of]

/-- What an attach types over what becomes of it, of the first thing and of the rest. -/
private theorem typedOver_cons {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (mode : Mode) (l : Attach.Ledger) (e : Attach.Event)
    (rest : List Attach.Event) :
    Attach.Ledger.typedOver W see edge blank mode l (e :: rest) =
      (if l.can e then l.types W mode e else []) ++
        Attach.Ledger.typedOver W see edge blank mode (l.after W see edge blank mode e) rest := rfl

/-- What a client that does what its ledger says types over what becomes of it next is what the
ledger types. -/
private theorem wrote_typedOver {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (goes : Attach.GoesOn W see edge blank C)
    (mode : Mode) (cols rows : UInt32) (pre post : List Attach.Event) :
    C.wrote (C.after (C.start mode cols rows) pre) post =
      Attach.Ledger.typedOver W see edge blank mode
        (Attach.Ledger.of W see edge blank mode cols rows pre) post := by
  induction post generalizing pre with
  | nil => rfl
  | cons e post ih =>
    have rest := ih (pre ++ [e])
    rewrite [client_snoc, ledger_snoc] at rest
    rewrite [wrote_cons, (goes.2 mode cols rows pre e).1, does_typing, rest, typedOver_cons]
    rfl

/-- What a holder gave of a line as it heard something typed, and after. -/
private theorem gaveOn_typed (H : Hold.Holder) (line : Nat) (s : H.State) (l : Nat)
    (input : ByteArray) (rest : List Hold.Event) :
    H.gaveOn line s (.typed l input :: rest) =
      (if l = line then (H.step s (.typed l input)).2.flatMap Hold.Effect.given else []) ++
        H.gaveOn line (H.step s (.typed l input)).1 rest := rfl

/-- What a holder heard typed on a line, of something typed and of the rest. -/
private theorem typedOn_typed (line l : Nat) (input : ByteArray) (rest : List Hold.Event) :
    Hold.typedOn line (.typed l input :: rest) =
      (if l = line then input.data.toList else []) ++ Hold.typedOn line rest := rfl

/-- What a holder that does what its ledger says gave the program of a line, over what it hears
next, is what it heard typed on it. -/
private theorem gaveOn_typedOn {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (line : Nat) (pre post : List Hold.Event) :
    H.gaveOn line (H.after exe own base pre) post = Hold.typedOn line post := by
  induction post generalizing pre with
  | nil => rfl
  | cons e post ih =>
    have rest := ih (pre ++ [e])
    rewrite [holder_snoc] at rest
    cases e with
    | typed l
      input =>
      rewrite [gaveOn_typed, typedOn_typed, rest, (exact.2.2 exe own base pre).2.2.2, does_given]
      rfl
    | _ => exact rest

/-- **All that is typed arrives, once and in order**, of any client and any holder that do what
their ledgers say (`Attach.GoesOn`, `Hold.HolderExact`), over a channel that keeps its bytes. -/
theorem typedArrives_of_exact {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} {N : Hold.Notes} {H : Hold.Holder}
    {read : List UInt8 → List UInt8} (kept : ∀ written, read written = written)
    (goes : Attach.GoesOn W see edge blank C) (exact : Hold.HolderExact N H) (mode : Mode)
    (cols rows : UInt32) (events : List Attach.Event) (exe : String) (own : Bool) (base : ByteArray)
    (heard : List Hold.Event) (line taken : Nat)
    (carried : Carried C read mode cols rows events heard line taken) :
    TypedArrives W see edge blank H mode cols rows events exe own base heard line taken := by
  have gave : H.gaveOn line (H.begin exe own base) heard = Hold.typedOn line heard :=
    gaveOn_typedOn exact exe own base line [] heard
  have wrote :
    C.wrote (C.start mode cols rows) events =
      Attach.Ledger.typedOver W see edge blank mode { size := (cols, rows) } events :=
    wrote_typedOver goes mode cols rows [] events
  have typed :
    Hold.typedOn line heard = read ((C.wrote (C.start mode cols rows) events).take taken) := carried
  show H.gaveOn line (H.begin exe own base) heard = _
  rw [gave, typed, kept, wrote]

/-- What a client that does what its ledger says types at an event, after what became of it: what
the ledger types there, when the event can become of it. -/
private theorem step_typing {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P} {edge : P → Bool}
    {blank : P} {C : Attach.Machine P} (goes : Attach.GoesOn W see edge blank C) (mode : Mode)
    (cols rows : UInt32) (events : List Attach.Event) (e : Attach.Event) :
    (C.step (C.after (C.start mode cols rows) events) e).2.flatMap typing =
      if (Attach.Ledger.of W see edge blank mode cols rows events).can e then
        (Attach.Ledger.of W see edge blank mode cols rows events).types W mode e
      else [] := by
  rewrite [(goes.2 mode cols rows events e).1]
  exact does_typing W see edge blank mode _ e

/-- A line carried the key a client that does what its ledger says typed. -/
private theorem carried_key {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P} {edge : P → Bool}
    {blank : P} {C : Attach.Machine P} (goes : Attach.GoesOn W see edge blank C) :
    Carried C id .writable 0 0 [.typed [97]] [.typed 0 key] 0 1 := by
  have typed : (C.step (C.start .writable 0 0) (.typed [97])).2.flatMap typing = [97] :=
    step_typing goes .writable 0 0 [] (.typed [97])
  show [97] = (C.wrote _ _).take 1
  rewrite [wrote_cons, typed]
  rfl

/-- What a ledger types as the first read of its connection offers a line: the line, unless
anything was typed before. -/
private theorem types_offer {W : Wire.Codec} {bytes line : List UInt8}
    (offered : Attach.said W [] bytes = [.offer line]) (l : Attach.Ledger)
    (fresh : l.reads = some []) :
    l.types W .writable (.heard bytes) = Offer.typed l.typed line := by
  show ((Attach.said W (l.reads.getD []) bytes).takeWhile _).flatMap _ = _
  rewrite [fresh]
  show ((Attach.said W [] bytes).takeWhile _).flatMap _ = _
  rewrite [offered]
  exact List.append_nil (Offer.typed l.typed line)

/-- `typed_arrives` rejects a client that types nothing while its connection holds what it has yet
to say, of any that does what its ledger says and whatever the holder: a key typed just after it
connected is typed by the ledger and not by it. -/
theorem not_typedArrives_typesOverWorker {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (H : Hold.Holder)
    (goes : Attach.GoesOn W see edge blank C) :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Carried (Attach.Machine.typesOverWorker C) read mode cols rows events heard line taken →
              TypedArrives W see edge blank H mode cols rows events exe own base heard line
                taken := by
  intro arrives
  have joined :
    ((Attach.Machine.typesOverWorker C).step
            ((Attach.Machine.typesOverWorker C).start .writable 0 0) .joined).2.flatMap
        typing =
      [] :=
    step_typing goes .writable 0 0 [] .joined
  have waits : C.waits (C.step (C.start .writable 0 0) .joined).1 = [.attach .writable 0 0] :=
    (goes.2 .writable 0 0 [.joined] .joined).2.1
  have typed :
    ((Attach.Machine.typesOverWorker C).step
          ((Attach.Machine.typesOverWorker C).step
              ((Attach.Machine.typesOverWorker C).start .writable 0 0) .joined).1
          (.typed [97])).2 =
      [] := by
    show (if (C.waits (C.step (C.start .writable 0 0) .joined).1).isEmpty then _ else []) = []
    rewrite [waits]
    rfl
  have carried :
    Carried (Attach.Machine.typesOverWorker C) id .writable 0 0 [.joined, .typed [97]] [] 0 1 := by
    show [] = ((Attach.Machine.typesOverWorker C).wrote _ _).take 1
    rewrite [wrote_cons, wrote_cons, joined, typed]
    rfl
  have wrong : ([] : List UInt8) = [97] :=
    arrives id (fun _ => rfl) .writable 0 0 [.joined, .typed [97]] "" false .empty [] 0 1 carried
  cases wrong

/-- `typed_arrives` rejects a client that types the line a resume offers though its person typed
before, of any client and holder that do what their ledgers say and any read that offers a line:
the program is given the line after the key, which the ledger does not type. -/
theorem not_typedArrives_overtypes {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} {N : Hold.Notes} {H : Hold.Holder}
    (goes : Attach.GoesOn W see edge blank C) (exact : Hold.HolderExact N H)
    {bytes line : List UInt8} (offered : Attach.said W [] bytes = [.offer line])
    (full : line ≠ []) :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Carried (Attach.Machine.overtypes C) read mode cols rows events heard line taken →
              TypedArrives W see edge blank H mode cols rows events exe own base heard line
                taken := by
  intro arrives
  cases line with
  | nil => exact full rfl
  | cons b
    rest =>
    have typed :
      ((Attach.Machine.overtypes C).step ((Attach.Machine.overtypes C).start .writable 0 0)
              (.typed [97])).2.flatMap
          typing =
        [97] :=
      step_typing goes .writable 0 0 [] (.typed [97])
    have joined :
      ((Attach.Machine.overtypes C).step
              ((Attach.Machine.overtypes C).step ((Attach.Machine.overtypes C).start .writable 0 0)
                  (.typed [97])).1
              .joined).2.flatMap
          typing =
        [] :=
      step_typing goes .writable 0 0 [] .joined
    have heard :
      ((Attach.Machine.overtypes C).step
              ((Attach.Machine.overtypes C).step
                  ((Attach.Machine.overtypes C).step
                      ((Attach.Machine.overtypes C).start .writable 0 0) (.typed [97])).1
                  .joined).1
              (.heard bytes)).2.flatMap
          typing =
        b :: rest := by
      show (C.step (C.after (C.start .writable 0 0) [.joined]) (.heard bytes)).2.flatMap typing = _
      rewrite [step_typing goes,
        types_offer offered (Attach.Ledger.of W see edge blank .writable 0 0 [.joined]) rfl]
      rfl
    have carried :
      Carried (Attach.Machine.overtypes C) id .writable 0 0 [.typed [97], .joined, .heard bytes]
        [.typed 0 (keys [97, b])] 0 2 := by
      show [97, b] = ((Attach.Machine.overtypes C).wrote _ _).take 2
      rewrite [wrote_cons, wrote_cons, wrote_cons, typed, joined, heard]
      rfl
    have over :
      Attach.Ledger.typedOver W see edge blank .writable { size := (0, 0) }
          [.typed [97], .joined, .heard bytes] =
        [97] := by
      rewrite [typedOver_cons, typedOver_cons, typedOver_cons,
        types_offer offered
          ((({ size := (0, 0) } : Attach.Ledger).after W see edge blank .writable
                (.typed [97])).after
            W see edge blank .writable .joined)
          rfl]
      rfl
    have gave : H.gaveOn 0 (H.begin "" false .empty) [.typed 0 (keys [97, b])] = [97, b] :=
      gaveOn_typedOn exact "" false .empty 0 [] _
    have arrived :
      H.gaveOn 0 (H.begin "" false .empty) [.typed 0 (keys [97, b])] =
        (Attach.Ledger.typedOver W see edge blank .writable { size := (0, 0) }
              [.typed [97], .joined, .heard bytes]).take
          2 :=
      arrives id (fun _ => rfl) .writable 0 0 [.typed [97], .joined, .heard bytes] "" false .empty
        [.typed 0 (keys [97, b])] 0 2 carried
    rewrite [gave, over] at arrived
    cases arrived

/-- `typed_arrives` rejects a client that types though it attached to look, of any client and
holder that do what their ledgers say: the program is given a key the ledger does not type. -/
theorem not_typedArrives_typesLooking {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} {N : Hold.Notes} {H : Hold.Holder}
    (goes : Attach.GoesOn W see edge blank C) (exact : Hold.HolderExact N H) :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Carried (Attach.Machine.typesLooking C) read mode cols rows events heard line taken →
              TypedArrives W see edge blank H mode cols rows events exe own base heard line
                taken := by
  intro arrives
  have typed :
    ((Attach.Machine.typesLooking C).step ((Attach.Machine.typesLooking C).start .readOnly 0 0)
            (.typed [97])).2.flatMap
        typing =
      [97] :=
    step_typing goes .writable 0 0 [] (.typed [97])
  have carried :
    Carried (Attach.Machine.typesLooking C) id .readOnly 0 0 [.typed [97]] [.typed 0 key] 0 1 := by
    show [97] = ((Attach.Machine.typesLooking C).wrote _ _).take 1
    rewrite [wrote_cons, typed]
    rfl
  have gave : H.gaveOn 0 (H.begin "" false .empty) [.typed 0 key] = [97] :=
    gaveOn_typedOn exact "" false .empty 0 [] _
  have arrived : H.gaveOn 0 (H.begin "" false .empty) [.typed 0 key] = [] :=
    arrives id (fun _ => rfl) .readOnly 0 0 [.typed [97]] "" false .empty [.typed 0 key] 0 1 carried
  rewrite [gave] at arrived
  cases arrived

/-- `typed_arrives` rejects a holder that gives the program nothing of what is typed, of any client
that does what its ledger says: a key its line carried is not given. -/
theorem not_typedArrives_typesNothing {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (H : Hold.Holder)
    (goes : Attach.GoesOn W see edge blank C) :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Carried C read mode cols rows events heard line taken →
              TypedArrives W see edge blank (Hold.Holder.typesNothing H) mode cols rows events exe
                own base heard line taken := by
  intro arrives
  have wrong : ([] : List UInt8) = [97] :=
    arrives id (fun _ => rfl) .writable 0 0 [.typed [97]] "" false .empty [.typed 0 key] 0 1
      (carried_key goes)
  cases wrong

/-- `typed_arrives` rejects a holder that gives the program what is typed only while a worker is
here, of any client that does what its ledger says: a key its line carried before any worker came
is not given. -/
theorem not_typedArrives_typesThroughWorkers {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (H : Hold.Holder)
    (goes : Attach.GoesOn W see edge blank C) :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Carried C read mode cols rows events heard line taken →
              TypedArrives W see edge blank (Hold.Holder.typesThroughWorkers H) mode cols rows
                events exe own base heard line taken := by
  intro arrives
  have wrong : ([] : List UInt8) = [97] :=
    arrives id (fun _ => rfl) .writable 0 0 [.typed [97]] "" false .empty [.typed 0 key] 0 1
      (carried_key goes)
  cases wrong

/-- `typed_arrives` rejects a holder that does everything twice, of any client and holder that do
what their ledgers say: a key its line carried is given twice. -/
theorem not_typedArrives_repeats {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} {N : Hold.Notes} {H : Hold.Holder}
    (goes : Attach.GoesOn W see edge blank C) (exact : Hold.HolderExact N H) :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Carried C read mode cols rows events heard line taken →
              TypedArrives W see edge blank (Hold.Holder.repeats H) mode cols rows events exe own
                base heard line taken := by
  intro arrives
  have once :
    (H.step (H.begin "" false .empty) (.typed 0 key)).2.flatMap Hold.Effect.given = [97] := by
    rewrite [begin_does exact, does_given]
    rfl
  have twice :
    ((H.step (H.begin "" false .empty) (.typed 0 key)).2 ++
              (H.step (H.begin "" false .empty) (.typed 0 key)).2).flatMap
          Hold.Effect.given ++
        [] =
      ([97] : List UInt8) :=
    arrives id (fun _ => rfl) .writable 0 0 [.typed [97]] "" false .empty [.typed 0 key] 0 1
      (carried_key goes)
  rewrite [List.flatMap_append, once] at twice
  cases twice

/-- `typed_arrives` applies: a line that carried nothing, of a client nothing became of. -/
theorem typedArrives_applies {P : Type} (C : Attach.Machine P) :
    ∃ (read : List UInt8 → List UInt8) (_ : Os.Channel.Kept read) (mode : Mode) (cols rows : UInt32)
      (events : List Attach.Event) (_exe : String) (_own : Bool) (_base : ByteArray) (heard :
      List Hold.Event) (line taken : Nat), Carried C read mode cols rows events heard line taken :=
  ⟨id, fun _ => rfl, .writable, 0, 0, [], "", false, .empty, [], 0, 0, rfl⟩

/-! ## 3. What is shown -/

/-- The start an effect of a holder's tells its worker, when it tells one. -/
private def startOf : Hold.Effect → Option Hold.Start
  | .tell (.start start) => some start
  | _ => none

/-- The starts a holder told its workers are those its effects tell. -/
private theorem starts_eq (H : Hold.Holder) (s : H.State) (heard : List Hold.Event) :
    H.starts s heard = (trace H.step s heard).2.filterMap startOf :=
  congrArg (fun f : Hold.Effect → Option Hold.Start => (trace H.step s heard).2.filterMap f)
    (funext fun eff => by
      cases eff with
      | tell word => cases word <;> rfl
      | _ => rfl)

/-- Whether a thing a holder hears is a worker that comes. -/
private def comes : Hold.Event → Bool
  | .said (.here _) => true
  | _ => false

/-- What a holder's history had come to each time a worker came, over what it hears next. -/
private def cames (N : Hold.Notes) (l : Hold.Ledger) : List Hold.Event → List Hold.Ledger
  | [] => []
  | e :: rest => (if comes e then [l] else []) ++ cames N (l.hear N e) rest

/-- The start that what a ledger does at a thing tells: the ledger's, as a worker comes. -/
private theorem does_startOf (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event) :
    (l.does N e).filterMap startOf = (if comes e then [l] else []).map Hold.Ledger.start := by
  have items (events : List Session.Event) :
    ((events.map fun e => Hold.Told.item (N.note [e])).map Hold.Effect.tell).filterMap startOf =
      [] :=
    List.filterMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨told, inner, rfl⟩ := List.mem_map.mp mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inner
      rfl
  have answered (lines : List (Nat × Nat)) :
    (lines.map fun a => Hold.Effect.answer a.1 a.2).filterMap startOf = [] :=
    List.filterMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have asked (asks : List Hold.Ask) : (asks.map Hold.Effect.ask).filterMap startOf = [] :=
    List.filterMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  have given (input : ByteArray) :
    (if input.isEmpty then [] else [Hold.Effect.give input]).filterMap startOf = [] := by
    split <;> rfl
  have gave : (Hold.Ledger.gives e).filterMap startOf = [] := by
    cases e with
    | said word =>
      cases word with
      | round
        r =>
        show
          (r.asks.map Hold.Effect.ask ++
                  if r.input.isEmpty then [] else [Hold.Effect.give r.input]).filterMap
              startOf =
            []
        rewrite [List.filterMap_append, asked, given]
        rfl
      | _ => rfl
    | typed line input => exact given input
    | _ => rfl
  have staffed : (l.staffs N e).filterMap startOf = [] := by
    cases e with
    | died soon =>
      rewrite [staffs_died]
      split <;> rfl
    | said word => cases word <;> rfl
    | silent =>
      rewrite [staffs_silent]
      split <;> rfl
    | _ => rfl
  have told :
    ((l.tells N e).map Hold.Effect.tell).filterMap startOf =
      (if comes e then [l] else []).map Hold.Ledger.start := by
    cases e with
    | read
      item =>
      show ((if l.talking && !l.late then _ else []).map Hold.Effect.tell).filterMap startOf = []
      split
      · exact items [item]
      · rfl
    | said word =>
      cases word with
      | here exe => exact congrArg (l.start :: ·) (items l.waiting)
      | round
        r =>
        show ((if l.flushes N r then _ else []).map Hold.Effect.tell).filterMap startOf = []
        split
        · exact items l.untold
        · rfl
      | _ => rfl
    | took
      bytes =>
      show
        ((if l.talking && (l.queue.take bytes).contains false then _ else []).map
                Hold.Effect.tell).filterMap
            startOf =
          []
      split <;> rfl
    | opened
      line =>
      show ((if l.nudges (.opened line) then _ else []).map Hold.Effect.tell).filterMap startOf = []
      split <;> rfl
    | _ => rfl
  simp only [Hold.Ledger.does, List.filterMap_append, told, gave, answered, staffed,
    List.append_nil]

/-- The starts that what a holder that keeps to its ledger does tells: the ledger's, each time a
worker came. -/
private theorem did_starts (N : Hold.Notes) (l : Hold.Ledger) (heard : List Hold.Event) :
    (did N l heard).filterMap startOf = (cames N l heard).map Hold.Ledger.start := by
  induction heard generalizing l with
  | nil => rfl
  | cons e heard ih =>
    simp only [did, cames, List.filterMap_append, List.map_append, does_startOf, ih]

/-- The times a worker came over a history and over what follows it. -/
private theorem cames_append (N : Hold.Notes) (l : Hold.Ledger) (pre post : List Hold.Event) :
    cames N l (pre ++ post) = cames N l pre ++ cames N (pre.foldl (Hold.Ledger.hear N) l) post := by
  induction pre generalizing l with
  | nil => rfl
  | cons e pre ih => simp only [List.cons_append, cames, ih, List.foldl_cons, List.append_assoc]

/-- Each time a worker came, a holder's history had come to what a part of it comes to. -/
private theorem cames_part (N : Hold.Notes) (l : Hold.Ledger) (post : List Hold.Event)
    (came : Hold.Ledger) (mem : came ∈ cames N l post) :
    ∃ pre suf, post = pre ++ suf ∧ came = pre.foldl (Hold.Ledger.hear N) l := by
  induction post generalizing l with
  | nil =>
    have none : came ∈ ([] : List Hold.Ledger) := mem
    cases none
  | cons e post
    ih =>
    have mem' : came ∈ (if comes e then [l] else []) ++ cames N (l.hear N e) post := mem
    rcases List.mem_append.mp mem' with here | later
    · have same : came = l := by
        split at here
        · exact List.mem_singleton.mp here
        · cases here
      exact ⟨[], e :: post, rfl, same⟩
    · obtain ⟨pre, suf, parts, eq⟩ := ih (l.hear N e) later
      exact ⟨e :: pre, suf, congrArg (e :: ·) parts, eq⟩

/-- The notes of a holder's history only grow. -/
private theorem noted_hear (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event) :
    l.noted <+: (l.hear N e).noted := by
  cases e with
  | said word =>
    cases word with
    | round r =>
      show l.noted <+: if r.note.isEmpty then l.noted else l.noted ++ [r.note]
      split
      · exact List.prefix_refl _
      · exact List.prefix_append _ _
    | _ => exact List.prefix_refl _
  | _ => exact List.prefix_refl _

/-- All a session went through, by its holder's history: what each note holds, in order. -/
private theorem before_zero (N : Hold.Notes) (l : Hold.Ledger) :
    l.before N 0 = l.noted.flatMap fun note => (N.events note).getD [] := by
  simp [Hold.Ledger.before]

/-- All a session went through only grows as its holder hears a thing. -/
private theorem before_hear (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event) :
    l.before N 0 <+: (l.hear N e).before N 0 := by
  obtain ⟨more, grown⟩ := noted_hear N l e
  rewrite [before_zero, before_zero, ← grown, List.flatMap_append]
  exact List.prefix_append _ _

/-- All a session went through only grows over what its holder hears. -/
private theorem before_foldl (N : Hold.Notes) (l : Hold.Ledger) (heard : List Hold.Event) :
    l.before N 0 <+: (heard.foldl (Hold.Ledger.hear N) l).before N 0 := by
  induction heard generalizing l with
  | nil => exact List.prefix_refl _
  | cons e heard ih => exact (before_hear N l e).trans (ih (l.hear N e))

/-- All the session went through when a worker came holds what it went through before. -/
private theorem cames_from (N : Hold.Notes) (l : Hold.Ledger) (post : List Hold.Event)
    (came : Hold.Ledger) (mem : came ∈ cames N l post) :
    (l.before N 0).length ≤ (came.before N 0).length := by
  obtain ⟨pre, _, _, rfl⟩ := cames_part N l post came mem
  exact (before_foldl N l pre).length_le

/-- How much of what the session went through each worker that came was told never goes back. -/
private theorem seen_sorted (N : Hold.Notes) (l : Hold.Ledger) (post : List Hold.Event) :
    ((cames N l post).map fun came => (came.before N 0).length).Pairwise (· ≤ ·) := by
  induction post generalizing l with
  | nil => exact List.Pairwise.nil
  | cons e post
    ih =>
    show
      (((if comes e then [l] else []) ++ cames N (l.hear N e) post).map fun came =>
            (came.before N 0).length).Pairwise
        (· ≤ ·)
    split
    · show
        ((l.before N 0).length ::
              (cames N (l.hear N e) post).map fun came => (came.before N 0).length).Pairwise
          (· ≤ ·)
      refine List.Pairwise.cons (fun n mem => ?_) (ih (l.hear N e))
      obtain ⟨came, inner, rfl⟩ := List.mem_map.mp mem
      exact Nat.le_trans (before_hear N l e).length_le (cames_from N _ post came inner)
    · exact ih (l.hear N e)

/-- An option whose image is something is something. -/
private theorem isSome_of_map {α β : Type} {f : α → β} {o : Option α} {b : β}
    (mapped : o.map f = some b) : o.isSome = true := by
  cases o with
  | none => cases mapped
  | some a => rfl

/-- The base of a holder's history unpacks, while its workers said the truth. -/
private theorem unpacks {V Plan : Type} (M : Machine V Plan) (N : Hold.Notes) (s₀ : M.State)
    (l : Hold.Ledger) (heard : List Hold.Event) (base : (M.unpack l.base).isSome = true)
    (honest : Hold.AllHonest M N s₀ l heard) :
    (M.unpack (heard.foldl (Hold.Ledger.hear N) l).base).isSome = true := by
  induction heard generalizing l with
  | nil => exact base
  | cons e heard
    ih =>
    have both : l.Honest M N s₀ e ∧ Hold.AllHonest M N s₀ (l.hear N e) heard := honest
    refine ih (l.hear N e) ?_ both.2
    cases e with
    | said word =>
      cases word with
      | base after
        packed =>
        have holds : _ ∧ (M.unpack packed).map Prod.fst = _ ∧ _ := both.1
        exact isSome_of_map holds.2.1
      | _ => exact base
    | _ => exact base

/-- Workers that said the truth over a history said it over what it began with. -/
private theorem allHonest_prefix {V Plan : Type} (M : Machine V Plan) (N : Hold.Notes)
    (s₀ : M.State) (l : Hold.Ledger) (pre suf : List Hold.Event)
    (honest : Hold.AllHonest M N s₀ l (pre ++ suf)) : Hold.AllHonest M N s₀ l pre := by
  induction pre generalizing l with
  | nil => exact trivial
  | cons e pre
    ih =>
    have both : l.Honest M N s₀ e ∧ Hold.AllHonest M N s₀ (l.hear N e) (pre ++ suf) := honest
    show l.Honest M N s₀ e ∧ Hold.AllHonest M N s₀ (l.hear N e) pre
    exact ⟨both.1, ih (l.hear N e) both.2⟩

/-- A worker whose end costs nothing takes up what its holder tells it as the session all the
rounds before led to, while the workers said the truth. -/
private theorem resumed {N : Hold.Notes} {W : Hold.Worker} {V Plan : Type} {M : Machine V Plan}
    {exe : String} {own : Bool} {base : ByteArray} {s₀ : M.State}
    (costs :
      ∀ heard,
        Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing N W M exe own base s₀ heard)
    (began : (M.unpack base).map Prod.fst = some s₀) (heard : List Hold.Event)
    (honest : Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard) :
    (W.resume M (Hold.Ledger.after N exe own base heard).start).map (·.st) =
      some (trace M.step s₀ ((Hold.Ledger.after N exe own base heard).before N 0)).1 := by
  have cost :
    W.resume M (Hold.Ledger.after N exe own base heard).start =
      (M.unpack (Hold.Ledger.after N exe own base heard).base).map _ :=
    costs heard honest
  have unpacked : (M.unpack (Hold.Ledger.after N exe own base heard).base).isSome = true :=
    unpacks M N s₀ (Hold.Ledger.begin exe own base) heard (isSome_of_map began) honest
  rewrite [cost]
  cases packed : M.unpack (Hold.Ledger.after N exe own base heard).base with
  | none =>
    rewrite [packed] at unpacked
    cases unpacked
  | some r => rfl

/-- What a filter keeps of a list's images, when it keeps of each this. -/
private theorem filterMap_map_all {α β γ : Type} (i : α → β) (f : β → Option γ) (g : α → γ)
    (l : List α) (all : ∀ a ∈ l, f (i a) = some (g a)) : (l.map i).filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have head : f (i a) = some (g a) := all a (List.Mem.head _)
    have rest : (l.map i).filterMap f = l.map g := ih fun b mem => all b (List.Mem.tail _ mem)
    show (i a :: l.map i).filterMap f = g a :: l.map g
    rewrite [List.filterMap_cons_some head, rest]
    rfl

/-- **A session never goes back, whichever worker serves it**, of any holder that does what its
ledger says (`Hold.HolderExact`) and any worker whose end costs the session nothing
(`Hold.WorkersCostNothing`), of a session that began as its base unpacks. -/
theorem viewsTrue_of_exact {N : Hold.Notes} {H : Hold.Holder} {W : Hold.Worker} {V Plan : Type}
    {M : Machine V Plan} {exe : String} {own : Bool} {base : ByteArray} {s₀ : M.State}
    (exact : Hold.HolderExact N H)
    (costs :
      ∀ heard,
        Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing N W M exe own base s₀ heard)
    (began : (M.unpack base).map Prod.fst = some s₀) (heard : List Hold.Event) (here : String)
    (honest : Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard) :
    ViewsTrue N H W M exe own base s₀ heard here := by
  have told :
    H.starts (H.begin exe own base) (heard ++ [.said (.here here)]) =
      (cames N (Hold.Ledger.begin exe own base) heard ++
            [Hold.Ledger.after N exe own base heard]).map
        Hold.Ledger.start := by
    rewrite [starts_eq, begin_did exact, did_starts, cames_append]
    rfl
  have early (came : Hold.Ledger)
    (mem :
      came ∈
        cames N (Hold.Ledger.begin exe own base) heard ++
          [Hold.Ledger.after N exe own base heard]) :
    came.before N 0 <+: (Hold.Ledger.after N exe own base heard).before N 0 ∧
      (W.resume M came.start).map (·.st) = some (trace M.step s₀ (came.before N 0)).1 := by
    rcases List.mem_append.mp mem with before | last
    · obtain ⟨pre, suf, rfl, rfl⟩ := cames_part N _ heard came before
      have grown :
        (pre.foldl (Hold.Ledger.hear N) (Hold.Ledger.begin exe own base)).before N 0 <+:
          ((pre ++ suf).foldl (Hold.Ledger.hear N) (Hold.Ledger.begin exe own base)).before N
            0 := by
        rewrite [List.foldl_append]
        exact before_foldl N _ suf
      exact ⟨grown, resumed costs began pre (allHonest_prefix M N s₀ _ pre suf honest)⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨List.prefix_refl _, resumed costs began heard honest⟩
  have shown :
    ((H.starts (H.begin exe own base) (heard ++ [.said (.here here)])).filterMap fun start =>
        (W.resume M start).map (·.st)) =
      (cames N (Hold.Ledger.begin exe own base) heard ++
            [Hold.Ledger.after N exe own base heard]).map
        fun came => (trace M.step s₀ (came.before N 0)).1 := by
    rewrite [told]
    exact
      filterMap_map_all Hold.Ledger.start (fun start => (W.resume M start).map (·.st))
        (fun came => (trace M.step s₀ (came.before N 0)).1) _ fun came mem => (early came mem).2
  have sorted := seen_sorted N (Hold.Ledger.begin exe own base) (heard ++ [.said (.here here)])
  rewrite [cames_append] at sorted
  refine
    ⟨((cames N (Hold.Ledger.begin exe own base) heard ++
            [Hold.Ledger.after N exe own base heard]).map
        fun came => (came.before N 0).length),
      sorted, fun n mem => ?_, ?_, fun _ => ?_⟩
  · obtain ⟨came, inner, rfl⟩ := List.mem_map.mp mem
    exact (early came inner).1.length_le
  · rewrite [shown, List.map_map]
    exact
      List.map_congr_left fun came mem =>
        congrArg (fun events => (trace M.step s₀ events).1)
          (List.prefix_iff_eq_take.mp (early came mem).1)
  · rewrite [shown, List.map_append]
    exact List.getLast?_concat

/-- A round that stepped these events and did nothing else, as its holder hears it. -/
private def roundOf (N : Hold.Notes) (events : List Session.Event) : Hold.Event :=
  .said (.round { note := N.note events })

/-- A round whose note reads is true of any session. -/
private theorem round_honest {V Plan : Type} (M : Machine V Plan) (N : Hold.Notes) (s₀ : M.State)
    (l : Hold.Ledger) {events : List Session.Event}
    (noted : N.events (N.note events) = some events) :
    Hold.AllHonest M N s₀ l [roundOf N events] := by
  show (N.events (N.note events)).isSome = true ∧ True
  rewrite [noted]
  exact ⟨rfl, trivial⟩

/-- All a session went through once its holder, which began, heard one round with a note. -/
private theorem round_stepped (N : Hold.Notes) (own : Bool) (base : ByteArray)
    {events : List Session.Event} (noted : N.events (N.note events) = some events)
    (full : (N.note events).isEmpty = false) :
    (Hold.Ledger.after N "" own base [roundOf N events]).before N 0 = events := by
  rewrite [before_zero]
  show
    (if (N.note events).isEmpty then [] else [] ++ [N.note events]).flatMap
        (fun note => (N.events note).getD []) =
      events
  rewrite [full]
  show (N.events (N.note events)).getD [] ++ [] = events
  rewrite [noted]
  exact List.append_nil events

/-- A worker whose end costs nothing takes up what a holder that heard nothing tells it as the
session it began with. -/
private theorem begun_taken {N : Hold.Notes} {W : Hold.Worker} {V Plan : Type} {M : Machine V Plan}
    {own : Bool} {base : ByteArray} {s₀ : M.State}
    (costs : Hold.WorkersCostNothing N W M "" own base s₀ [])
    (began : (M.unpack base).map Prod.fst = some s₀) :
    (W.resume M (Hold.Ledger.after N "" own base []).start).map (·.st) = some s₀ := by
  have cost : W.resume M (Hold.Ledger.after N "" own base []).start = (M.unpack base).map _ := costs
  rewrite [cost]
  cases packed : M.unpack base with
  | none =>
    rewrite [packed] at began
    cases began
  | some r => rfl

/-- `views_true` rejects a worker that takes the session up from the last base alone, of any
holder that does what its ledger says and any worker whose end costs nothing, given a session a
noted round moves: the worker that comes after that round takes up the session as it began. -/
theorem not_viewsTrue_skipsNotes {N : Hold.Notes} {H : Hold.Holder} {W : Hold.Worker}
    {V Plan : Type} {M : Machine V Plan} {base : ByteArray} {s₀ : M.State}
    {events : List Session.Event} (exact : Hold.HolderExact N H)
    (costs : Hold.WorkersCostNothing N W M "" true base s₀ [])
    (began : (M.unpack base).map Prod.fst = some s₀)
    (noted : N.events (N.note events) = some events) (full : (N.note events).isEmpty = false)
    (moved : (trace M.step s₀ events).1 ≠ s₀) :
    ¬∀ {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event) (here : String),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard →
          ViewsTrue N H (Hold.Worker.skipsNotes W) M exe own base s₀ heard here := by
  intro views
  have told :
    H.starts (H.begin "" true base) ([roundOf N events] ++ [.said (.here "")]) =
      [(Hold.Ledger.after N "" true base [roundOf N events]).start] := by
    rewrite [starts_eq, begin_did exact, did_starts]
    rfl
  have taken :
    ((Hold.Worker.skipsNotes W).resume M
            (Hold.Ledger.after N "" true base [roundOf N events]).start).map
        (·.st) =
      some s₀ :=
    begun_taken costs began
  obtain ⟨_, _, _, _, last⟩ :=
    views M "" true base s₀ [roundOf N events] "" began (round_honest M N s₀ _ noted)
  have final := last rfl
  rewrite [told,
    List.filterMap_cons_some (f := fun start =>
      ((Hold.Worker.skipsNotes W).resume M start).map (·.st)) taken,
    round_stepped N true base noted full] at final
  have same : some s₀ = some (trace M.step s₀ events).1 := final
  exact moved (Option.some.inj same).symm

/-- `views_true` rejects a holder that starts a worker from the last base alone, of any holder
that does what its ledger says and any worker whose end costs nothing, given a session a noted
round moves: the worker that comes after that round is told no note, and takes up the session as it
began. -/
theorem not_viewsTrue_forgetsNotes {N : Hold.Notes} {H : Hold.Holder} {W : Hold.Worker}
    {V Plan : Type} {M : Machine V Plan} {base : ByteArray} {s₀ : M.State}
    {events : List Session.Event} (exact : Hold.HolderExact N H)
    (costs : Hold.WorkersCostNothing N W M "" true base s₀ [])
    (began : (M.unpack base).map Prod.fst = some s₀)
    (noted : N.events (N.note events) = some events) (full : (N.note events).isEmpty = false)
    (moved : (trace M.step s₀ events).1 ≠ s₀) :
    ¬∀ {V Plan : Type} (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event) (here : String),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard →
          ViewsTrue N (Hold.Holder.forgetsNotes H) W M exe own base s₀ heard here := by
  intro views
  have first : (H.step (H.begin "" true base) (roundOf N events)).2 = [] := by
    rewrite [begin_does exact]
    rfl
  have second :
    (H.step (H.step (H.begin "" true base) (roundOf N events)).1 (.said (.here ""))).2 =
      [.tell (.start (Hold.Ledger.after N "" true base [roundOf N events]).start)] := by
    show (H.step (H.after "" true base [roundOf N events]) (.said (.here ""))).2 = _
    rewrite [(exact.2.2 "" true base [roundOf N events]).2.2.2]
    rfl
  have told :
    (Hold.Holder.forgetsNotes H).starts ((Hold.Holder.forgetsNotes H).begin "" true base)
        ([roundOf N events] ++ [.said (.here "")]) =
      [(Hold.Ledger.after N "" true base []).start] := by
    rewrite [starts_eq]
    show
      ((H.step (H.begin "" true base) (roundOf N events)).2.map Hold.Holder.unnoted ++
              ((H.step (H.step (H.begin "" true base) (roundOf N events)).1
                      (.said (.here ""))).2.map
                  Hold.Holder.unnoted ++
                [])).filterMap
          startOf =
        _
    rewrite [first, second]
    rfl
  have taken : (W.resume M (Hold.Ledger.after N "" true base []).start).map (·.st) = some s₀ :=
    begun_taken costs began
  obtain ⟨_, _, _, _, last⟩ :=
    views M "" true base s₀ [roundOf N events] "" began (round_honest M N s₀ _ noted)
  have final := last rfl
  rewrite [told, List.filterMap_cons_some (f := fun start => (W.resume M start).map (·.st)) taken,
    round_stepped N true base noted full] at final
  have same : some s₀ = some (trace M.step s₀ events).1 := final
  exact moved (Option.some.inj same).symm

/-- `views_true` applies: a holder that heard nothing, of a session whose base unpacks. -/
theorem viewsTrue_applies (N : Hold.Notes) {V Plan : Type} (M : Machine V Plan) (base : ByteArray)
    (s₀ : M.State) (began : (M.unpack base).map Prod.fst = some s₀) :
    ∃ (V Plan : Type) (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray) (s₀ :
      M.State) (heard : List Hold.Event) (_here : String) (_ :
      (M.unpack base).map Prod.fst = some s₀),
      Hold.AllHonest M N s₀ (Hold.Ledger.begin exe own base) heard :=
  ⟨V, Plan, M, "", false, base, s₀, [], "", began, trivial⟩

/-! ### What a program wrote last -/

/-- What a holder's history came to once it heard these things more. -/
private theorem after_append (N : Hold.Notes) (exe : String) (own : Bool) (base : ByteArray)
    (heard more : List Hold.Event) :
    Hold.Ledger.after N exe own base (heard ++ more) =
      more.foldl (Hold.Ledger.hear N) (Hold.Ledger.after N exe own base heard) := by
  simp [Hold.Ledger.after]

/-- Whether a worker hears a holder, after a history one thing longer. -/
private theorem staffed_snoc (heard : List Hold.Event) (e : Hold.Event) :
    Hold.staffed (heard ++ [e]) =
      match e with
      | .said (.here _) => true
      | .said .pause | .died _ => false
      | _ => Hold.staffed heard := by
  unfold Hold.staffed
  rewrite [List.foldl_append]
  rfl

/-- What a holder has yet to tell once it read an event ends with that event. -/
private theorem keeps_last (N : Hold.Notes) (l : Hold.Ledger) (e : Session.Event) :
    ∃ before, l.keeps N e = before ++ [e] := by
  unfold Hold.Ledger.keeps
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **What holds of all a history comes to**: the worker was told no more than waits, nothing waits
for a worker that is late for nothing, a worker hears the holder as `Hold.staffed` says, the
session is over only once a worker said so, and its workers are late only once the holder heard
so. -/
private structure Sound (N : Hold.Notes) (heard : List Hold.Event) (l : Hold.Ledger) : Prop where
  within : l.told ≤ l.waiting.length
  early : l.waiting = [] → l.late = false
  talking : l.talking = Hold.staffed heard
  over : heard.all (fun e => !e.isOver) = true → l.over = false
  late : heard.all (fun e => !e.isLate) = true → l.late = false

/-- A list that is all of something, one thing longer. -/
private theorem all_snoc {α : Type} (p : α → Bool) (l : List α) (a : α) :
    (l ++ [a]).all p = (l.all p && p a) := by simp

/-- What holds of all a history comes to holds once the holder heard one thing more. -/
private theorem Sound.hear {N : Hold.Notes} {heard : List Hold.Event} {l : Hold.Ledger}
    (sound : Sound N heard l) (e : Hold.Event) : Sound N (heard ++ [e]) (l.hear N e) := by
  have within := sound.within
  have talking := sound.talking
  have over (all : (heard ++ [e]).all (fun e => !e.isOver) = true) :
    l.over = false ∧ e.isOver = false := by
    rewrite [all_snoc, Bool.and_eq_true] at all
    exact ⟨sound.over all.1, by simpa using all.2⟩
  have late (all : (heard ++ [e]).all (fun e => !e.isLate) = true) :
    l.late = false ∧ e.isLate = false := by
    rewrite [all_snoc, Bool.and_eq_true] at all
    exact ⟨sound.late all.1, by simpa using all.2⟩
  cases e with
  | read item =>
    obtain ⟨before, kept⟩ := keeps_last N l item
    refine ⟨?_, fun none => ?_, ?_, fun all => (over all).1, fun all => (late all).1⟩
    · show
        (if l.talking && !l.late then l.told + 1 else l.told) ≤
          (l.waiting.take l.told ++ l.keeps N item).length
      rewrite [kept]
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
      split <;> omega
    · have none' : l.waiting.take l.told ++ l.keeps N item = [] := none
      rewrite [kept] at none'
      simp at none'
    · rewrite [staffed_snoc]
      exact talking
  | said word =>
    cases word with
    | here exe =>
      exact
        ⟨Nat.le_refl _, sound.early, by
          rewrite [staffed_snoc]; rfl, fun all => (over all).1, fun all => (late all).1⟩
    | alone =>
      exact
        ⟨within, sound.early, by
          rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩
    | round r =>
      refine ⟨?_, fun none => ?_, ?_, fun all => (over all).1, fun all => ?_⟩
      · show
          (if l.flushes N r then (l.waiting.drop (l.takes r)).length else l.told - l.takes r) ≤
            (l.waiting.drop (l.takes r)).length
        split
        · exact Nat.le_refl _
        · rewrite [List.length_drop]
          omega
      · have none' : l.waiting.drop (l.takes r) = [] := none
        show (l.late && decide (Hold.readAhead ≤ _)) = false
        have empty :
          (({ l with waiting := l.waiting.drop (l.takes r) } : Hold.Ledger).held N) = 0 := by
          show ((l.waiting.drop (l.takes r)).map fun e => (N.note [e]).size).sum = 0
          rewrite [none']
          rfl
        rewrite [empty]
        cases l.late <;> rfl
      · rewrite [staffed_snoc]
        exact talking
      · show (l.late && _) = false
        rewrite [(late all).1]
        rfl
    | base after packed =>
      exact
        ⟨within, sound.early, by
          rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩
    | pause =>
      exact
        ⟨Nat.zero_le _, sound.early, by
          rewrite [staffed_snoc]; rfl, fun all => (over all).1, fun all => (late all).1⟩
    | over =>
      exact
        ⟨within, sound.early, by
          rewrite [staffed_snoc]; exact talking, fun all => absurd (over all).2 (by decide),
          fun all => (late all).1⟩
  | took bytes =>
    exact
      ⟨within, sound.early, by
        rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩
  | died soon =>
    exact
      ⟨Nat.zero_le _, sound.early, by
        rewrite [staffed_snoc]; rfl, fun all => (over all).1, fun all => (late all).1⟩
  | opened line =>
    exact
      ⟨within, sound.early, by
        rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩
  | typed line input =>
    exact
      ⟨within, sound.early, by
        rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩
  | left line =>
    exact
      ⟨within, sound.early, by
        rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩
  | late =>
    refine
      ⟨within, fun none => ?_, by
        rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all =>
        absurd (late all).2 (by decide)⟩
    have none' : l.waiting = [] := none
    show (l.late || decide (Hold.readAhead ≤ l.held N)) = false
    have empty : l.held N = 0 := by
      show (l.waiting.map fun e => (N.note [e]).size).sum = 0
      rewrite [none']
      rfl
    rewrite [sound.early none', empty]
    rfl
  | silent =>
    exact
      ⟨within, sound.early, by
        rewrite [staffed_snoc]; exact talking, fun all => (over all).1, fun all => (late all).1⟩

/-- What holds of all a history comes to, of every history. -/
private theorem sound_after (N : Hold.Notes) (exe : String) (own : Bool) (base : ByteArray)
    (heard : List Hold.Event) : Sound N heard (Hold.Ledger.after N exe own base heard) := by
  have from_ (pre post : List Hold.Event)
    (sound : Sound N pre (Hold.Ledger.after N exe own base pre)) :
    Sound N (pre ++ post) (Hold.Ledger.after N exe own base (pre ++ post)) := by
    induction post generalizing pre with
    | nil =>
      rewrite [List.append_nil]
      exact sound
    | cons e post
      ih =>
      have next :=
        ih (pre ++ [e])
          (by
            rewrite [after_snoc]; exact sound.hear e)
      rewrite [List.append_assoc] at next
      exact next
  exact from_ [] heard ⟨Nat.le_refl _, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The notes of the items that what a ledger does tells, as a worker comes: those of all that
waits. -/
private theorem does_here (N : Hold.Notes) (l : Hold.Ledger) (here : String) :
    (l.does N (.said (.here here))).flatMap Hold.Effect.item =
      l.waiting.map fun e => N.note [e] := by
  show
    ((Hold.Told.start l.start :: l.waiting.map fun e => Hold.Told.item (N.note [e])).map
              Hold.Effect.tell ++
            [] ++
            [] ++
            []).flatMap
        Hold.Effect.item =
      _
  simp only [List.append_nil, List.map_cons, List.flatMap_cons, List.map_map]
  show [] ++ _ = _
  rewrite [List.nil_append]
  induction l.waiting with
  | nil => rfl
  | cons e rest ih => exact congrArg (N.note [e] :: ·) ih

/-- The notes of the items a holder that keeps to its ledger would tell a worker that came now:
those of all that waits. -/
private theorem owes_waiting {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event) (here : String) :
    H.owes (H.after exe own base heard) here =
      (Hold.Ledger.after N exe own base heard).waiting.map fun e => N.note [e] := by
  show (H.step (H.after exe own base heard) (.said (.here here))).2.flatMap Hold.Effect.item = _
  rewrite [(exact.2.2 exe own base heard).2.2.2]
  exact does_here N _ here

/-- The notes of the items that what a ledger does tells as its worker says a round: those of all
it had yet to tell it, when it tells it that. -/
private theorem does_round (N : Hold.Notes) (l : Hold.Ledger) (r : Hold.Round) :
    (l.does N (.said (.round r))).flatMap Hold.Effect.item =
      if l.flushes N r then l.untold.map fun e => N.note [e] else [] := by
  have asked (asks : List Hold.Ask) : (asks.map Hold.Effect.ask).flatMap Hold.Effect.item = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp [Hold.Effect.item])
  have gave (input : ByteArray) :
    (if input.isEmpty then [] else [Hold.Effect.give input]).flatMap Hold.Effect.item = [] := by
    split <;> rfl
  have items (events : List Session.Event) :
    ((events.map fun e => Hold.Told.item (N.note [e])).map Hold.Effect.tell).flatMap
        Hold.Effect.item =
      events.map fun e => N.note [e] := by
    induction events with
    | nil => rfl
    | cons e rest ih => exact congrArg (N.note [e] :: ·) ih
  show
    ((if l.flushes N r then l.untold.map fun e => Hold.Told.item (N.note [e]) else []).map
              Hold.Effect.tell ++
            (r.asks.map Hold.Effect.ask ++
              if r.input.isEmpty then [] else [Hold.Effect.give r.input]) ++
            [] ++
            []).flatMap
        Hold.Effect.item =
      _
  simp only [List.append_nil, List.flatMap_append, asked, gave]
  split
  · exact items _
  · rfl

/-- The notes of the items that what a ledger does tells as the holder reads an event: the event's,
while a worker hears it and is not late. -/
private theorem does_read (N : Hold.Notes) (l : Hold.Ledger) (e : Session.Event) :
    (l.does N (.read e)).flatMap Hold.Effect.item =
      if l.talking && !l.late then [N.note [e]] else [] := by
  have answered (lines : List (Nat × Nat)) :
    (lines.map fun a => Hold.Effect.answer a.1 a.2).flatMap Hold.Effect.item = [] :=
    List.flatMap_eq_nil_iff.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl
  show
    ((if l.talking && !l.late then [Hold.Told.item (N.note [e])] else []).map Hold.Effect.tell ++
            [] ++
            (if Hold.isEnd e then l.lines else []).map
              (fun a : Nat × Nat => Hold.Effect.answer a.1 a.2) ++
            []).flatMap
        Hold.Effect.item =
      _
  simp only [List.append_nil, List.flatMap_append, answered]
  split <;> rfl

/-- **What a program wrote last is never what a session loses**, of any holder that does what its
ledger says (`Hold.HolderExact`). -/
theorem newestKept_of_exact {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H) :
    NewestKept N H := by
  intro exe own base heard here
  have sound := sound_after N exe own base heard
  refine ⟨fun e => ?_, fun r staffed taken => ?_, fun e staffed early => ?_⟩
  · rewrite [owes_waiting exact, after_snoc]
    obtain ⟨before, kept⟩ := keeps_last N (Hold.Ledger.after N exe own base heard) e
    show
      (((Hold.Ledger.after N exe own base heard).waiting.take
                  (Hold.Ledger.after N exe own base heard).told ++
                (Hold.Ledger.after N exe own base heard).keeps N e).map
            fun e => N.note [e]).getLast? =
        _
    rewrite [kept]
    simp
  · rewrite [owes_waiting exact, List.length_map] at taken
    have all :
      (Hold.Ledger.after N exe own base heard).takes r =
        (Hold.Ledger.after N exe own base heard).told :=
      Nat.min_eq_right (Nat.le_trans sound.within taken)
    have flushes : (Hold.Ledger.after N exe own base heard).flushes N r = true := by
      show
        ((Hold.Ledger.after N exe own base heard).talking &&
            (decide ((Hold.Ledger.after N exe own base heard).told ≤ r.took) || _)) =
          true
      rewrite [sound.talking, staffed, decide_eq_true (Nat.le_trans sound.within taken)]
      rfl
    rewrite [(exact.2.2 exe own base heard).2.2.2, does_round, flushes, owes_waiting exact,
      after_snoc]
    show
      _ =
        ((Hold.Ledger.after N exe own base heard).waiting.drop
              ((Hold.Ledger.after N exe own base heard).takes r)).map
          fun e => N.note [e]
    rewrite [all]
    rfl
  · rewrite [(exact.2.2 exe own base heard).2.2.2, does_read, sound.talking, staffed,
      sound.late early]
    rfl

/-- `newest_kept` rejects a holder that tells a worker that comes all that waits but the last thing
it read, of any that does what its ledger says: a worker that comes once it read one thing is told
no item. -/
theorem not_newestKept_forgetsNewest {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NewestKept N (Hold.Holder.forgetsNewest H) := by
  intro wrong
  have told :
    (H.step (H.after "" false .empty [.read .checkpointLate]) (.said (.here ""))).2 =
      [.tell (.start (Hold.Ledger.after N "" false .empty [.read .checkpointLate]).start),
        .tell (.item (N.note [.checkpointLate]))] := by
    rewrite [(exact.2.2 "" false .empty [.read .checkpointLate]).2.2.2]
    rfl
  have last :
    ((if
                1 <
                  (H.step (H.after "" false .empty [.read .checkpointLate])
                      (.said (.here ""))).2.length then
              (H.step (H.after "" false .empty [.read .checkpointLate])
                  (.said (.here ""))).2.dropLast
            else
              (H.step (H.after "" false .empty [.read .checkpointLate])
                  (.said (.here ""))).2).flatMap
          Hold.Effect.item).getLast? =
      some (N.note [.checkpointLate]) :=
    (wrong "" false .empty [] "").1 .checkpointLate
  rewrite [told] at last
  cases last

/-- `newest_kept` rejects a holder that tells its worker no item as the worker says a round, of any
that does what its ledger says and an event whose note is as much as a holder reads ahead: a worker
that was late and took all it was told is told nothing of what the holder read since. -/
theorem not_newestKept_flushesNever {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) {e : Session.Event}
    (large : Hold.readAhead ≤ (N.note [e]).size) : ¬NewestKept N (Hold.Holder.flushesNever H) := by
  intro wrong
  have before :
    (Hold.Ledger.after N "" false .empty [.said (.here ""), .read e, .late, .read e]).waiting =
      [e, e] := by
    simp [Hold.Ledger.after, Hold.Ledger.begin, Hold.Ledger.hear, Hold.Ledger.keeps,
      Hold.Ledger.untold, Hold.Ledger.sheds, Hold.Ledger.spares, Hold.Ledger.full, Hold.Ledger.held,
      large]
  have after :
    (Hold.Ledger.after N "" false .empty
          ([.said (.here ""), .read e, .late, .read e] ++ [.said (.round { took := 2 })])).waiting =
      [e] := by
    simp [Hold.Ledger.after, Hold.Ledger.begin, Hold.Ledger.hear, Hold.Ledger.keeps,
      Hold.Ledger.untold, Hold.Ledger.sheds, Hold.Ledger.spares, Hold.Ledger.full, Hold.Ledger.held,
      Hold.Ledger.takes, large]
  have owed :
    (H.owes (H.after "" false .empty [.said (.here ""), .read e, .late, .read e]) "").length ≤
      2 := by
    rewrite [owes_waiting exact, before]
    exact Nat.le_refl 2
  have told :
    ((H.step (H.after "" false .empty [.said (.here ""), .read e, .late, .read e])
                (.said (.round { took := 2 }))).2.filter
            fun
            | .tell (.item _) => false
            | _ => true).flatMap
        Hold.Effect.item =
      H.owes
        (H.after "" false .empty
          ([.said (.here ""), .read e, .late, .read e] ++ [.said (.round { took := 2 })]))
        "" :=
    (wrong "" false .empty [.said (.here ""), .read e, .late, .read e] "").2.1 { took := 2 } rfl
      owed
  rewrite [owes_waiting exact, after,
    flatMap_filter_nil _ _ _
      (by
        intro eff keep
        cases eff with
        | tell word =>
          cases word <;>
            first
            | rfl
            | cases keep
        | _ => rfl)] at told
  cases told

/-- `newest_kept` rejects a holder that tells its worker no item as it reads it, whatever holder it
is otherwise: a worker that hears it is told nothing of what it reads. -/
theorem not_newestKept_tellsNoRead (N : Hold.Notes) (H : Hold.Holder) :
    ¬NewestKept N (Hold.Holder.tellsNoRead H) := by
  intro wrong
  have told :
    ((H.step (H.after "" false .empty [.said (.here "")]) (.read .checkpointLate)).2.filter fun
            | .tell (.item _) => false
            | _ => true).flatMap
        Hold.Effect.item =
      [N.note [.checkpointLate]] :=
    (wrong "" false .empty [.said (.here "")] "").2.2 .checkpointLate rfl rfl
  rewrite [flatMap_filter_nil _ _ _
      (by
        intro eff keep
        cases eff with
        | tell word =>
          cases word <;>
            first
            | rfl
            | cases keep
        | _ => rfl)] at told
  cases told

/-! ## 4. What waits for what -/

/-- What a client's ledger does as its person types: it types that, as it is, unless it is over, it
attached to look, or nothing was typed. -/
private theorem client_typed {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (mode : Mode) (l : Attach.Ledger) (bytes : List UInt8) :
    l.does W see edge blank mode (.typed bytes) =
      if l.over || mode == .readOnly || bytes.isEmpty then [] else [.type bytes] := by
  have unparted :
    (if Attach.Event.typed bytes = .parted then [Attach.Effect.connect] else []) = [] :=
    ite_eq_right nofun
  show
    (if !l.over then
        ([] : List Attach.Effect) ++
          (if (if mode == .readOnly then [] else bytes).isEmpty then []
          else [Attach.Effect.type (if mode == .readOnly then [] else bytes)]) ++
          (if Attach.Event.typed bytes = .parted then [Attach.Effect.connect] else [])
      else []) =
      _
  rewrite [unparted]
  cases l.over <;> cases mode <;> cases bytes <;> rfl

/-- What a client that does what its ledger says waits for, after what became of it: what the ledger
says it does. -/
private theorem client_wants {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (goes : Attach.GoesOn W see edge blank C)
    (mode : Mode) (cols rows : UInt32) (events : List Attach.Event) :
    C.wants (C.after (C.start mode cols rows) events) =
      (Attach.Ledger.of W see edge blank mode cols rows events).wants :=
  (goes.2 mode cols rows events .left).2.2.1

/-- What a client's ledger reads of what its person types changes with nothing they take of what it
showed them. -/
private theorem keys_showed {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (l : Attach.Ledger) (count : Nat) :
    (l.after W see edge blank mode (.showed count)).wants.keys = l.wants.keys := rfl

/-- A client's ledger reads its connection only while its person has yet to take less than
`Attach.showCap` of what it showed them. -/
private theorem hears_owed (l : Attach.Ledger) (hears : l.wants.hears = true) :
    l.owed < Attach.showCap := by
  have both : (l.reads.isSome && decide (l.owed < Attach.showCap)) = true := hears
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp both).2

/-- A client's ledger that is over goes on while it holds what it typed, until its leaving is
late. -/
private theorem stays_holding (l : Attach.Ledger) (over : l.over = true) (spent : l.spent = false)
    (held : l.held ≠ 0) : l.wants.stays = true := by
  have holds : (l.held != 0) = true := bne_iff_ne.mpr held
  show (!l.over || (!l.spent && (l.held != 0 || l.owed != 0))) = true
  rewrite [over, spent, holds]
  rfl

/-- A client's ledger goes on once its leaving is late only when it is not over. -/
private theorem stays_late {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (l : Attach.Ledger) :
    (l.after W see edge blank mode .late).wants.stays = !l.over := by
  obtain ⟨_, _, _, _, _, _, _, _, over, _, _, _, _⟩ := l
  cases over <;> rfl

/-- What a holder's ledger does as it hears something typed: it gives the program that. -/
private theorem does_typed (N : Hold.Notes) (l : Hold.Ledger) (line : Nat) (input : ByteArray) :
    l.does N (.typed line input) = if input.isEmpty then [] else [Hold.Effect.give input] := by
  show
    ([] : List Hold.Effect) ++ (if input.isEmpty then [] else [Hold.Effect.give input]) ++ [] ++
        [] =
      _
  simp only [List.nil_append, List.append_nil]

/-- The lines a holder's ledger reads change only with its keyboard. -/
private theorem hears_hear (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event)
    (other : e.ofKeys = false) : (l.hear N e).hears = l.hears := by
  cases e with
  | read item =>
    have ends : Hold.isEnd item = false := other
    show
      (if Hold.typeAhead ≤ l.queue.count true then []
        else (if Hold.isEnd item then [] else l.lines).map (·.1)) =
        l.hears
    rewrite [ends]
    rfl
  | said word =>
    cases word with
    | round
      r =>
      have same :
        (l.queue ++ List.replicate r.input.size false).count true = l.queue.count true := by
        simp [List.count_append, List.count_replicate]
      show
        (if Hold.typeAhead ≤ (l.queue ++ List.replicate r.input.size false).count true then []
          else l.lines.map (·.1)) =
          l.hears
      rewrite [same]
      rfl
    | _ => rfl
  | took bytes => cases other
  | died soon => rfl
  | opened line => cases other
  | typed line input => cases other
  | left line => cases other
  | late => rfl
  | silent => rfl

/-- A holder's ledger reads what the program writes again once its worker is late. -/
private theorem reads_late (N : Hold.Notes) (l : Hold.Ledger) :
    (l.hear N .late).reads N = true := by
  show (!l.full N || (l.late || l.full N)) = true
  cases l.full N <;> cases l.late <;> rfl

/-- Nothing but what a holder reads of the program stops its ledger reading what the program
writes. -/
private theorem reads_hear (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event)
    (other : e.isRead = false) (reads : l.reads N = true) : (l.hear N e).reads N = true := by
  cases e with
  | read item => cases other
  | said word =>
    cases word with
    | round
      r =>
      have le : (l.hear N (.said (.round r))).held N ≤ l.held N := by
        show
          ((l.waiting.drop (l.takes r)).map fun e => (N.note [e]).size).sum ≤
            (l.waiting.map fun e => (N.note [e]).size).sum
        rewrite [List.map_drop]
        exact sum_drop_le _ _
      show
        (!(l.hear N (.said (.round r))).full N ||
            (l.late && (l.hear N (.said (.round r))).full N)) =
          true
      cases full : (l.hear N (.said (.round r))).full N with
      | false => rfl
      | true =>
        have all : Hold.readAhead ≤ l.held N := Nat.le_trans (of_decide_eq_true full) le
        have reads' : (!decide (Hold.readAhead ≤ l.held N) || l.late) = true := reads
        rewrite [decide_eq_true all] at reads'
        have late : l.late = true := reads'
        rewrite [late]
        rfl
    | _ => exact reads
  | took bytes => exact reads
  | died soon => exact reads
  | opened line => exact reads
  | typed line input => exact reads
  | left line => exact reads
  | late => exact reads_late N l
  | silent => exact reads

/-- **Nothing waits for anything less important than itself**, of any client and any holder that
do what their ledgers say (`Attach.GoesOn`, `Hold.HolderExact`). -/
theorem nothingWaitsBelow_of_exact {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} {N : Hold.Notes} {H : Hold.Holder}
    (goes : Attach.GoesOn W see edge blank C) (exact : Hold.HolderExact N H) :
    NothingWaitsBelow W see edge blank C H := by
  refine
    ⟨fun mode cols rows events =>
      ⟨fun bytes => ?_, ?_, fun count => ?_, fun hears => ?_, fun over spent held => ?_, ?_⟩,
      goes.1, exact.1, fun exe own base heard =>
      ⟨fun line input => ?_, fun e other => ?_, ?_, fun e other reads => ?_⟩⟩
  · rewrite [(goes.2 mode cols rows events (.typed bytes)).1]
    exact client_typed W see edge blank mode _ bytes
  · rewrite [client_wants goes]
    rfl
  · rewrite [client_wants goes, client_wants goes, ledger_snoc]
    exact keys_showed W see edge blank mode _ count
  · rewrite [client_wants goes] at hears
    exact hears_owed _ hears
  · rewrite [client_wants goes]
    exact stays_holding _ over spent held
  · rewrite [client_wants goes, ledger_snoc]
    exact stays_late W see edge blank mode _
  · rewrite [(exact.2.2 exe own base heard).2.2.2]
    exact does_typed N _ line input
  · rewrite [(exact.2.2 exe own base (heard ++ [e])).1, (exact.2.2 exe own base heard).1,
      after_snoc]
    exact hears_hear N _ e other
  · rewrite [(exact.2.2 exe own base (heard ++ [Hold.Event.late])).2.1, after_snoc]
    exact reads_late N _
  · rewrite [(exact.2.2 exe own base heard).2.1] at reads
    rewrite [(exact.2.2 exe own base (heard ++ [e])).2.1, after_snoc]
    exact reads_hear N _ e other reads

/-- `nothing_waits_below` rejects a client that types nothing while its connection holds what it
has yet to say, of any that does what its ledger says and whatever the holder: a key typed just
after it connected is not typed. -/
theorem not_nothingWaitsBelow_typesOverWorker {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (H : Hold.Holder)
    (goes : Attach.GoesOn W see edge blank C) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.typesOverWorker C) H := by
  intro wrong
  have waits : C.waits (C.step (C.start .writable 0 0) .joined).1 = [.attach .writable 0 0] :=
    (goes.2 .writable 0 0 [.joined] .joined).2.1
  have typed :
    (if (C.waits (C.step (C.start .writable 0 0) .joined).1).isEmpty then
        (C.step (C.step (C.start .writable 0 0) .joined).1 (.typed [97])).2
      else []) =
      [Attach.Effect.type [97]] :=
    (wrong.1 .writable 0 0 [.joined]).1 [97]
  rewrite [waits] at typed
  cases typed

/-- `nothing_waits_below` rejects a client that reads what its person types only while it reads its
connection, of any that does what its ledger says and whatever the holder: before it has a
connection, it reads nothing of what its person types. -/
theorem not_nothingWaitsBelow_typesOnlyHearing {P : Type} {W : Wire.Codec}
    {see : P → List UInt8 → P} {edge : P → Bool} {blank : P} {C : Attach.Machine P}
    (H : Hold.Holder) (goes : Attach.GoesOn W see edge blank C) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.typesOnlyHearing C) H := by
  intro wrong
  have hears : (C.wants (C.start .writable 0 0)).hears = false :=
    congrArg Attach.Wants.hears (client_wants goes .writable 0 0 [])
  have keys :
    (if (C.wants (C.start .writable 0 0)).hears then (C.wants (C.start .writable 0 0)).keys
      else 0) =
      Attach.readCap :=
    (wrong.1 .writable 0 0 []).2.1
  rewrite [hears] at keys
  have none : (0 : Nat) = Attach.readCap := keys
  exact absurd none (by decide)

/-- `nothing_waits_below` rejects a client that reads a whole read of what its person types
whatever it holds, whatever the client and the holder otherwise: it reads one though it is over. -/
theorem not_nothingWaitsBelow_readsAhead {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) (H : Hold.Holder) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.readsAhead C) H := by
  intro wrong
  have keys : Attach.readCap = 0 := (wrong.1 .writable 0 0 [.left]).2.1
  exact absurd keys (by decide)

/-- What a client's ledger has its person yet to take once its first read said a message of
output and left its decoder whole: what that shows. -/
private theorem owed_output {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) {bytes shown : List UInt8} (says : Attach.said W [] bytes = [.output shown])
    (intact : W.failed (W.feed W.start bytes).1 = false) :
    (Attach.Ledger.of W see edge blank .writable 0 0 [.joined, .heard bytes]).owed =
      shown.length := by
  have told :
    (Attach.Ledger.of W see edge blank .writable 0 0 [.joined]).tells W see edge blank
        (.heard bytes) =
      [.output shown] := by
    show ((Attach.said W [] bytes).takeWhile _).filter _ = _
    rewrite [says]
    rfl
  show
    Attach.Ledger.owed
        (if
            ((Attach.Ledger.of W see edge blank .writable 0 0 [.joined]).ends W
                (.heard bytes)).isSome then
          _
        else _) =
      _
  have owes :
    (Attach.Ledger.of W see edge blank .writable 0 0 [.joined]).owes W see edge blank
        (.heard bytes) =
      shown.length := by
    show
      0 +
          (Wire.shown
              ((Attach.Ledger.of W see edge blank .writable 0 0 [.joined]).tells W see edge blank
                (.heard bytes))).length =
        _
    rewrite [told]
    show 0 + (shown ++ []).length = _
    rewrite [List.append_nil, Nat.zero_add]
    rfl
  have goes :
    (Attach.Ledger.of W see edge blank .writable 0 0 [.joined]).ends W (.heard bytes) = none := by
    show
      ((Attach.said W [] bytes).findSome? Attach.End.of).or
          (if W.failed (W.feed W.start bytes).1 then some .lost else none) =
        none
    rewrite [says, intact]
    rfl
  rewrite [goes]
  exact owes

/-- `nothing_waits_below` rejects a client that reads its connection however much its person has yet
to take, whatever the client and the holder otherwise and of any read that says as much output as
a client shows before its person takes any and leaves its decoder whole: it reads on. -/
theorem not_nothingWaitsBelow_holdsAllShown {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) (H : Hold.Holder)
    {bytes shown : List UInt8} (says : Attach.said W [] bytes = [.output shown])
    (full : Attach.showCap ≤ shown.length) (intact : W.failed (W.feed W.start bytes).1 = false) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.holdsAllShown C) H := by
  intro wrong
  have owed := (wrong.1 .writable 0 0 [.joined, .heard bytes]).2.2.2.1 rfl
  rewrite [owed_output W see edge blank says intact] at owed
  exact absurd owed (Nat.not_lt.mpr full)

/-- `nothing_waits_below` rejects a client that ends as it is over, holding what it typed, of any
that does what its ledger says and whatever the holder: its person left as the session's keyboard
had yet to take a key, and it does not go on. -/
theorem not_nothingWaitsBelow_leavesHolding {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (H : Hold.Holder)
    (goes : Attach.GoesOn W see edge blank C) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.leavesHolding C) H := by
  intro wrong
  have keys : (C.wants (C.after (C.start .writable 0 0) [.typed [97], .left])).keys = 0 :=
    congrArg Attach.Wants.keys (client_wants goes .writable 0 0 [.typed [97], .left])
  have stays :
    ((C.wants (C.after (C.start .writable 0 0) [.typed [97], .left])).stays &&
        (C.wants (C.after (C.start .writable 0 0) [.typed [97], .left])).keys != 0) =
      true :=
    (wrong.1 .writable 0 0 [.typed [97], .left]).2.2.2.2.1 rfl rfl (Nat.succ_ne_zero 0)
  rewrite [keys, Bool.and_comm] at stays
  cases stays

/-- `nothing_waits_below` rejects a client that goes on for as long as nothing takes what it holds,
of any that does what its ledger says and whatever the holder: its person left as the session's
keyboard had yet to take a key, and it goes on though its leaving is late. -/
theorem not_nothingWaitsBelow_staysForGood {P : Type} {W : Wire.Codec} {see : P → List UInt8 → P}
    {edge : P → Bool} {blank : P} {C : Attach.Machine P} (H : Hold.Holder)
    (goes : Attach.GoesOn W see edge blank C) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.staysForGood C) H := by
  intro wrong
  have stays : (C.wants (C.after (C.start .writable 0 0) [.typed [97], .left])).stays = true :=
    congrArg Attach.Wants.stays (client_wants goes .writable 0 0 [.typed [97], .left])
  have left : (C.wants (C.after (C.start .writable 0 0) [.typed [97], .left])).stays = false :=
    (wrong.1 .writable 0 0 [.typed [97], .left]).2.2.2.2.2
  rewrite [stays] at left
  cases left

/-- `nothing_waits_below` rejects a client that gives its leaving a minute, whatever the client and
the holder otherwise: a minute is not `Attach.leaveMs`. -/
theorem not_nothingWaitsBelow_leavesSlowly {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) (H : Hold.Holder) :
    ¬NothingWaitsBelow W see edge blank (Attach.Machine.leavesSlowly C) H := by
  intro wrong
  have long : (60000 : Nat) = 10000 := wrong.2.1
  exact absurd long (by decide)

/-- `nothing_waits_below` rejects a holder that gives the program what is typed only while a worker
is here, whatever the client and the holder otherwise: a key typed before any worker came is not
given. -/
theorem not_nothingWaitsBelow_typesThroughWorkers {P : Type} (W : Wire.Codec)
    (see : P → List UInt8 → P) (edge : P → Bool) (blank : P) (C : Attach.Machine P)
    (H : Hold.Holder) :
    ¬NothingWaitsBelow W see edge blank C (Hold.Holder.typesThroughWorkers H) := by
  intro wrong
  have given : ([] : List Hold.Effect) = [.give key] := (wrong.2.2.2 "" false .empty []).1 0 key
  cases given

/-- `nothing_waits_below` rejects a holder that gives the program nothing of what is typed, whatever
the client and the holder otherwise: a key typed is not given. -/
theorem not_nothingWaitsBelow_typesNothing {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) (H : Hold.Holder) :
    ¬NothingWaitsBelow W see edge blank C (Hold.Holder.typesNothing H) := by
  intro wrong
  have given : ([] : List Hold.Effect) = [.give key] := (wrong.2.2.2 "" false .empty []).1 0 key
  cases given

/-- `nothing_waits_below` rejects a holder that waits for its worker however late that is, of any
holder that does what its ledger says and an event whose note is as much as a holder reads ahead:
once it read that event, it reads no more of the program, though it heard that its worker is
late. -/
theorem not_nothingWaitsBelow_waitsForGood {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) {e : Session.Event}
    (large : Hold.readAhead ≤ (N.note [e]).size) :
    ¬NothingWaitsBelow W see edge blank C (Hold.Holder.waitsForGood H) := by
  intro wrong
  have reads : H.reads (H.after "" false .empty [.read e]) = true :=
    (wrong.2.2.2 "" false .empty [.read e]).2.2.1
  rewrite [(exact.2.2 "" false .empty [.read e]).2.1] at reads
  have held : (Hold.Ledger.after N "" false .empty [.read e]).reads N = false := by
    simp [Hold.Ledger.after, Hold.Ledger.begin, Hold.Ledger.hear, Hold.Ledger.reads,
      Hold.Ledger.keeps, Hold.Ledger.untold, Hold.Ledger.full, Hold.Ledger.held, large]
  rewrite [held] at reads
  cases reads

/-- `nothing_waits_below` rejects a holder that holds the program up for a minute at once, whatever
the client and the holder otherwise: a minute is not `Hold.heldMs`. -/
theorem not_nothingWaitsBelow_waitsLong {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) (H : Hold.Holder) :
    ¬NothingWaitsBelow W see edge blank C (Hold.Holder.waitsLong H) := by
  intro wrong
  have long : (60000 : Nat) = 1000 := wrong.2.2.1
  exact absurd long (by decide)

/-- `nothing_waits_below` rejects a holder that reads nothing the program writes, whatever the
client and the holder otherwise: it does not read once it heard that its worker is late. -/
theorem not_nothingWaitsBelow_readsNever {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P)
    (edge : P → Bool) (blank : P) (C : Attach.Machine P) (H : Hold.Holder) :
    ¬NothingWaitsBelow W see edge blank C (Hold.Holder.readsNever H) := by
  intro wrong
  have reads : false = true := (wrong.2.2.2 "" false .empty []).2.2.1
  cases reads

/-! ### No worker keeps a session -/

/-- An option that is not something is nothing. -/
private theorem none_of_isSome {α : Type} {o : Option α} (empty : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some a => cases empty

/-- A ledger's wait is one exactly while it awaits its worker, of a session that is not over. -/
private theorem wait_isSome (l : Hold.Ledger) : l.wait.isSome = (l.awaits && !l.over) := by
  unfold Hold.Ledger.wait
  split
  · rename_i awaits
    rewrite [awaits]
    rfl
  · rename_i idle
    rewrite [Bool.not_eq_true] at idle
    rewrite [idle]
    rfl

/-- A ledger of a session that is not over waits for nothing exactly while it awaits nothing. -/
private theorem wait_none {l : Hold.Ledger} (over : l.over = false) :
    l.wait = none ↔ l.awaits = false := by
  have some := wait_isSome l
  rewrite [over] at some
  constructor
  · intro none
    rewrite [none] at some
    cases awaits : l.awaits
    · rfl
    · rewrite [awaits] at some
      cases some
  · intro idle
    rewrite [idle] at some
    exact none_of_isSome some

/-- A ledger that waits is one that awaits its worker, of a session that is not over, and its wait
is the one it began last, as long as its stalls make it. -/
private theorem wait_some {l : Hold.Ledger} {w : Hold.Wait} (waits : l.wait = some w) :
    (l.awaits && !l.over) = true ∧
      w = { nth := l.waits, ms := Hold.stallMs * 2 ^ min l.stalls Hold.stallDoublings } := by
  unfold Hold.Ledger.wait at waits
  split at waits
  · rename_i awaits
    exact ⟨awaits, (Option.some.inj waits).symm⟩
  · cases waits

/-- A ledger that awaits nothing of its worker: one hears it, it asked it for nothing, and nothing
waits. -/
private theorem idle_of_awaits {l : Hold.Ledger} (idle : l.awaits = false) :
    l.talking = true ∧ l.asked = false ∧ l.waiting = [] := by
  have none : (!l.talking || l.asked || !l.waiting.isEmpty) = false := idle
  cases talking : l.talking <;> cases asked : l.asked <;> cases empty : l.waiting.isEmpty <;>
    rewrite [talking, asked, empty] at none
  all_goals
    first
    | exact ⟨rfl, rfl, List.isEmpty_iff.mp empty⟩
    | cases none

/-- A ledger awaits its worker once the holder read something. -/
private theorem awaits_read (N : Hold.Notes) (l : Hold.Ledger) (e : Session.Event) :
    (l.hear N (.read e)).awaits = true := by
  obtain ⟨before, kept⟩ := keeps_last N l e
  show (!l.talking || l.asked || !(l.waiting.take l.told ++ l.keeps N e).isEmpty) = true
  have some : (l.waiting.take l.told ++ l.keeps N e).isEmpty = false := by
    rewrite [kept]
    simp
  rewrite [some]
  cases l.talking <;> cases l.asked <;> rfl

/-- A ledger of a session that is not over awaits its worker once a client came. -/
private theorem awaits_opened (N : Hold.Notes) (l : Hold.Ledger) (line : Nat)
    (over : l.over = false) : (l.hear N (.opened line)).awaits = true := by
  show
    (!l.talking || (l.asked || (!(!l.talking || l.asked || !l.waiting.isEmpty) && !l.over)) ||
        !l.waiting.isEmpty) =
      true
  rewrite [over]
  cases l.talking <;> cases l.asked <;> cases l.waiting.isEmpty <;> rfl

/-- A ledger of a session that is not over waits for a worker while none hears its holder. -/
private theorem wait_alone {l : Hold.Ledger} (alone : l.talking = false) (over : l.over = false) :
    l.wait.isSome = true := by
  rewrite [wait_isSome, over]
  show ((!l.talking || l.asked || !l.waiting.isEmpty) && !false) = true
  rewrite [alone]
  rfl

/-- A ledger of a session that is not over waits for its worker once the holder read something. -/
private theorem wait_read (N : Hold.Notes) (l : Hold.Ledger) (e : Session.Event)
    (over : l.over = false) : (l.hear N (.read e)).wait.isSome = true := by
  rewrite [wait_isSome, awaits_read]
  show (true && !l.over) = true
  rewrite [over]
  rfl

/-- A ledger of a session that is not over waits for its worker once a client came. -/
private theorem wait_opened (N : Hold.Notes) (l : Hold.Ledger) (line : Nat)
    (over : l.over = false) : (l.hear N (.opened line)).wait.isSome = true := by
  rewrite [wait_isSome, awaits_opened N l line over]
  show (true && !l.over) = true
  rewrite [over]
  rfl

/-- What a ledger does as a client comes: it asks its worker for a round, when it awaits nothing of
it, and answers the line of a program that ended. -/
private theorem does_opened (N : Hold.Notes) (l : Hold.Ledger) (line : Nat) :
    l.does N (.opened line) =
      (if !l.awaits && !l.over then [Hold.Effect.tell Hold.nudge] else []) ++
        if l.ended then [Hold.Effect.answer line 0] else [] := by
  show
    (if !l.awaits && !l.over then [Hold.nudge] else []).map Hold.Effect.tell ++ [] ++
        (if l.ended then [(line, 0)] else []).map
          (fun a : Nat × Nat => Hold.Effect.answer a.1 a.2) ++
        [] =
      _
  cases (!l.awaits && !l.over) <;> cases l.ended <;> rfl

/-- A ledger of a session that is not over asks its worker for a round as a client comes exactly
when it waits for nothing. -/
private theorem nudged (N : Hold.Notes) (l : Hold.Ledger) (line : Nat) (over : l.over = false) :
    Hold.Effect.tell Hold.nudge ∈ l.does N (.opened line) ↔ l.wait = none := by
  rewrite [does_opened, wait_none over, over]
  cases l.awaits <;> cases l.ended <;> simp

/-- What a ledger does once a wait for its worker ended in silence: it ends the one it waits
for. -/
private theorem does_silent (N : Hold.Notes) (l : Hold.Ledger) :
    l.does N .silent = if l.wait.isSome then [.bury] else [] := by
  rewrite [wait_isSome]
  rfl

/-- What a ledger does once its worker ended: it starts another, but of a session that is over. -/
private theorem does_died (N : Hold.Notes) (l : Hold.Ledger) (soon : Bool) :
    l.does N (.died soon) =
      if l.over then []
      else [.run (l.hear N (.died soon)).next (l.hear N (.died soon)).failed] := rfl

/-- Whether an effect of a holder's ends its worker. -/
private def buries : Hold.Effect → Bool
  | .bury => true
  | _ => false

/-- What a ledger does ends no worker, but as a wait for one ends. -/
private theorem does_buries (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event)
    (other : e ≠ .silent) : (l.does N e).any buries = false := by
  have told (words : List Hold.Told) : (words.map Hold.Effect.tell).any buries = false :=
    List.any_eq_false.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact Bool.false_ne_true
  have answered (lines : List (Nat × Nat)) :
    (lines.map fun a => Hold.Effect.answer a.1 a.2).any buries = false :=
    List.any_eq_false.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact Bool.false_ne_true
  have asked (asks : List Hold.Ask) : (asks.map Hold.Effect.ask).any buries = false :=
    List.any_eq_false.mpr fun eff mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact Bool.false_ne_true
  have given (input : ByteArray) :
    (if input.isEmpty then [] else [Hold.Effect.give input]).any buries = false := by split <;> rfl
  have gave : (Hold.Ledger.gives e).any buries = false := by
    cases e with
    | said word =>
      cases word with
      | round
        r =>
        show
          (r.asks.map Hold.Effect.ask ++
                  if r.input.isEmpty then [] else [Hold.Effect.give r.input]).any
              buries =
            false
        rewrite [List.any_append, asked, given]
        rfl
      | _ => rfl
    | typed line input => exact given input
    | _ => rfl
  have staffed : (l.staffs N e).any buries = false := by
    cases e with
    | died soon =>
      rewrite [staffs_died]
      split <;> rfl
    | said word => cases word <;> rfl
    | silent => exact absurd rfl other
    | _ => rfl
  simp only [Hold.Ledger.does, List.any_append, told, gave, answered, staffed, Bool.or_self]

/-- A ledger ends its worker only as a wait for it ends. -/
private theorem bury_silent (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event)
    (buried : Hold.Effect.bury ∈ l.does N e) : e = .silent := by
  have none (other : e ≠ .silent) : False :=
    Bool.false_ne_true
      ((does_buries N l e other).symm.trans (List.any_eq_true.mpr ⟨_, buried, rfl⟩))
  cases e with
  | silent => rfl
  | _ => exact (none nofun).elim

/-- What a history comes to once a holder whose worker hears it and is not late read these: each
waits, and the worker was told all that does. -/
private theorem reads_told (N : Hold.Notes) (l : Hold.Ledger) (reads : List Session.Event)
    (talking : l.talking = true) (late : l.late = false) (told : l.told = l.waiting.length) :
    ((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).talking = true ∧
      ((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).asked = l.asked ∧
      ((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).over = l.over ∧
      ((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).waiting.length =
        l.waiting.length + reads.length ∧
      ((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).told =
        l.waiting.length + reads.length := by
  induction reads generalizing l with
  | nil => exact ⟨talking, rfl, rfl, rfl, told⟩
  | cons e reads
    ih =>
    have grown : (l.hear N (.read e)).waiting = l.waiting ++ [e] := by
      show l.waiting.take l.told ++ l.keeps N e = _
      unfold Hold.Ledger.keeps Hold.Ledger.untold
      rewrite [late]
      show l.waiting.take l.told ++ (l.waiting.drop l.told ++ [e]) = _
      rewrite [← List.append_assoc, List.take_append_drop]
      rfl
    have more : (l.hear N (.read e)).told = l.told + 1 := by
      show (if l.talking && !l.late then l.told + 1 else l.told) = _
      rewrite [talking, late]
      rfl
    have length : (l.hear N (.read e)).waiting.length = l.waiting.length + 1 := by
      rewrite [grown, List.length_append]
      rfl
    have next :=
      ih (l.hear N (.read e)) talking late
        (by
          rewrite [more, length, told]; rfl)
    rewrite [length] at next
    have longer : l.waiting.length + 1 + reads.length = l.waiting.length + (e :: reads).length := by
      rewrite [List.length_cons]
      omega
    exact ⟨next.1, next.2.1, next.2.2.1, next.2.2.2.1.trans longer, next.2.2.2.2.trans longer⟩

/-- A ledger whose worker hears it, asked for nothing, awaits nothing once that worker says a round
that takes all that waits. -/
private theorem awaits_taken (N : Hold.Notes) (l : Hold.Ledger) (r : Hold.Round)
    (talking : l.talking = true) (asked : l.asked = false) (told : l.told = l.waiting.length)
    (all : l.waiting.length ≤ r.took) : (l.hear N (.said (.round r))).awaits = false := by
  have gone : l.waiting.drop (l.takes r) = [] :=
    List.drop_eq_nil_of_le
      (by
        show l.waiting.length ≤ min r.took l.told
        omega)
  show (!l.talking || (l.asked && !l.advances r) || !(l.waiting.drop (l.takes r)).isEmpty) = false
  rewrite [talking, asked, gone]
  rfl

/-- Nothing but what a holder read, a client that comes, a worker's end and its word that its image
is replaced has a ledger that waits for nothing wait. -/
private theorem wait_needs (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event)
    (within : l.told ≤ l.waiting.length) (over : l.over = false) (needs : e.needs = false)
    (idle : l.wait = none) : (l.hear N e).wait = none := by
  have awaits := (wait_none over).mp idle
  obtain ⟨talking, asked, empty⟩ := idle_of_awaits awaits
  cases e with
  | said word =>
    cases word with
    | round r =>
      exact
        (wait_none (l := l.hear N (.said (.round r))) over).mpr
          (awaits_taken N l r talking asked
            (Nat.le_antisymm within
              (by
                rewrite [empty]
                exact Nat.zero_le _))
            (by
              rewrite [empty]
              exact Nat.zero_le _))
    | over =>
      have none := wait_isSome (l.hear N (.said .over))
      have gone : (l.hear N (.said .over)).over = true := rfl
      rewrite [gone, Bool.not_true, Bool.and_false] at none
      exact none_of_isSome none
    | here exe =>
      refine (wait_none (l := l.hear N (.said (.here exe))) over).mpr ?_
      show (!true || l.asked || !l.waiting.isEmpty) = false
      rewrite [asked, empty]
      rfl
    | pause => cases needs
    | alone => exact (wait_none (l := l.hear N (.said .alone)) over).mpr awaits
    | base after packed =>
      exact (wait_none (l := l.hear N (.said (.base after packed))) over).mpr awaits
  | read item => cases needs
  | opened line => cases needs
  | died soon => cases needs
  | took bytes => exact (wait_none (l := l.hear N (.took bytes)) over).mpr awaits
  | typed line input => exact (wait_none (l := l.hear N (.typed line input)) over).mpr awaits
  | left line => exact (wait_none (l := l.hear N (.left line)) over).mpr awaits
  | late => exact (wait_none (l := l.hear N .late) over).mpr awaits
  | silent => exact (wait_none (l := l.hear N .silent) over).mpr awaits

/-- Nothing but a word of its worker's ends a ledger's wait. -/
private theorem wait_kept (N : Hold.Notes) (l : Hold.Ledger) (e : Hold.Event)
    (over : l.over = false) (other : e.isSaid = false) (awaited : l.wait.isSome = true) :
    (l.hear N e).wait.isSome = true := by
  rewrite [wait_isSome, over] at awaited
  have awaits : l.awaits = true := by
    cases known : l.awaits
    · rewrite [known] at awaited
      cases awaited
    · rfl
  have same : (l.awaits && !l.over) = true := by
    rewrite [awaits, over]
    rfl
  cases e with
  | said word => cases other
  | read item => exact wait_read N l item over
  | opened line => exact wait_opened N l line over
  | died soon => exact wait_alone (l := l.hear N (.died soon)) rfl over
  | took bytes => exact (wait_isSome (l.hear N (.took bytes))).trans same
  | typed line input => exact (wait_isSome (l.hear N (.typed line input))).trans same
  | left line => exact (wait_isSome (l.hear N (.left line))).trans same
  | late => exact (wait_isSome (l.hear N .late)).trans same
  | silent => exact (wait_isSome (l.hear N .silent)).trans same

/-- A ledger that waits for nothing waits for nothing once its worker says a round that takes all
the holder read since. -/
private theorem wait_taken (N : Hold.Notes) (l : Hold.Ledger) (reads : List Session.Event)
    (r : Hold.Round) (within : l.told ≤ l.waiting.length) (early : l.waiting = [] → l.late = false)
    (over : l.over = false) (all : reads.length ≤ r.took) (idle : l.wait = none) :
    (((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).hear N (.said (.round r))).wait =
      none := by
  obtain ⟨talking, asked, empty⟩ := idle_of_awaits ((wait_none over).mp idle)
  have told : l.told = l.waiting.length :=
    Nat.le_antisymm within
      (by
        rewrite [empty]
        exact Nat.zero_le _)
  obtain ⟨talks, asks, runs, length, tells⟩ := reads_told N l reads talking (early empty) told
  have still :
    (((reads.map Hold.Event.read).foldl (Hold.Ledger.hear N) l).hear N (.said (.round r))).over =
      false :=
    runs.trans over
  refine (wait_none still).mpr ?_
  refine awaits_taken N _ r talks (asks.trans asked) (tells.trans length.symm) ?_
  rewrite [length, empty]
  show 0 + reads.length ≤ r.took
  omega

/-- A ledger that waits for nothing waits for nothing once a client came and its worker said a
round. -/
private theorem wait_answered (N : Hold.Notes) (l : Hold.Ledger) (line : Nat) (r : Hold.Round)
    (over : l.over = false) (idle : l.wait = none) :
    ((l.hear N (.opened line)).hear N (.said (.round r))).wait = none := by
  obtain ⟨talking, asked, empty⟩ := idle_of_awaits ((wait_none over).mp idle)
  refine
    (wait_none (l := Hold.Ledger.hear N (Hold.Ledger.hear N l (.opened line)) (.said (.round r)))
          over).mpr
      ?_
  show
    (!l.talking || ((l.asked || l.nudges (.opened line)) && !(r.took != 0 || l.waiting.isEmpty)) ||
        !(l.waiting.drop ((l.hear N (.opened line)).takes r)).isEmpty) =
      false
  rewrite [talking, empty]
  simp

/-- A wait twice as long as one of so many stalls, at most the longest: that of one stall more. -/
private theorem doubled (m stalls : Nat) :
    m * 2 ^ min (stalls + 1) Hold.stallDoublings =
      min (2 * (m * 2 ^ min stalls Hold.stallDoublings)) (m * 2 ^ Hold.stallDoublings) := by
  show m * 2 ^ min (stalls + 1) 4 = min (2 * (m * 2 ^ min stalls 4)) (m * 2 ^ 4)
  rcases Nat.lt_or_ge stalls 4 with few | many
  · have step : 2 * (m * 2 ^ stalls) = m * 2 ^ (stalls + 1) := by
      rewrite [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm 2]
      rfl
    have most : m * 2 ^ (stalls + 1) ≤ m * 2 ^ 4 :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) few)
    rewrite [Nat.min_eq_left (show stalls + 1 ≤ 4 from few),
      Nat.min_eq_left (show stalls ≤ 4 from Nat.le_of_lt few), step, Nat.min_eq_left most]
    rfl
  · rewrite [Nat.min_eq_right (show 4 ≤ stalls + 1 from Nat.le_succ_of_le many),
      Nat.min_eq_right many]
    exact (Nat.min_eq_right (Nat.le_mul_of_pos_left _ (by decide))).symm

/-- A ledger's wait: `stallMs` at least and `stallMs * 2 ^ stallDoublings` at most, twice as long
once it ended in silence, begun anew by nothing that is not the worker's, and begun anew by a round
that takes an item. -/
private theorem wait_bounds (N : Hold.Notes) (l : Hold.Ledger) (w : Hold.Wait)
    (over : l.over = false) (awaited : l.wait = some w) :
    Hold.stallMs ≤ w.ms ∧
      w.ms ≤ Hold.stallMs * 2 ^ Hold.stallDoublings ∧
      (l.hear N .silent).wait.map (·.ms) =
        some (min (2 * w.ms) (Hold.stallMs * 2 ^ Hold.stallDoublings)) ∧
      (∀ (e : Hold.Event) (next : Hold.Wait),
        e.gets = false → (l.hear N e).wait = some next → next.nth = w.nth) ∧
      ∀ (r : Hold.Round) (next : Hold.Wait),
        r.took ≠ 0 →
          l.talking = true → (l.hear N (.said (.round r))).wait = some next → next.nth ≠ w.nth := by
  obtain ⟨both, rfl⟩ := wait_some awaited
  have awaits : l.awaits = true := by
    rewrite [over] at both
    cases known : l.awaits
    · rewrite [known] at both
      cases both
    · rfl
  refine
    ⟨Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)),
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)), ?_,
      fun e next other came => ?_, fun r next took talking came => ?_⟩
  · show
      (if l.awaits && !l.over then
              some
                ({ nth := l.waits + 1,
                   ms :=
                     Hold.stallMs *
                       2 ^
                         min (if l.awaits && !l.over then l.stalls + 1 else l.stalls)
                           Hold.stallDoublings } :
                  Hold.Wait)
            else none).map
          (·.ms) =
        _
    rewrite [both]
    exact congrArg some (doubled _ _)
  · obtain ⟨still, rfl⟩ := wait_some came
    show (l.hear N e).waits = l.waits
    cases e with
    | read item =>
      show (if l.awaits then l.waits else l.waits + 1) = l.waits
      rewrite [awaits]
      rfl
    | opened line =>
      show (if l.awaits then l.waits else l.waits + 1) = l.waits
      rewrite [awaits]
      rfl
    | said word =>
      cases word with
      | round
        r =>
        have none : r.took = 0 := by
          have quiet : (r.took != 0) = false := other
          simpa using quiet
        show (if l.talking && l.advances r then l.waits + 1 else l.waits) = l.waits
        split
        · rename_i got
          rewrite [Bool.and_eq_true] at got
          have empty : l.waiting = [] := by simpa [Hold.Ledger.advances, none] using got.2
          have idle : (l.hear N (.said (.round r))).awaits = false := by
            show
              (!l.talking || (l.asked && !l.advances r) || !(l.waiting.drop (l.takes r)).isEmpty) =
                false
            rewrite [got.1, got.2, empty]
            simp
          rewrite [idle] at still
          cases still
        · rfl
      | here exe => cases other
      | pause => cases other
      | alone => rfl
      | base after packed => rfl
      | over => rfl
    | died soon => cases other
    | silent => cases other
    | took bytes => rfl
    | typed line input => rfl
    | left line => rfl
    | late => rfl
  · obtain ⟨-, rfl⟩ := wait_some came
    show (if l.talking && l.advances r then l.waits + 1 else l.waits) ≠ l.waits
    have advanced : l.advances r = true := by
      show (r.took != 0 || l.waiting.isEmpty) = true
      rewrite [bne_iff_ne.mpr took]
      rfl
    rewrite [talking, advanced]
    exact Nat.succ_ne_self _

/-- **No worker keeps a session**, of any holder that does what its ledger says
(`Hold.HolderExact`). -/
theorem noWorkerKeeps_of_exact {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H) :
    NoWorkerKeeps H := by
  intro exe own base heard running
  have sound := sound_after N exe own base heard
  have over := sound.over running
  have waits (heard : List Hold.Event) :
    H.awaits (H.after exe own base heard) = (Hold.Ledger.after N exe own base heard).wait :=
    (exact.2.2 exe own base heard).2.2.1
  have does (e : Hold.Event) :
    (H.step (H.after exe own base heard) e).2 = (Hold.Ledger.after N exe own base heard).does N e :=
    (exact.2.2 exe own base heard).2.2.2 e
  refine
    ⟨fun alone => ?_, fun e => ?_, fun line => ⟨?_, ?_⟩, fun e needs idle => ?_,
      fun e other awaited => ?_, fun reads r all idle => ?_, fun line r idle => ?_, fun w awaited =>
      ?_, ?_, fun e buried => ?_, fun soon => ?_⟩
  · rewrite [waits]
    exact wait_alone (sound.talking.trans alone) over
  · rewrite [waits, after_snoc]
    exact wait_read N _ e over
  · rewrite [waits, after_snoc]
    exact wait_opened N _ line over
  · rewrite [does, waits]
    exact nudged N _ line over
  · rewrite [waits] at idle
    rewrite [waits, after_snoc]
    exact wait_needs N _ e sound.within over needs idle
  · rewrite [waits] at awaited
    rewrite [waits, after_snoc]
    exact wait_kept N _ e over other awaited
  · rewrite [waits] at idle
    rewrite [waits, after_snoc, after_append]
    exact wait_taken N _ reads r sound.within sound.early over all idle
  · rewrite [waits] at idle
    rewrite [waits, after_append]
    exact wait_answered N _ line r over idle
  · rewrite [waits] at awaited
    obtain ⟨least, most, silent, same, anew⟩ := wait_bounds N _ w over awaited
    refine ⟨least, most, ?_, fun e next other came => ?_, fun r next took staffed came => ?_⟩
    · rewrite [waits, after_snoc]
      exact silent
    · rewrite [waits, after_snoc] at came
      exact same e next other came
    · rewrite [waits, after_snoc] at came
      exact anew r next took (sound.talking.trans staffed) came
  · rewrite [does, waits]
    exact does_silent N _
  · rewrite [does] at buried
    exact bury_silent N _ e buried
  · rewrite [does, does_died, over]
    exact ⟨_, _, rfl⟩

/-- What a holder that keeps to its ledger awaits of its worker: what the ledger says. -/
private theorem awaits_eq {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (heard : List Hold.Event) :
    H.awaits (H.after "" false .empty heard) = (Hold.Ledger.after N "" false .empty heard).wait :=
  (exact.2.2 "" false .empty heard).2.2.1

/-- A ledger awaits its first worker as it begins: its first wait, of the least time. -/
private theorem wait_begin (N : Hold.Notes) :
    (Hold.Ledger.after N "" false .empty []).wait = some { nth := 0, ms := Hold.stallMs } := rfl

/-- A ledger whose first wait ended in silence waits again, twice as long. -/
private theorem wait_silent (N : Hold.Notes) :
    (Hold.Ledger.after N "" false .empty [.silent]).wait =
      some { nth := 1, ms := Hold.stallMs * 2 } := rfl

/-- A ledger awaits nothing of a worker that came to a session of which it read nothing. -/
private theorem wait_here (N : Hold.Notes) :
    (Hold.Ledger.after N "" false .empty [.said (.here "")]).wait = none := rfl

/-- `no_worker_keeps` rejects a holder that ends no worker, of any that does what its ledger says:
it does nothing as its wait for its first worker ends in silence. -/
theorem not_noWorkerKeeps_buriesNone {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.buriesNone H) := by
  intro wrong
  have buried :
    ((H.step (H.after "" false .empty []) .silent).2.filter fun
        | .bury => false
        | _ => true) =
      if (H.awaits (H.after "" false .empty [])).isSome then [Hold.Effect.bury] else [] :=
    (wrong "" false .empty [] rfl).2.2.2.2.2.2.2.2.1
  rewrite [awaits_eq exact, wait_begin] at buried
  have mem :
    Hold.Effect.bury ∈
      (H.step (H.after "" false .empty []) .silent).2.filter fun
        | .bury => false
        | _ => true := by
    rewrite [buried]
    exact List.mem_singleton.mpr rfl
  exact Bool.false_ne_true (List.mem_filter.mp mem).2

/-- `no_worker_keeps` rejects a holder that awaits nothing of its workers, whatever holder it is
otherwise: it awaits no worker as it begins, when none hears it. -/
theorem not_noWorkerKeeps_awaitsNone (H : Hold.Holder) :
    ¬NoWorkerKeeps (Hold.Holder.awaitsNone H) := by
  intro wrong
  have awaited : (none : Option Hold.Wait).isSome = true := (wrong "" false .empty [] rfl).1 rfl
  cases awaited

/-- `no_worker_keeps` rejects a holder that waits ten minutes for a worker, of any that does what
its ledger says: its first wait is longer than the longest one. -/
theorem not_noWorkerKeeps_waitsWorkersLong {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.waitsWorkersLong H) := by
  intro wrong
  have awaited :
    (H.awaits (H.after "" false .empty [])).map (fun w => { w with ms := 600000 }) =
      some { nth := 0, ms := 600000 } := by
    rewrite [awaits_eq exact, wait_begin]
    rfl
  have most : (600000 : Nat) ≤ Hold.stallMs * 2 ^ Hold.stallDoublings :=
    ((wrong "" false .empty [] rfl).2.2.2.2.2.2.2.1 _ awaited).2.1
  exact absurd most (by decide)

/-- `no_worker_keeps` rejects a holder that waits a tenth of a second for a worker, of any that does
what its ledger says: its first wait is shorter than the shortest one. -/
theorem not_noWorkerKeeps_waitsWorkersBriefly {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.waitsWorkersBriefly H) := by
  intro wrong
  have awaited :
    (H.awaits (H.after "" false .empty [])).map (fun w => { w with ms := 100 }) =
      some { nth := 0, ms := 100 } := by
    rewrite [awaits_eq exact, wait_begin]
    rfl
  have least : Hold.stallMs ≤ (100 : Nat) :=
    ((wrong "" false .empty [] rfl).2.2.2.2.2.2.2.1 _ awaited).1
  exact absurd least (by decide)

/-- `no_worker_keeps` rejects a holder that waits as long for each worker, of any that does what its
ledger says: its wait is no longer once its first one ended in silence. -/
theorem not_noWorkerKeeps_forgetsStalls {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.forgetsStalls H) := by
  intro wrong
  have awaited :
    (H.awaits (H.after "" false .empty [])).map (fun w => { w with ms := Hold.stallMs }) =
      some { nth := 0, ms := Hold.stallMs } := by
    rewrite [awaits_eq exact, wait_begin]
    rfl
  have twice :
    ((H.awaits (H.after "" false .empty [.silent])).map
            (fun w => { w with ms := Hold.stallMs })).map
        (·.ms) =
      some (min (2 * Hold.stallMs) (Hold.stallMs * 2 ^ Hold.stallDoublings)) :=
    ((wrong "" false .empty [] rfl).2.2.2.2.2.2.2.1 _ awaited).2.2.1
  rewrite [awaits_eq exact, wait_silent] at twice
  exact absurd twice (by decide)

/-- `no_worker_keeps` rejects a holder that asks no worker for a round as a client comes, of any
that does what its ledger says: it asks nothing of a worker of which it awaits nothing. -/
theorem not_noWorkerKeeps_nudgesNone {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.nudgesNone H) := by
  intro wrong
  have idle : H.awaits (H.after "" false .empty [.said (.here "")]) = none := by
    rewrite [awaits_eq exact]
    exact wait_here N
  have asked :
    Hold.Effect.tell Hold.nudge ∈
      (H.step (H.after "" false .empty [.said (.here "")]) (.opened 0)).2.filter fun
        | .tell (.took 0) => false
        | _ => true :=
    ((wrong "" false .empty [.said (.here "")] rfl).2.2.1 0).2.mpr idle
  exact Bool.false_ne_true (List.mem_filter.mp asked).2

/-- `no_worker_keeps` rejects a holder that asks its worker for a round each time a client comes, of
any that does what its ledger says: it asks while it awaits its first worker. -/
theorem not_noWorkerKeeps_nudgesAgain {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.nudgesAgain H) := by
  intro wrong
  have asked :
    Hold.Effect.tell Hold.nudge ∈
      Hold.Effect.tell Hold.nudge :: (H.step (H.after "" false .empty []) (.opened 0)).2 :=
    List.mem_cons_self
  have idle : H.awaits (H.after "" false .empty []) = none :=
    ((wrong "" false .empty [] rfl).2.2.1 0).2.mp asked
  rewrite [awaits_eq exact, wait_begin] at idle
  cases idle

/-- `no_worker_keeps` rejects a holder that awaits its worker at all times, of any that does what
its ledger says: it awaits a worker of which it asks a round as a client comes. -/
theorem not_noWorkerKeeps_buriesIdle {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.buriesIdle H) := by
  intro wrong
  have asked :
    Hold.Effect.tell Hold.nudge ∈
      (H.step (H.after "" false .empty [.said (.here "")]) (.opened 0)).2 := by
    rewrite [(exact.2.2 "" false .empty [.said (.here "")]).2.2.2]
    exact (nudged N _ 0 rfl).mpr (wait_here N)
  have idle :
    some
        ((H.awaits (H.after "" false .empty [.said (.here "")])).getD
          { nth := 0, ms := Hold.stallMs }) =
      none :=
    ((wrong "" false .empty [.said (.here "")] rfl).2.2.1 0).2.mp asked
  cases idle

/-- `no_worker_keeps` rejects a holder that ends its worker as a client comes, whatever holder it is
otherwise: a client's coming is no wait's end. -/
theorem not_noWorkerKeeps_buriesComing (H : Hold.Holder) :
    ¬NoWorkerKeeps (Hold.Holder.buriesComing H) := by
  intro wrong
  have buried :
    Hold.Effect.bury ∈ (H.step (H.after "" false .empty []) (.opened 0)).2 ++ [Hold.Effect.bury] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have silent : Hold.Event.opened 0 = .silent :=
    (wrong "" false .empty [] rfl).2.2.2.2.2.2.2.2.2.1 (.opened 0) buried
  cases silent

/-- `no_worker_keeps` rejects a holder that begins to await its worker as something is typed, of any
that does what its ledger says: it awaits a worker of which it awaited nothing. -/
theorem not_noWorkerKeeps_awaitsTyped {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.awaitsTyped H) := by
  intro wrong
  have idle : H.awaits (H.after "" false .empty [.said (.here "")]) = none := by
    rewrite [awaits_eq exact]
    exact wait_here N
  have awaited :
    some
        ((H.awaits (H.after "" false .empty [.said (.here ""), .typed 0 key])).getD
          { nth := 0, ms := Hold.stallMs }) =
      none :=
    (wrong "" false .empty [.said (.here "")] rfl).2.2.2.1 (.typed 0 key) rfl idle
  cases awaited

/-- `no_worker_keeps` rejects a holder that awaits its worker no more once it read something,
whatever holder it is otherwise: it awaits nothing once it read one thing. -/
theorem not_noWorkerKeeps_awaitsUntilRead (H : Hold.Holder) :
    ¬NoWorkerKeeps (Hold.Holder.awaitsUntilRead H) := by
  intro wrong
  have awaited : (none : Option Hold.Wait).isSome = true :=
    (wrong "" false .empty [] rfl).2.1 .checkpointLate
  cases awaited

/-- `no_worker_keeps` rejects a holder that awaits its worker on once it read something, of any that
does what its ledger says: it awaits a worker that took the one thing it read. -/
theorem not_noWorkerKeeps_awaitsTaken {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.awaitsTaken H) := by
  intro wrong
  have idle : H.awaits (H.after "" false .empty [.said (.here "")]) = none := by
    rewrite [awaits_eq exact]
    exact wait_here N
  have awaited :
    some
        ((H.awaits
              (H.after "" false .empty
                [.said (.here ""), .read .checkpointLate, .said (.round { took := 1 })])).getD
          { nth := 0, ms := Hold.stallMs }) =
      none :=
    (wrong "" false .empty [.said (.here "")] rfl).2.2.2.2.2.1 [.checkpointLate] { took := 1 }
      (Nat.le_refl 1) idle
  cases awaited

/-- `no_worker_keeps` rejects a holder that awaits its worker on once a client came, of any that
does what its ledger says: it awaits a worker that said a round since. -/
theorem not_noWorkerKeeps_awaitsAnswered {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.awaitsAnswered H) := by
  intro wrong
  have idle : H.awaits (H.after "" false .empty [.said (.here "")]) = none := by
    rewrite [awaits_eq exact]
    exact wait_here N
  have awaited :
    some
        ((H.awaits
              (H.after "" false .empty
                [.said (.here ""), .opened 0, .said (.round { took := 0 })])).getD
          { nth := 0, ms := Hold.stallMs }) =
      none :=
    (wrong "" false .empty [.said (.here "")] rfl).2.2.2.2.2.2.1 0 { took := 0 } idle
  cases awaited

/-- `no_worker_keeps` rejects a holder whose wait each word of its worker's begins anew, of any that
does what its ledger says: its first wait begins anew as a worker says that it is alone. -/
theorem not_noWorkerKeeps_waitsAnewForWords {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.waitsAnewForWords H) := by
  intro wrong
  have awaited :
    (H.awaits (H.after "" false .empty [])).map (fun w => { w with nth := w.nth + 0 }) =
      some { nth := 0, ms := Hold.stallMs } := by
    rewrite [awaits_eq exact, wait_begin]
    rfl
  have next :
    (H.awaits (H.after "" false .empty [.said .alone])).map (fun w => { w with nth := w.nth + 1 }) =
      some { nth := 1, ms := Hold.stallMs } := by
    rewrite [awaits_eq exact]
    rfl
  have same : (1 : Nat) = 0 :=
    ((wrong "" false .empty [] rfl).2.2.2.2.2.2.2.1 _ awaited).2.2.2.1 (.said .alone) _ rfl next
  cases same

/-- `no_worker_keeps` rejects a holder whose wait never begins anew, of any that does what its
ledger says: its wait is the same once its worker took one of the two things it read. -/
theorem not_noWorkerKeeps_waitsOnce {N : Hold.Notes} {H : Hold.Holder}
    (exact : Hold.HolderExact N H) : ¬NoWorkerKeeps (Hold.Holder.waitsOnce H) := by
  intro wrong
  have awaited :
    (H.awaits
            (H.after "" false .empty
              [.said (.here ""), .read .checkpointLate, .read .checkpointLate])).map
        (fun w => { w with nth := 0 }) =
      some { nth := 0, ms := Hold.stallMs } := by
    rewrite [awaits_eq exact]
    rfl
  have next :
    (H.awaits
            (H.after "" false .empty
              [.said (.here ""), .read .checkpointLate, .read .checkpointLate,
                .said (.round { took := 1 })])).map
        (fun w => { w with nth := 0 }) =
      some { nth := 0, ms := Hold.stallMs } := by
    rewrite [awaits_eq exact]
    rfl
  exact
    ((wrong "" false .empty [.said (.here ""), .read .checkpointLate, .read .checkpointLate]
              rfl).2.2.2.2.2.2.2.1
          _ awaited).2.2.2.2
      { took := 1 } _ (by decide) rfl next rfl

/-- `no_worker_keeps` rejects a holder that starts no worker, whatever holder it is otherwise: it
starts none as its worker ends. -/
theorem not_noWorkerKeeps_startsNone (H : Hold.Holder) :
    ¬NoWorkerKeeps (Hold.Holder.startsNone H) := by
  intro wrong
  obtain ⟨image, failed, started⟩ := (wrong "" false .empty [] rfl).2.2.2.2.2.2.2.2.2.2 false
  have same :
    ((H.step (H.after "" false .empty []) (.died false)).2.filter fun
        | .run .. => false
        | _ => true) =
      [Hold.Effect.run image failed] :=
    started
  have mem :
    Hold.Effect.run image failed ∈
      (H.step (H.after "" false .empty []) (.died false)).2.filter fun
        | .run .. => false
        | _ => true := by
    rewrite [same]
    exact List.mem_singleton.mpr rfl
  exact Bool.false_ne_true (List.mem_filter.mp mem).2

end Linger.Session.Laws
