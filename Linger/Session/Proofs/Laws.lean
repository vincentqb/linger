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
* `nothingWaitsBelow_of_exact`: what the two ledgers say at what is typed (`client_typed`,
  `does_typed`), and what the holder's reads and hears of a thing that is not its keyboard's
  (`hears_hear`), of its patience's end (`reads_late`) and of a thing it did not read
  (`reads_hear`).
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
    simp only [trace, did, rest, (exact.2 exe own base pre).2.2]

/-- What such a holder does over all it hears, from its beginning. -/
private theorem begin_did {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event) :
    (trace H.step (H.begin exe own base) heard).2 =
      did N (Hold.Ledger.begin exe own base) heard := trace_did exact exe own base [] heard

/-- What such a holder does at the first thing it hears. -/
private theorem begin_does {N : Hold.Notes} {H : Hold.Holder} (exact : Hold.HolderExact N H)
    (exe : String) (own : Bool) (base : ByteArray) (e : Hold.Event) :
    (H.step (H.begin exe own base) e).2 = (Hold.Ledger.begin exe own base).does N e :=
  (exact.2 exe own base []).2.2 e

/-- What a ledger does about its worker once one ended: it starts another, but of a session that is
over. -/
private theorem staffs_died (N : Hold.Notes) (l : Hold.Ledger) (soon : Bool) :
    l.staffs N (.died soon) =
      if l.over then []
      else [.run (l.hear N (.died soon)).next (l.hear N (.died soon)).failed] := rfl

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
      rewrite [gaveOn_typed, typedOn_typed, rest, (exact.2 exe own base pre).2.2, does_given]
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
    | _ => rfl
  have told :
    ((l.tells N e).map Hold.Effect.tell).filterMap startOf =
      (if comes e then [l] else []).map Hold.Ledger.start := by
    cases e with
    | read
      item =>
      show ((if l.talking then _ else []).map Hold.Effect.tell).filterMap startOf = []
      split
      · exact items _
      · rfl
    | said word =>
      cases word with
      | here exe => exact congrArg (l.start :: ·) (items l.waiting)
      | _ => rfl
    | took
      bytes =>
      show
        ((if l.talking && (l.queue.take bytes).contains false then _ else []).map
                Hold.Effect.tell).filterMap
            startOf =
          []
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
  | opened line =>
    show l.noted <+: (if l.ended then l else _).noted
    split <;> exact List.prefix_refl _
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
    | opened line =>
      show (M.unpack (if l.ended then l else _).base).isSome = true
      split <;> exact base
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
    rewrite [(exact.2 "" true base [roundOf N events]).2.2]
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

/-- A holder's ledger reads what the program writes again once its worker is late. -/
private theorem reads_late (N : Hold.Notes) (l : Hold.Ledger) :
    (l.hear N .late).reads N = true := by
  show (!l.full N || l.full N) = true
  cases l.full N <;> rfl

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
          ((l.waiting.drop r.took).map fun e => (N.note [e]).size).sum ≤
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
  | opened line =>
    show (if l.ended then l else _).reads N = true
    split <;> exact reads
  | typed line input => exact reads
  | left line => exact reads
  | late => exact reads_late N l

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
  · rewrite [(exact.2 exe own base heard).2.2]
    exact does_typed N _ line input
  · rewrite [(exact.2 exe own base (heard ++ [e])).1, (exact.2 exe own base heard).1, after_snoc]
    exact hears_hear N _ e other
  · rewrite [(exact.2 exe own base (heard ++ [Hold.Event.late])).2.1, after_snoc]
    exact reads_late N _
  · rewrite [(exact.2 exe own base heard).2.1] at reads
    rewrite [(exact.2 exe own base (heard ++ [e])).2.1, after_snoc]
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
  rewrite [(exact.2 "" false .empty [.read e]).2.1] at reads
  have held : (Hold.Ledger.after N "" false .empty [.read e]).reads N = false := by
    simp [Hold.Ledger.after, Hold.Ledger.begin, Hold.Ledger.hear, Hold.Ledger.reads,
      Hold.Ledger.keeps, Hold.Ledger.loses, Hold.Ledger.full, Hold.Ledger.held, large]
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

end Linger.Session.Laws
