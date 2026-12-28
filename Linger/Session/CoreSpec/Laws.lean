module

public import Linger.Session.CoreSpec.Hold

public section

/-! # Linger.Session.CoreSpec.Laws — what a session keeps to, from end to end

Four laws, in the order in which linger gives way: the program comes first, what is typed to it
second, and what is shown of it last. Each is stated over a whole history of the parts it names,
whatever becomes of the rest, and rests on the world only through a claim that a check observes. -/

namespace Linger.Session.Hold

/-! ## What reaches the program -/

/-- The bytes an effect of a holder's gives the program to read. -/
@[expose]
def Effect.given : Effect → List UInt8
  | .give input => input.data.toList
  | _ => []

/-- What an effect of a holder's asks of the program. -/
@[expose]
def Effect.asked : Effect → List Ask
  | .ask a => [a]
  | _ => []

/-- The bytes that a thing a holder hears brings the program: what is typed on a line, and what a
round gives. -/
@[expose]
def Event.brings : Event → List UInt8
  | .typed _ input => input.data.toList
  | .said (.round r) => r.input.data.toList
  | _ => []

/-- What a thing a holder hears asks of the program: what a round asks. -/
@[expose]
def Event.asks : Event → List Ask
  | .said (.round r) => r.asks
  | _ => []

/-- The bytes a holder heard typed on a line, over all it heard, in order. -/
@[expose]
def typedOn (line : Nat) (heard : List Event) : List UInt8 :=
  heard.flatMap fun
    | .typed l input => if l = line then input.data.toList else []
    | _ => []

/-- What a holder gave the program of a line, each time as it heard something typed on it, over all
it heard from a state, in order. -/
@[expose]
def Holder.gaveOn (H : Holder) (line : Nat) (s : H.State) : List Event → List UInt8
  | [] => []
  | e :: rest =>
    (match e with
      | .typed l _ => if l = line then (H.step s e).2.flatMap Effect.given else []
      | _ => []) ++
      Holder.gaveOn H line (H.step s e).1 rest

/-- The starts a holder told its workers, over all it heard from a state, in order. -/
@[expose]
def Holder.starts (H : Holder) (s : H.State) (heard : List Event) : List Start :=
  (trace H.step s heard).2.filterMap fun
    | .tell (.start start) => some start
    | _ => none

/-! ## What waits for what -/

/-- Whether a thing a holder hears is its keyboard's: a line's opening, what is typed on it, its
end, what the program read of what it was given, or the program's end. -/
@[expose]
def Event.ofKeys : Event → Bool
  | .opened _ | .typed .. | .left _ | .took _ => true
  | .read e => isEnd e
  | _ => false

/-- Whether a thing a holder hears is something it read of the program or of the system. -/
@[expose]
def Event.isRead : Event → Bool
  | .read _ => true
  | _ => false

end Linger.Session.Hold

namespace Linger.Session.Attach

/-- What a client typed on its session's keyboard, over all that became of it from a state, in
order. -/
@[expose]
def Machine.wrote {P : Type} (M : Machine P) (s : M.S) (events : List Event) : List UInt8 :=
  (trace M.step s events).2.flatMap fun
    | .type bytes => bytes
    | _ => []

/-- What an attach types over all that becomes of it, from what it came to before, in order: at each
event that can become of it, what `Ledger.types` says. -/
@[expose]
def Ledger.typedOver {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (l : Ledger) : List Event → List UInt8
  | [] => []
  | e :: rest =>
    (if l.can e then l.types W mode e else []) ++
      Ledger.typedOver W see edge blank mode (l.after W see edge blank mode e) rest

end Linger.Session.Attach

namespace Linger.Session.Laws

/-! ## 1. The program -/

/-- **Nothing touches a session's program but what is typed to it and what its session's rounds give
and ask** (`program_untouched`), of a holder's machine (`H`): over everything a holder hears, the
program is given the bytes typed on its lines and those its rounds give, each once and in the order
heard, and is asked what its rounds ask, and nothing else, whatever its workers and its clients
do. -/
@[expose, reducible]
def ProgramUntouched (H : Hold.Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event),
    (trace H.step (H.begin exe own base) heard).2.flatMap Hold.Effect.given =
        heard.flatMap Hold.Event.brings ∧
      (trace H.step (H.begin exe own base) heard).2.flatMap Hold.Effect.asked =
        heard.flatMap Hold.Event.asks

/-! ## 2. What is typed -/

/-- **A line carried what its client typed**, of a client's machine (`C`), of what the reads of a
channel give of the bytes that went into it (`read`), of all that became of the client and of all
its session's holder heard: what the holder heard typed on the line is what its reads give of the
first `taken` bytes the client typed. -/
@[expose, reducible]
def Carried {P : Type} (C : Attach.Machine P) (read : List UInt8 → List UInt8) (mode : Mode)
    (cols rows : UInt32) (events : List Attach.Event) (heard : List Hold.Event) (line taken : Nat) :
    Prop := Hold.typedOn line heard = read ((C.wrote (C.start mode cols rows) events).take taken)

/-- **All that is typed arrives, once and in order** (`typed_arrives`), of the wire (`W`), a
terminal's parser, a holder's machine (`H`), all that became of a client and all its session's
holder heard: of a line that carried the first `taken` bytes its client typed (`Carried`), the
program was given exactly the first `taken` bytes of what the client's person typed and of the line
a resume offered (`Attach.Ledger.typedOver`), each as the holder heard it, whatever the client's
connection and the session's workers did. -/
@[expose, reducible]
def TypedArrives {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (H : Hold.Holder) (mode : Mode) (cols rows : UInt32) (events : List Attach.Event)
    (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat) :
    Prop :=
  H.gaveOn line (H.begin exe own base) heard =
    (Attach.Ledger.typedOver W see edge blank mode { size := (cols, rows) } events).take taken

/-! ## 3. What is shown -/

/-- **Late, never wrong**, of what a history comes to (`run`), a view of that (`view`), a history
(`h`), what was shown of it, in order (`shown`), and whether more is owed (`owed`): each thing shown
is the view of the history up to some point, the points never go back, and once nothing is owed the
last thing shown is the view of the whole history. -/
@[expose, reducible]
def LateNeverWrong {E S A : Type} (run : List E → S) (view : S → A) (h : List E) (shown : List A)
    (owed : Bool) : Prop :=
  ∃ seen : List Nat,
    seen.Pairwise (· ≤ ·) ∧
      (∀ n ∈ seen, n ≤ h.length) ∧
      shown = seen.map (fun n => view (run (h.take n))) ∧
      (owed = false → shown.getLast? = some (view (run h)))

/-- **A session never goes back, whichever worker serves it** (`views_true`), of linger's notes
(`N`), a holder's machine (`H`) and how a worker takes a session up (`W`), of any session machine
(`M`) and everything a holder that began with a session in the state `s₀` heard: the sessions its
workers took up, one after another, and the one that a worker that comes now takes up, are the
session as the rounds said before each left it, late and never wrong (`LateNeverWrong`), and the
last is the session as all of them left it. -/
@[expose, reducible]
def ViewsTrue (N : Hold.Notes) (H : Hold.Holder) (W : Hold.Worker) {V Plan : Type}
    (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray) (s₀ : M.State)
    (heard : List Hold.Event) (here : String) : Prop :=
  LateNeverWrong (fun events => (trace M.step s₀ events).1) (fun s => s)
    ((Hold.Ledger.after N exe own base heard).before N 0)
    ((H.starts (H.begin exe own base) (heard ++ [Hold.Event.said (.here here)])).filterMap
      fun start => (W.resume M start).map (·.st))
    false

/-! ## 4. What waits for what -/

/-- **Nothing waits for anything less important than itself** (`nothing_waits_below`), of the wire
(`W`), a terminal's parser, a client's machine (`C`) and a holder's machine (`H`), after every
history of each: a client types what its person types as it comes, whatever its connection holds; it
reads what they type a whole read at a time while the session's keyboard has yet to take less than
`holdCap` of it, whatever they have yet to take of what it showed them; it reads its connection only
while they have yet to take less than `showCap`; and once it is over it goes on while it holds what
it typed, and ends once its leaving took `leaveMs`. A holder gives the program what is typed as it
hears it, and what it reads of its lines changes only with its keyboard (`Event.ofKeys`), never with
a worker or with what the program writes; and it reads what the program writes again once it has
waited `heldMs` for a worker (`Event.late`), and nothing but what the program writes stops it
reading. -/
@[expose, reducible]
def NothingWaitsBelow {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (C : Attach.Machine P) (H : Hold.Holder) : Prop :=
  (∀ (mode : Mode) (cols rows : UInt32) (events : List Attach.Event),
      (∀ bytes : List UInt8,
          (C.step (C.after (C.start mode cols rows) events) (.typed bytes)).2 =
            if
                (Attach.Ledger.of W see edge blank mode cols rows events).over ||
                  mode == .readOnly ||
                  bytes.isEmpty then
              []
            else [.type bytes]) ∧
        (C.wants (C.after (C.start mode cols rows) events)).keys =
          (if (Attach.Ledger.of W see edge blank mode cols rows events).over then 0
          else Attach.room (Attach.Ledger.of W see edge blank mode cols rows events).held) ∧
        (∀ count : Nat,
          (C.wants (C.after (C.start mode cols rows) (events ++ [.showed count]))).keys =
            (C.wants (C.after (C.start mode cols rows) events)).keys) ∧
        ((C.wants (C.after (C.start mode cols rows) events)).hears = true →
          (Attach.Ledger.of W see edge blank mode cols rows events).owed < Attach.showCap) ∧
        ((Attach.Ledger.of W see edge blank mode cols rows events).over = true →
          (Attach.Ledger.of W see edge blank mode cols rows events).spent = false →
          (Attach.Ledger.of W see edge blank mode cols rows events).held ≠ 0 →
          (C.wants (C.after (C.start mode cols rows) events)).stays = true) ∧
        (C.wants (C.after (C.start mode cols rows) (events ++ [.late]))).stays =
          !(Attach.Ledger.of W see edge blank mode cols rows events).over) ∧
    C.patience = Attach.leaveMs ∧
    H.patience = Hold.heldMs ∧
    ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event),
      (∀ (line : Nat) (input : ByteArray),
          (H.step (H.after exe own base heard) (Hold.Event.typed line input)).2 =
            if input.isEmpty then [] else [Hold.Effect.give input]) ∧
        (∀ e : Hold.Event,
          e.ofKeys = false →
            H.hears (H.after exe own base (heard ++ [e])) = H.hears (H.after exe own base heard)) ∧
        H.reads (H.after exe own base (heard ++ [Hold.Event.late])) = true ∧
        ∀ e : Hold.Event,
          e.isRead = false →
            H.reads (H.after exe own base heard) = true →
            H.reads (H.after exe own base (heard ++ [e])) = true

end Linger.Session.Laws
