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

/-! ## What a holder keeps for its workers -/

/-- The note of the item an effect of a holder's tells its worker. -/
@[expose]
def Effect.item : Effect → List ByteArray
  | .tell (.item note) => [note]
  | _ => []

/-- The notes of the items a holder would tell a worker that came now, in order: all that waits. -/
@[expose]
def Holder.owes (H : Holder) (s : H.State) (here : String) : List ByteArray :=
  (H.step s (.said (.here here))).2.flatMap Effect.item

/-- Whether a thing a holder hears is that its workers are late. -/
@[expose]
def Event.isLate : Event → Bool
  | .late => true
  | _ => false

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

/-! ## What a holder awaits of its worker -/

/-- Whether a worker hears a holder after all it heard: one said that it is here, and has neither
ended nor said that its image is replaced since. -/
@[expose]
def staffed (heard : List Event) : Bool :=
  heard.foldl
    (fun was e =>
      match e with
      | .said (.here _) => true
      | .said .pause | .died _ => false
      | _ => was)
    false

/-- Whether a thing a holder hears is a word of its worker's. -/
@[expose]
def Event.isSaid : Event → Bool
  | .said _ => true
  | _ => false

/-- Whether a thing a holder hears is its worker's word that the session is over. -/
@[expose]
def Event.isOver : Event → Bool
  | .said .over => true
  | _ => false

/-- Whether a thing a holder hears can have it begin to await its worker: something it read, a
client that comes, a worker's end, and a worker's word that its image is replaced. -/
@[expose]
def Event.needs : Event → Bool
  | .read _ | .opened _ | .died _ | .said .pause => true
  | _ => false

/-- Whether a thing a holder hears can begin a wait for its worker anew: a worker's word that it is
here, that its image is replaced, or a round that took an item, a worker's end, and the end of a
wait. -/
@[expose]
def Event.gets : Event → Bool
  | .said (.here _) | .said .pause | .died _ | .silent => true
  | .said (.round r) => r.took != 0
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

/-- **What a program wrote last is never what a session loses** (`newest_kept`), of linger's notes
(`N`) and a holder's machine (`H`), after every history: whatever the holder read last, a worker
that comes is told last, however much the holder read ahead of its workers and whatever it shed. A
worker that took all it was told is told, as it says so, all that waits; and a worker that hears a
holder whose workers were never late is told each thing as the holder reads it. -/
@[expose, reducible]
def NewestKept (N : Hold.Notes) (H : Hold.Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event) (here : String),
    (∀ e : Session.Event,
        (H.owes (H.after exe own base (heard ++ [Hold.Event.read e])) here).getLast? =
          some (N.note [e])) ∧
      (∀ r : Hold.Round,
        Hold.staffed heard = true →
          (H.owes (H.after exe own base heard) here).length ≤ r.took →
          (H.step (H.after exe own base heard) (Hold.Event.said (.round r))).2.flatMap
              Hold.Effect.item =
            H.owes (H.after exe own base (heard ++ [Hold.Event.said (.round r)])) here) ∧
      ∀ e : Session.Event,
        Hold.staffed heard = true →
          heard.all (fun e => !e.isLate) = true →
          (H.step (H.after exe own base heard) (Hold.Event.read e)).2.flatMap Hold.Effect.item =
            [N.note [e]]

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
reading. How long a worker that gets nowhere may keep what is shown is `NoWorkerKeeps`'s to say. -/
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

/-- **No worker keeps a session** (`no_worker_keeps`), of a holder's machine (`H`), after every
history of a session that no worker said over: the holder awaits a worker while none hears it, once
it read anything of the program, and once a client came, of which it asks its worker for a round
(`nudge`) exactly when it awaited nothing; nothing else has it begin to wait (`Event.needs`),
nothing but a word of its worker's ends a wait, and a round that takes all it read since it awaited
nothing does, as any round once a client came. A wait lasts `stallMs` at least and
`stallMs * 2 ^ stallDoublings` at most, twice as long once one ended in silence; its time begins
anew for a worker that takes an item, and for nothing that is not the worker's (`Event.gets`). A
worker that got nowhere through a wait the holder ends, then and never else, and one that ended it
replaces at once. -/
@[expose, reducible]
def NoWorkerKeeps (H : Hold.Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event),
    heard.all (fun e => !e.isOver) = true →
      (Hold.staffed heard = false → (H.awaits (H.after exe own base heard)).isSome = true) ∧
        (∀ e : Session.Event,
          (H.awaits (H.after exe own base (heard ++ [Hold.Event.read e]))).isSome = true) ∧
        (∀ line : Nat,
          (H.awaits (H.after exe own base (heard ++ [Hold.Event.opened line]))).isSome = true ∧
            (Hold.Effect.tell Hold.nudge ∈
                (H.step (H.after exe own base heard) (Hold.Event.opened line)).2 ↔
              H.awaits (H.after exe own base heard) = none)) ∧
        (∀ e : Hold.Event,
          e.needs = false →
            H.awaits (H.after exe own base heard) = none →
            H.awaits (H.after exe own base (heard ++ [e])) = none) ∧
        (∀ e : Hold.Event,
          e.isSaid = false →
            (H.awaits (H.after exe own base heard)).isSome = true →
            (H.awaits (H.after exe own base (heard ++ [e]))).isSome = true) ∧
        (∀ (reads : List Session.Event) (r : Hold.Round),
          reads.length ≤ r.took →
            H.awaits (H.after exe own base heard) = none →
            H.awaits
                (H.after exe own base
                  (heard ++ reads.map Hold.Event.read ++ [Hold.Event.said (.round r)])) =
              none) ∧
        (∀ (line : Nat) (r : Hold.Round),
          H.awaits (H.after exe own base heard) = none →
            H.awaits
                (H.after exe own base
                  (heard ++ [Hold.Event.opened line, Hold.Event.said (.round r)])) =
              none) ∧
        (∀ w : Hold.Wait,
          H.awaits (H.after exe own base heard) = some w →
            Hold.stallMs ≤ w.ms ∧
              w.ms ≤ Hold.stallMs * 2 ^ Hold.stallDoublings ∧
              (H.awaits (H.after exe own base (heard ++ [Hold.Event.silent]))).map (·.ms) =
                some (min (2 * w.ms) (Hold.stallMs * 2 ^ Hold.stallDoublings)) ∧
              (∀ (e : Hold.Event) (next : Hold.Wait),
                e.gets = false →
                  H.awaits (H.after exe own base (heard ++ [e])) = some next → next.nth = w.nth) ∧
              ∀ (r : Hold.Round) (next : Hold.Wait),
                r.took ≠ 0 →
                  Hold.staffed heard = true →
                  H.awaits (H.after exe own base (heard ++ [Hold.Event.said (.round r)])) =
                    some next →
                  next.nth ≠ w.nth) ∧
        (H.step (H.after exe own base heard) Hold.Event.silent).2 =
          (if (H.awaits (H.after exe own base heard)).isSome then [Hold.Effect.bury] else []) ∧
        (∀ e : Hold.Event,
          Hold.Effect.bury ∈ (H.step (H.after exe own base heard) e).2 → e = Hold.Event.silent) ∧
        ∀ soon : Bool,
          ∃ (image : Option String) (failed : Nat),
            (H.step (H.after exe own base heard) (Hold.Event.died soon)).2 =
              [Hold.Effect.run image failed]

end Linger.Session.Laws
