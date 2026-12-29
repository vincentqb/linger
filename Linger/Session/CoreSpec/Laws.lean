module

public import Linger.Session.CoreSpec.Hold

public section

namespace Linger.Session.Hold

@[expose]
def Effect.given : Effect → List UInt8
  | .give input => input.data.toList
  | _ => []

@[expose]
def Effect.asked : Effect → List Ask
  | .ask a => [a]
  | _ => []

@[expose]
def Event.brings : Event → List UInt8
  | .typed _ input => input.data.toList
  | .said (.round r) => r.input.data.toList
  | _ => []

@[expose]
def Event.asks : Event → List Ask
  | .said (.round r) => r.asks
  | _ => []

@[expose]
def typedOn (line : Nat) (heard : List Event) : List UInt8 :=
  heard.flatMap fun
    | .typed l input => if l = line then input.data.toList else []
    | _ => []

@[expose]
def Holder.gaveOn (H : Holder) (line : Nat) (s : H.State) : List Event → List UInt8
  | [] => []
  | e :: rest =>
    (match e with
      | .typed l _ => if l = line then (H.step s e).2.flatMap Effect.given else []
      | _ => []) ++
      Holder.gaveOn H line (H.step s e).1 rest

@[expose]
def Holder.starts (H : Holder) (s : H.State) (heard : List Event) : List Start :=
  (trace H.step s heard).2.filterMap fun
    | .tell (.start start) => some start
    | _ => none

@[expose]
def Effect.item : Effect → List ByteArray
  | .tell (.item note) => [note]
  | _ => []

@[expose]
def Holder.owes (H : Holder) (s : H.State) (here : String) : List ByteArray :=
  (H.step s (.said (.here here))).2.flatMap Effect.item

@[expose]
def Event.isLate : Event → Bool
  | .late => true
  | _ => false

@[expose]
def Event.ofKeys : Event → Bool
  | .opened _ | .typed .. | .left _ | .took _ => true
  | .read e => isEnd e
  | _ => false

@[expose]
def Event.isRead : Event → Bool
  | .read _ => true
  | _ => false

@[expose]
def staffed (heard : List Event) : Bool :=
  heard.foldl
    (fun was e =>
      match e with
      | .said (.here _) => true
      | .said .pause | .died _ => false
      | _ => was)
    false

@[expose]
def Event.isSaid : Event → Bool
  | .said _ => true
  | _ => false

@[expose]
def Event.isOver : Event → Bool
  | .said .over => true
  | _ => false

@[expose]
def Event.needs : Event → Bool
  | .read _ | .opened _ | .died _ | .said .pause => true
  | _ => false

@[expose]
def Event.gets : Event → Bool
  | .said (.here _) | .said .pause | .died _ | .silent => true
  | .said (.round r) => r.took != 0
  | _ => false

end Linger.Session.Hold

namespace Linger.Session.Attach

@[expose]
def Machine.wrote {P : Type} (M : Machine P) (s : M.S) (events : List Event) : List UInt8 :=
  (trace M.step s events).2.flatMap fun
    | .type bytes => bytes
    | _ => []

@[expose]
def Ledger.typedOver {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (mode : Mode) (l : Ledger) : List Event → List UInt8
  | [] => []
  | e :: rest =>
    (if l.can e then l.types W mode e else []) ++
      Ledger.typedOver W see edge blank mode (l.after W see edge blank mode e) rest

end Linger.Session.Attach

namespace Linger.Session.Laws

@[expose, reducible]
def ProgramUntouched (H : Hold.Holder) : Prop :=
  ∀ (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event),
    (trace H.step (H.begin exe own base) heard).2.flatMap Hold.Effect.given =
        heard.flatMap Hold.Event.brings ∧
      (trace H.step (H.begin exe own base) heard).2.flatMap Hold.Effect.asked =
        heard.flatMap Hold.Event.asks

@[expose, reducible]
def Carried {P : Type} (C : Attach.Machine P) (read : List UInt8 → List UInt8) (mode : Mode)
    (cols rows : UInt32) (events : List Attach.Event) (heard : List Hold.Event) (line taken : Nat) :
    Prop := Hold.typedOn line heard = read ((C.wrote (C.start mode cols rows) events).take taken)

@[expose, reducible]
def TypedArrives {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool)
    (blank : P) (H : Hold.Holder) (mode : Mode) (cols rows : UInt32) (events : List Attach.Event)
    (exe : String) (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat) :
    Prop :=
  H.gaveOn line (H.begin exe own base) heard =
    (Attach.Ledger.typedOver W see edge blank mode { size := (cols, rows) } events).take taken

@[expose, reducible]
def LateNeverWrong {E S A : Type} (run : List E → S) (view : S → A) (h : List E) (shown : List A)
    (owed : Bool) : Prop :=
  ∃ seen : List Nat,
    seen.Pairwise (· ≤ ·) ∧
      (∀ n ∈ seen, n ≤ h.length) ∧
      shown = seen.map (fun n => view (run (h.take n))) ∧
      (owed = false → shown.getLast? = some (view (run h)))

@[expose, reducible]
def ViewsTrue (N : Hold.Notes) (H : Hold.Holder) (W : Hold.Worker) {V Plan : Type}
    (M : Machine V Plan) (exe : String) (own : Bool) (base : ByteArray) (s₀ : M.State)
    (heard : List Hold.Event) (here : String) : Prop :=
  LateNeverWrong (fun events => (trace M.step s₀ events).1) (fun s => s)
    ((Hold.Ledger.after N exe own base heard).before N 0)
    ((H.starts (H.begin exe own base) (heard ++ [Hold.Event.said (.here here)])).filterMap
      fun start => (W.resume M start).map (·.st))
    false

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
