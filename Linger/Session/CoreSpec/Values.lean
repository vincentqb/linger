module

public import Linger.Os.CoreSpec
public import Os.CoreSpec
public import Terminal.CoreSpec

public section

namespace Linger.Session

inductive Outcome where
  | exited (code : UInt8)
  | signaled (signal : UInt8)
  | unknown
  deriving Repr, DecidableEq, Inhabited

@[expose]
def Outcome.status : Outcome → UInt32
  | .exited code => code.toUInt32
  | .signaled signal => 128 + signal.toUInt32
  | .unknown => 125

@[expose]
def Outcome.answer : Outcome → Os.Answer
  | .unknown => .failed
  | outcome => .program outcome.status

@[expose]
def Outcome.interrupts : Outcome → Bool
  | .exited _ => false
  | .signaled _ | .unknown => true

structure Seen where
  progress : Option Terminal.Mediation.Progress
  running : Bool
  unseen : Bool
  asks : Bool
  askedAt : Option Nat := none
  deriving Repr, DecidableEq

structure Finished where
  cmdline : Terminal.Mediation.Cmdline
  status : Option Nat
  deriving Repr, DecidableEq

-- \cite{semantic-prompts}
structure Commands where
  running : Option Terminal.Mediation.Cmdline := none
  finished : Option Finished := none
  said : Option (Option Terminal.Mediation.Progress) := none
  deriving Repr, DecidableEq

@[expose]
def Commands.hear (c : Commands) : Terminal.Mediation.Mark → Commands
  | .prompt =>
    { c with
      running := none, said := none }
  | .input => c
  | .runs cmdline => { running := some cmdline, finished := none, said := none }
  | .finished status =>
    match c.running with
    | some cmdline => { running := none, finished := some ⟨cmdline, status⟩, said := none }
    | none => { c with said := none }
  | .declares progress => { c with said := some progress }

@[expose]
def Commands.works (c : Commands) : Bool := c.running.isSome && c.said != some none

inductive Mode where
  | writable
  | readOnly
  deriving Repr, DecidableEq, Inhabited

inductive Record where
  | running (seen : Option Seen)
  | ended (outcome : Outcome)
  | saved (signal : UInt8)
  | dismissed
  deriving Repr, DecidableEq

inductive Ending where
  | program (outcome : Outcome)
  | saved (signal : UInt8)
  | dismissed
  deriving Repr, DecidableEq

@[expose]
def Ending.outlived : Ending → Bool
  | .saved _ => true
  | .program _ | .dismissed => false

@[expose]
def Ending.record : Ending → Record
  | .program outcome => .ended outcome
  | .saved signal => .saved signal
  | .dismissed => .dismissed

@[expose]
def Record.listedFields (outcomeFields : Outcome → List (String × String))
    (endingFields : Ending → List (String × String)) : Option Record → List (String × String)
  | some (.ended outcome) => outcomeFields outcome
  | some (.saved signal) => endingFields (.saved signal)
  | _ => []

@[expose]
def Ending.answer : Ending → Os.Answer
  | .program outcome => outcome.answer
  | .saved signal => .saved signal
  | .dismissed => .notFound

structure Records where
  sockets : List String
  checkpoints : List String
  endings : List String
  entries : List String := []
  locks : List String := []
  notifies : List String := []
  deriving Repr, DecidableEq

@[expose]
def Records.holds (r : Records) (key : String) : Bool :=
  r.sockets.contains key || r.notifies.contains key || r.checkpoints.contains key ||
    r.endings.contains key ||
    r.entries.contains key

@[expose]
def Locks.releaseOf (records : Records) (name : String) : Records :=
  { records with locks := records.locks.filter fun held => held != name || records.holds held }

end Linger.Session

namespace Linger.Session.Start

inductive Plan where
  | take
  | running
  | saved
  | ending
  deriving Repr, DecidableEq

inductive Resumption where
  | running
  | resume
  | missing
  | ending
  deriving Repr, DecidableEq

inductive Heard where
  | nobody
  | ended
  | live
  deriving Repr, DecidableEq

inductive Look where
  | absent
  | busy
  | lost
  | silent
  | ending
  | answered (fields : List (String × String))
  | refused
  deriving Repr, DecidableEq

@[expose]
def heardOf : Look → Option Heard
  | .absent => some .nobody
  | .busy => none
  | .lost => none
  | .silent => none
  | .ending => some .ended
  | .answered fields =>
    some (if (fields.lookup "exit").isSome || (fields.lookup "saved").isSome then .ended else .live)
  | .refused => some .live

@[expose]
def unreachedOf : Os.Connect.Failure → Look
  | .busy => .busy
  | .refused => .absent
  | .missing => .absent
  | .failed => .absent

@[expose]
def asksAgain (look : Look) : Bool := (heardOf look).isNone

inductive Taker where
  | daemon
  | command
  deriving Repr, DecidableEq

inductive Answer where
  | started
  | notStarted
  | unknown
  deriving Repr, DecidableEq

structure Request where
  taker : Option Taker := none
  settled : Bool := false
  saved : Bool := false
  runs : Bool := false
  answer : Option Answer := none
  deriving Repr, DecidableEq

inductive Step (proceeds begins : Bool → Bool) (answer : Bool → Option Bool → Answer) :
    Request → Request → Prop where
  |
  daemonTakes (r : Request) (free : r.taker = none) :
    Step proceeds begins answer r { r with taker := some .daemon }
  |
  daemonDecides (r : Request) (taken : r.taker.isSome = true) (fresh : r.settled = false)
    (saved ok : Bool) :
    Step proceeds begins answer r
      { r with
        settled := true, saved, runs := proceeds (r.taker == some .daemon) && begins saved && ok }
  |
  commandTakes (r : Request) (free : r.taker = none) (unanswered : r.answer = none) :
    Step proceeds begins answer r
      { r with
        taker := some .command, answer := some (answer true (some r.runs)) }
  |
  commandGoes (r : Request) (free : r.taker = none) (unanswered : r.answer = none) :
    Step proceeds begins answer r { r with taker := some .command }
  |
  commandAnswers (r : Request) (lost : r.taker = some .daemon) (decided : r.settled = true)
    (unanswered : r.answer = none) :
    Step proceeds begins answer r { r with answer := some (answer false (some r.runs)) }
  |
  commandGivesUp (r : Request) (lost : r.taker = some .daemon) (unanswered : r.answer = none) :
    Step proceeds begins answer r { r with answer := some (answer false none) }

inductive Reachable (proceeds begins : Bool → Bool) (answer : Bool → Option Bool → Answer) :
    Request → Prop where
  | init : Reachable proceeds begins answer {}
  |
  step {r s : Request} :
    Reachable proceeds begins answer r →
      Step proceeds begins answer r s → Reachable proceeds begins answer s

end Linger.Session.Start

namespace Linger.Session.Stop

inductive Ask where
  | hangUp
  | force
  deriving DecidableEq, Repr

@[expose]
def Ask.signal : Ask → UInt32
  | .hangUp => 1
  | .force => 9

@[expose]
def askOf (killed : Bool) : Ask := if killed then .force else .hangUp

@[expose]
def survivors (reaches : Nat → Bool) (gone : UInt32 → Nat → Nat → Bool) (ms : Nat)
    (alive : List Nat) (ask : Ask) : List Nat :=
  alive.filter fun pid => !(reaches pid && gone ask.signal ms pid)

end Linger.Session.Stop

namespace Linger.Session.Wire

@[expose]
def protocol : Nat := 11

@[expose]
def maxPayload : Nat := 262144

@[expose]
def infoCap : Nat := 1048576

@[expose]
def infoRefusal : List UInt8 := "info reply exceeds the byte limit".toUTF8.toList

inductive Msg where
  | typed
  | output (bytes : List UInt8)
  | resize (cols rows : UInt32)
  | attach (mode : Mode) (cols rows : UInt32)
  | detachAll
  | kill
  | info
  | infoReply (bytes : List UInt8)
  | history
  | wait
  | done
  | err (msg : List UInt8)
  | screen
  | ended (outcome : Outcome)
  | saved (signal : UInt8)
  | upgrade (exe : List UInt8)
  | missed (entered kept : Nat)
  | sized (cols rows : UInt32)
  | saving (failed : Bool)
  | detached
  | offer (bytes : List UInt8)
  | unknown (tag : UInt8) (payload : List UInt8)
  deriving Repr, DecidableEq, Inhabited

@[expose]
def Msg.Fits : Msg → Prop
  | .output bytes | .infoReply bytes | .err bytes | .upgrade bytes | .offer bytes =>
    bytes.length ≤ maxPayload
  | .missed entered kept =>
    (Nat.toDigits 10 entered).length + (Nat.toDigits 10 kept).length ≤ maxPayload
  | .unknown tag payload =>
    payload.length ≤ maxPayload ∧
      (tag = 0 ∧ payload ≠ [] ∨
        tag = 3 ∨
        tag = 9 ∨
        (11 ≤ tag.toNat ∧ tag.toNat ≤ 13) ∨ (21 ≤ tag.toNat ∧ tag.toNat ≤ 23) ∨ 29 ≤ tag.toNat)
  | _ => True

@[expose]
def Msg.Looks : Msg → Prop
  | .attach _ _ _ | .screen => True
  | _ => False

@[expose]
def feedAll {D : Type} (feed : D → List UInt8 → D × List Msg) (d : D) :
    List (List UInt8) → D × List Msg
  | [] => (d, [])
  | c :: cs =>
    let r := feed d c
    let rest := feedAll feed r.1 cs
    (rest.1, r.2 ++ rest.2)

@[expose]
def announced (l0 l1 l2 l3 : UInt8) : Nat :=
  l0.toNat + 256 * (l1.toNat + 256 * (l2.toNat + 256 * l3.toNat))

@[expose]
def frames (bytes : List UInt8) : List (List UInt8) × List UInt8 :=
  match bytes with
  | t :: l0 :: l1 :: l2 :: l3 :: rest =>
    if maxPayload < announced l0 l1 l2 l3 then ([], [t, l0, l1, l2, l3])
    else
      if rest.length < announced l0 l1 l2 l3 then ([], bytes)
      else
        ((t :: l0 :: l1 :: l2 :: l3 :: rest.take (announced l0 l1 l2 l3)) ::
            (frames (rest.drop (announced l0 l1 l2 l3))).1,
          (frames (rest.drop (announced l0 l1 l2 l3))).2)
  | _ => ([], bytes)
termination_by bytes.length
decreasing_by all_goals simp only [List.length_drop, List.length_cons]; omega

@[expose]
def held (bytes : List UInt8) : List UInt8 := (frames bytes).2

@[expose]
def after (n : Nat) (bytes : List UInt8) : List UInt8 :=
  ((frames bytes).1.drop n).flatten ++ (frames bytes).2

@[expose]
def Msg.ends : Msg → Bool
  | .ended _ | .saved _ | .err _ => true
  | _ => false

@[expose]
def Msg.Tells : Msg → Prop
  | .ended _ | .saved _ => True
  | _ => False

@[expose]
def shown : List Msg → List UInt8
  | [] => []
  | .output bytes :: rest => bytes ++ shown rest
  | m :: rest => if m.ends then [] else shown rest

structure Codec where
  encode : Msg → List UInt8
  D : Type
  start : D
  failed : D → Bool
  feed : D → List UInt8 → D × List Msg
  admits : Option Nat → Bool

@[expose]
def readOutcome : List UInt8 → Outcome
  | 0 :: code :: _ => .exited code
  | 1 :: signal :: _ => .signaled signal
  | _ => .unknown

@[expose]
def frame (tag : UInt8) (payload : List UInt8) : List UInt8 :=
  tag ::
      [UInt8.ofNat payload.length, UInt8.ofNat (payload.length / 256),
        UInt8.ofNat (payload.length / 65536), UInt8.ofNat (payload.length / 16777216)] ++
    payload

@[expose]
def frozen : Msg → Option (List UInt8)
  | .info => some (frame 6 [])
  | .kill => some (frame 5 [])
  | .upgrade exe => some (frame 20 exe)
  | .typed => some (frame 0 [])
  | _ => none

end Linger.Session.Wire

namespace Linger.Session.Record

@[expose]
def progressOfCode : UInt8 → Option Terminal.Mediation.Progress
  | 1 => some .normal
  | 2 => some .error
  | 3 => some .indeterminate
  | 4 => some .paused
  | _ => none

@[expose]
def seenOfByte (flags : UInt8) : Option Seen :=
  if flags < 40 then
    some
      { progress := progressOfCode (flags / 8), running := flags &&& 1 != 0,
        unseen := flags &&& 2 != 0, asks := flags &&& 4 != 0 }
  else none

@[expose]
def bytesNat (bytes : List UInt8) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

@[expose]
def decode : List UInt8 → Option Record
  | [0x4C, 0x4E, 0x47, 0x45, 1, 0] => some (.running none)
  | [0x4C, 0x4E, 0x47, 0x45, 3, 0, flags] => (seenOfByte flags).map fun seen => .running (some seen)
  | 0x4C :: 0x4E :: 0x47 :: 0x45 :: 4 :: 0 :: flags :: start =>
    (seenOfByte flags).map fun seen =>
      .running (some { seen with askedAt := some (bytesNat start) })
  | [0x4C, 0x4E, 0x47, 0x45, 1, 1, kind, code] => some (.ended (Wire.readOutcome [kind, code]))
  | [0x4C, 0x4E, 0x47, 0x45, 1, 2, signal] => some (.saved signal)
  | [0x4C, 0x4E, 0x47, 0x45, 1, 3] => some .dismissed
  | _ => none

@[expose]
def formats : List Nat := [1, 3, 4]

@[expose]
def header (v : Nat) : List UInt8 := [0x4C, 0x4E, 0x47, 0x45, UInt8.ofNat v]

@[expose]
def headed (v : Nat) (bytes : List UInt8) : Bool := bytes.take (header v).length == header v

@[expose]
def seenOf : Record → Option Seen
  | .running seen => seen
  | _ => none

structure Reference where
  format : Nat
  bytes : List UInt8
  record : Record
  seen : Option Seen

@[expose]
def references : List Reference :=
  [{ format := 1, bytes := [0x4C, 0x4E, 0x47, 0x45, 1, 1, 1, 1], record := .ended (.signaled 1),
     seen := none },
    { format := 3, bytes := [0x4C, 0x4E, 0x47, 0x45, 3, 0, 0],
      record :=
        .running (some { progress := none, running := false, unseen := false, asks := false }),
      seen := some { progress := none, running := false, unseen := false, asks := false } },
    { format := 4, bytes := [0x4C, 0x4E, 0x47, 0x45, 4, 0, 4, 144, 154, 189, 242],
      record :=
        .running
          (some
            { progress := none, running := false, unseen := false, asks := true,
              askedAt := some 2426060274 }),
      seen :=
        some
          { progress := none, running := false, unseen := false, asks := true,
            askedAt := some 2426060274 } }]

end Linger.Session.Record
