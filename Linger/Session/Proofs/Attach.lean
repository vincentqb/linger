module

import all Linger.Session.CoreCode.Attach
import all Linger.Session.CoreCode.Wire
import all Linger.Session.CoreSpec.Attach
import all Linger.Session.CoreSpec.Values
import all Terminal.CoreCode.Parser
import all Terminal.CoreCode.Vt
public import Linger.Session.CoreSpec.Attach

/-! # A session's client

The proofs of `attach_goes_on`, of linger's client (`Session.attach`), and of its kills, which
`Theorems/Workers.lean` states.

* `step_keeps`: a client keeps to its ledger. What it keeps (`keeps`) becomes, at any event, what it
  keeps of the ledger after the event, and it does what the ledger says; so over all the events
  before (`after_keeps`), which is the headline (`goes_on`), of any wire and any parser that reads
  bytes in parts as it reads them at once.
* Each kill is a short history, on which its wrong client and the ledger are both run, and after
  which they differ. -/

namespace Linger.Session.Attach

open Linger.Session.Wire (Msg)
open Terminal

/-! ## What the reads of a connection say, and what they show -/

/-- What a decoder makes of one read more: what it made of the others, and then of that one. -/
theorem feedAll_append {D : Type} (feed : D → List UInt8 → D × List Msg) (d : D)
    (reads : List (List UInt8)) (bytes : List UInt8) :
    Wire.feedAll feed d (reads ++ [bytes]) =
      ((feed (Wire.feedAll feed d reads).1 bytes).1,
        (Wire.feedAll feed d reads).2 ++ (feed (Wire.feedAll feed d reads).1 bytes).2) := by
  induction reads generalizing d with
  | nil => simp [Wire.feedAll]
  | cons read reads ih => simp [Wire.feedAll, ih]

/-- What messages show, when none of the first ones ends the attach: what those do, and then what
the others do. -/
theorem shown_append (told more : List Msg) (goes : ∀ m ∈ told, m.ends = false) :
    Wire.shown (told ++ more) = Wire.shown told ++ Wire.shown more := by
  induction told with
  | nil => rfl
  | cons m told ih =>
    have ih := ih fun n member => goes n (.tail _ member)
    have on : ¬m.ends = true := by simp [goes m (.head _)]
    cases m with
    | output bytes => exact (congrArg (bytes ++ ·) ih).trans (List.append_assoc ..).symm
    | _ =>
      exact
        ((ite_eq_right on).trans ih).trans (congrArg (· ++ Wire.shown more) (ite_eq_right on).symm)

/-! ## A client keeps to its ledger -/

section Keeps

variable {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (blank : P)

/-- Nothing that an attach tells its person ends it. -/
theorem tells_goes (l : Ledger) (e : Event) : ∀ m ∈ l.tells W see edge blank e, m.ends = false := by
  intro m member
  cases e with
  | heard
    bytes =>
    have := List.all_eq_true.mp List.all_takeWhile m (List.mem_filter.mp member).1
    cases m <;>
      first
      | rfl
      | exact Bool.noConfusion this
  | parted =>
    simp only [Ledger.tells] at member
    split at member
    · exact absurd member List.not_mem_nil
    · exact List.mem_singleton.mp member ▸ rfl
  | _ => simp [Ledger.tells] at member

/-- Nothing that an attach told its person ended it. -/
theorem after_goes (mode : Mode) (l : Ledger) (e : Event) (goes : ∀ m ∈ l.told, m.ends = false) :
    ∀ m ∈ (l.after W see edge blank mode e).told, m.ends = false := by
  intro m member
  have tells := tells_goes W see edge blank l e m
  unfold Ledger.after at member
  split at member
  · exact goes m member
  · split at member <;> exact (List.mem_append.mp member).elim (goes m) tells

/-- What a client keeps of what its attach came to: once that is over, what it told and no more. -/
def keeps (mode : Mode) (l : Ledger) : Client W.D P :=
  if l.over then
    { mode, size := l.size, waits := l.waits, seen := see blank (Wire.shown l.told), over := true }
  else
    { mode
      size := l.size
      typed := l.typed
      asks := l.asks
      connection :=
        l.reads.map fun reads =>
          { decoder := (Wire.feedAll W.feed W.start reads).1, whole := whole W reads }
      waits := l.waits
      letIn := l.letIn
      futile := l.futile
      seen := see blank (Wire.shown l.told) }

/-- What a client has yet to say is what its ledger says waits. -/
theorem keeps_waits (mode : Mode) (l : Ledger) : (keeps W see blank mode l).waits = l.waits := by
  unfold keeps
  split <;> rfl

/-- What a client's parser came to is what it comes to of all that the ledger says was told. -/
theorem keeps_seen (mode : Mode) (l : Ledger) :
    (keeps W see blank mode l).seen = see blank (Wire.shown l.told) := by
  unfold keeps
  split <;> rfl

/-- What a parser comes to of what an attach told and of more: what it came to of the one, and then
of the other. -/
theorem sees_more (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (told more : List Msg)
    (goes : ∀ m ∈ told, m.ends = false) :
    see blank (Wire.shown (told ++ more)) =
      see (see blank (Wire.shown told)) (Wire.shown more) := by
  rw [shown_append told more goes, pieces]

/-- What becomes of a client that types, in the ledger's words: one that attached to look types no
bytes, and one that types none says nothing. -/
theorem types_eq {D : Type} (c : Client D P) (bytes : List UInt8) :
    c.types bytes =
      ({ c with
          typed := c.typed || !(if c.mode == .readOnly then [] else bytes).isEmpty
          waits :=
            if c.connection.isSome && !(if c.mode == .readOnly then [] else bytes).isEmpty then
              queued c.waits (.input [])
            else c.waits },
        if (if c.mode == .readOnly then [] else bytes).isEmpty then []
        else [.type (if c.mode == .readOnly then [] else bytes)]) := by
  obtain ⟨mode, size, typed, asks, connection, waits, letIn, futile, seen, over⟩ := c
  cases mode <;> cases bytes <;> cases connection <;> simp [Client.types, Client.says]

/-- A client keeps to its ledger at a read of its connection. -/
theorem hears_keeps (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (mode : Mode) (l : Ledger)
    (reads : List (List UInt8)) (bytes : List UInt8) (goes : ∀ m ∈ l.told, m.ends = false)
    (over : l.over = false) (has : l.reads = some reads) :
    (keeps W see blank mode l).step W see edge (.heard bytes) =
      (keeps W see blank mode (l.after W see edge blank mode (.heard bytes)),
        l.does W see edge blank mode (.heard bytes)) := by
  have shows := sees_more see blank pieces l.told (goes := goes)
  obtain ⟨⟨decoder, brought⟩, feeds⟩ :
    ∃ fed, W.feed (Wire.feedAll W.feed W.start reads).1 bytes = fed := ⟨_, rfl⟩
  have says : said W reads bytes = brought := by simp only [said, feeds]
  have flags :
    whole W (reads ++ [bytes]) =
      (whole W reads ||
        brought.any fun
          | .saving .. => true
          | _ => false) := by
    simp only [whole, feedAll_append, feeds, List.any_append]
    rfl
  have ends :
    l.ends W (.heard bytes) =
      (brought.findSome? End.of).or (if W.failed decoder then some .lost else none) := by
    simp only [Ledger.ends, has, Option.getD_some, says, feedAll_append, feeds]
  have types :
    l.types W mode (.heard bytes) =
      if mode == .readOnly then []
      else
        (brought.takeWhile fun m => (End.of m).isNone).flatMap fun
          | .offer line => Offer.typed l.typed line
          | _ => [] := by
    simp only [Ledger.types, has, news, says, Option.getD_some]
    rfl
  have tells :
    l.tells W see edge blank (.heard bytes) =
      (brought.takeWhile fun m => (End.of m).isNone).filter fun
        | .offer _ => false
        | _ => true := by
    simp only [Ledger.tells, has, news, says, Option.getD_some]
    rfl
  cases why : l.ends W (.heard bytes) with
  | some why =>
    rw [why] at ends
    simp only [Client.step, Client.hears, Client.tells, Client.ends, types_eq, keeps, Ledger.after,
      Ledger.does, Ledger.can, over, has, feeds, ← ends, types, tells, why, shows, Bool.not_false,
      Bool.false_eq_true, Bool.not_true, Bool.true_and, Option.isSome_some, ite_true, ite_false,
      Option.map_some]
    rfl
  | none =>
    rw [why] at ends
    simp only [Client.step, Client.hears, Client.tells, types_eq, keeps, Ledger.after, Ledger.does,
      Ledger.can, Ledger.says, over, has, feeds, feedAll_append, ← ends, types, tells, why, shows,
      flags, says, Bool.not_false, Bool.false_eq_true, Bool.not_true, Bool.true_and,
      Option.isSome_some, Option.isSome_none, Option.getD_some, ite_true, ite_false,
      Option.map_some, reduceCtorEq]
    rfl

/-- **A client keeps to its ledger**, at any event: what it keeps of its attach becomes what it
keeps of it after the event, and it does what the ledger says. -/
theorem step_keeps (nothing : ∀ p, see p [] = p)
    (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (mode : Mode) (l : Ledger) (e : Event)
    (goes : ∀ m ∈ l.told, m.ends = false) :
    (keeps W see blank mode l).step W see edge e =
      (keeps W see blank mode (l.after W see edge blank mode e),
        l.does W see edge blank mode e) := by
  have shows := sees_more see blank pieces l.told (goes := goes)
  have shows_nothing :
    see (see blank (Wire.shown l.told)) (Wire.shown []) = see blank (Wire.shown l.told) := nothing _
  cases over : l.over with
  | true => cases e <;> simp [Client.step, keeps, Ledger.after, Ledger.does, Ledger.can, over]
  | false =>
    cases has : l.reads with
    | none =>
      cases e <;>
        simp [Client.step, types_eq, Client.says, Client.ends, keeps, Ledger.after, Ledger.does,
          Ledger.can, Ledger.ends, Ledger.types, Ledger.tells, Ledger.says, Wire.feedAll, whole,
          over, has]
    | some reads =>
      cases e with
      | heard bytes => exact hears_keeps W see edge blank pieces mode l reads bytes goes over has
      | parted =>
        have vain : (if whole W reads then 0 else l.futile + 1) = l.vain W := by
          simp [Ledger.vain, has]
        by_cases between : edge (see blank (Wire.shown l.told)) = true <;> cases letIn : l.letIn <;>
          by_cases cap : futileCap ≤ l.vain W <;>
          simp [Client.step, Client.parts, Client.tells, Client.ends, keeps, Ledger.after,
            Ledger.does, Ledger.can, Ledger.ends, Ledger.types, Ledger.tells, Ledger.says, vain,
            over, has, shows, shows_nothing, between, letIn, cap]
      | sized cols
        rows =>
        simp [Client.step, Client.says, keeps, Ledger.after, Ledger.does, Ledger.can, Ledger.ends,
          Ledger.types, Ledger.tells, Ledger.says, over, has]
        split <;> rfl
      | _ =>
        simp [Client.step, types_eq, Client.says, Client.ends, keeps, Ledger.after, Ledger.does,
          Ledger.can, Ledger.ends, Ledger.types, Ledger.tells, Ledger.says, over, has]

/-- A client keeps to its ledger over all that becomes of its attach, and nothing that this told its
person ended it. -/
theorem after_keeps (nothing : ∀ p, see p [] = p)
    (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (mode : Mode) (events : List Event)
    (l : Ledger) (goes : ∀ m ∈ l.told, m.ends = false) :
    events.foldl (fun c e => (Client.step W see edge c e).1) (keeps W see blank mode l) =
        keeps W see blank mode (events.foldl (Ledger.after W see edge blank mode) l) ∧
      ∀ m ∈ (events.foldl (Ledger.after W see edge blank mode) l).told, m.ends = false := by
  induction events generalizing l with
  | nil => exact ⟨rfl, goes⟩
  | cons e events
    ih =>
    simp only [List.foldl_cons, step_keeps W see edge blank nothing pieces mode l e goes]
    exact ih _ (after_goes W see edge blank mode l e goes)

/-- **A client goes on whatever becomes of its session's worker**, on any wire and with any parser
that reads bytes in parts as it reads them at once. -/
theorem goes_on (nothing : ∀ p, see p [] = p) (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) :
    GoesOn W see edge blank
      { S := Client W.D P
        start := Client.start blank
        step := Client.step W see edge
        waits := Client.waits
        seen := Client.seen } := by
  intro mode cols rows events e
  have starts :
    Client.start blank mode cols rows = keeps W see blank mode { size := (cols, rows) } := by
    simp [Client.start, keeps, show Wire.shown [] = [] from rfl, nothing]
  obtain ⟨after, goes⟩ :=
    after_keeps W see edge blank nothing pieces mode events { size := (cols, rows) } (by simp)
  simp only [Machine.after, starts, after]
  exact
    ⟨congrArg Prod.snd (step_keeps W see edge blank nothing pieces mode _ e goes),
      keeps_waits W see blank mode _, keeps_seen W see blank mode _⟩

end Keeps

/-! ## linger's client -/

theorem attach_goes_on_holds :
    GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1)) attach :=
  goes_on wire _ _ _ (fun _ => rfl) (fun _ _ _ => List.foldl_append)

/-- A first read of linger's wire may offer a line that is not empty: the bytes of a message that
offers one say that message. -/
theorem offered_line : said wire [] (wire.encode (.offer [0x62])) = [.offer [0x62]] := by
  decide +kernel

theorem attach_goes_on_rejects_typing_over_worker_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesOverWorker attach) := by
  intro h
  exact absurd (h .writable 0 0 [.joined] (.typed [0x61])).1 (by decide +kernel)

theorem attach_goes_on_rejects_dying_with_worker_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.diesWithWorker attach) := by
  intro h
  exact
    absurd (h .writable 0 0 [.joined, .heard (wire.encode (.output [0x61]))] .parted).1
      (by decide +kernel)

theorem attach_goes_on_rejects_coming_back_forever_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.comesBackForever attach) := by
  intro h
  exact
    absurd
      (h .writable 0 0
          [.joined, .heard (wire.encode (.output [0x61])), .parted, .joined, .parted, .joined]
          .parted).1
      (by decide +kernel)

theorem attach_goes_on_rejects_leaving_cut_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.leavesCut attach) := by
  intro h
  exact
    absurd (h .writable 0 0 [.joined, .heard (wire.encode (.output [0x1b]))] .parted).1
      (by decide +kernel)

theorem attach_goes_on_rejects_overtyping_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.overtypes attach) := by
  intro h
  exact
    absurd
      (h .writable 0 0 [.joined, .took, .typed [0x61]] (.heard (wire.encode (.offer [0x62])))).1
      (by decide +kernel)

theorem attach_goes_on_rejects_typing_looking_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesLooking attach) := by
  intro h
  exact absurd (h .readOnly 0 0 [] (.typed [0x61])).1 (by decide +kernel)

theorem attach_goes_on_rejects_keeping_size_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.keepsSize attach) := by
  intro h
  exact absurd (h .writable 0 0 [.joined, .took, .sized 1 1] .left).2.1 (by decide +kernel)

theorem attach_goes_on_rejects_typing_unsaid_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesUnsaid attach) := by
  intro h
  exact absurd (h .writable 0 0 [.joined, .took, .typed [0x61]] .left).2.1 (by decide +kernel)

theorem attach_goes_on_rejects_saying_every_size_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.saysEverySize attach) := by
  intro h
  exact absurd (h .writable 0 0 [.joined, .sized 1 1] .left).2.1 (by decide +kernel)

theorem attach_goes_on_rejects_forgetting_asks_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.forgetsAsks attach) := by
  intro h
  exact
    absurd
      (h .writable 0 0 [.joined, .heard (wire.encode (.output [0x61])), .asked, .parted, .joined]
          .left).2.1
      (by decide +kernel)

theorem attach_goes_on_rejects_losing_why_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.losesWhy attach) := by
  intro h
  exact absurd (h .writable 0 0 [.joined] (.heard (wire.encode (.err [])))).1 (by decide +kernel)

theorem attach_goes_on_rejects_unseeing_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.unseeing (Vt.Parser.of (Vt.Vt.init 1 1)) attach) := by
  intro h
  have seen := (h .writable 0 0 [.joined, .heard (wire.encode (.output [0x1b]))] .left).2.2
  exact absurd (congrArg Vt.Parser.atBoundary seen) (by decide +kernel)

end Linger.Session.Attach

namespace Linger.Session

/-! ## The bundle, field by field -/

/-- What linger's client has yet to say on its connection is what `Attach.Client` keeps of it. -/
theorem attach_waits : attach.waits = Attach.Client.waits := rfl

/-- What the parser of linger's client came to is what `Attach.Client` keeps of it. -/
theorem attach_seen : attach.seen = Attach.Client.seen := rfl

end Linger.Session
