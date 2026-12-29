module

import all Linger.Session.CoreCode.Attach
import all Linger.Session.CoreCode.Wire
import all Linger.Session.CoreSpec.Attach
import all Linger.Session.CoreSpec.Values
import all Terminal.CoreCode.Parser
import all Terminal.CoreCode.Vt
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreSpec.Attach

namespace Linger.Session.Attach

open Linger.Session.Wire (Msg)
open Terminal

theorem feedAll_append {D : Type} (feed : D → List UInt8 → D × List Msg) (d : D)
    (reads : List (List UInt8)) (bytes : List UInt8) :
    Wire.feedAll feed d (reads ++ [bytes]) =
      ((feed (Wire.feedAll feed d reads).1 bytes).1,
        (Wire.feedAll feed d reads).2 ++ (feed (Wire.feedAll feed d reads).1 bytes).2) := by
  induction reads generalizing d with
  | nil => simp [Wire.feedAll]
  | cons read reads ih => simp [Wire.feedAll, ih]

theorem shown_append (told more : List Msg) (goes : ∀ m ∈ told, m.ends = false) :
    Wire.shown (told ++ more) = Wire.shown told ++ Wire.shown more := by
  induction told with
  | nil => rfl
  | cons m told ih =>
    have ih := ih fun n member => goes n (.tail _ member)
    have goes := goes m (.head _)
    cases m <;>
      first
      | exact (congrArg (_ ++ ·) ih).trans (List.append_assoc ..).symm
      | exact ih
      | exact Bool.noConfusion (goes : true = false)

section Keeps

variable {P : Type} (W : Wire.Codec) (see : P → List UInt8 → P) (edge : P → Bool) (blank : P)

theorem tells_goes (l : Ledger) (e : Event) : ∀ m ∈ l.tells W see edge blank e, m.ends = false := by
  intro m member
  cases e with
  | heard
    bytes =>
    have none := List.all_eq_true.mp List.all_takeWhile m (List.mem_filter.mp member).1
    cases m <;>
      first
      | rfl
      | exact Bool.noConfusion (none : false = true)
  | parted =>
    simp only [Ledger.tells] at member
    split at member
    · exact nomatch member
    · exact List.mem_singleton.mp member ▸ rfl
  | _ => simp [Ledger.tells] at member

theorem after_goes (mode : Mode) (l : Ledger) (e : Event) (goes : ∀ m ∈ l.told, m.ends = false) :
    ∀ m ∈ (l.after W see edge blank mode e).told, m.ends = false := by
  intro m member
  have tells := tells_goes W see edge blank l e m
  unfold Ledger.after at member
  split at member
  · exact goes m member
  · split at member
    · exact goes m member
    · exact goes m member
    · exact goes m member
    · exact goes m member
    · split at member <;> exact (List.mem_append.mp member).elim (goes m) tells

theorem after_tidy (mode : Mode) (l : Ledger) (e : Event) (tidy : l.keyless = true → l.held = 0) :
    (l.after W see edge blank mode e).keyless = true →
      (l.after W see edge blank mode e).held = 0 := by
  unfold Ledger.after
  split
  · exact tidy
  · split
    · intro keyless
      simp [tidy keyless]
    · intro _
      rfl
    · exact tidy
    · exact tidy
    · split <;> intro (keyless : l.keyless = true) <;> simp [Ledger.holds, keyless]

theorem holds_eq (mode : Mode) (l : Ledger) (e : Event) (tidy : l.keyless = true → l.held = 0) :
    l.holds W mode e =
      if (l.types W mode e).isEmpty then l.held
      else if l.keyless then 0 else l.held + (l.types W mode e).length := by
  unfold Ledger.holds
  cases keyless : l.keyless <;> cases l.types W mode e <;> simp [tidy, keyless]

def keeps (mode : Mode) (l : Ledger) : Client W.D P :=
  if l.over then
    { mode
      size := l.size
      connection :=
        l.reads.map fun reads =>
          { decoder := (Wire.feedAll W.feed W.start reads).1, whole := whole W reads }
      waits := l.waits
      seen := see blank (Wire.shown l.told)
      over := true
      held := l.held
      keyless := l.keyless
      owed := l.owed
      spent := l.spent }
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
      seen := see blank (Wire.shown l.told)
      held := l.held
      keyless := l.keyless
      owed := l.owed
      spent := l.spent }

theorem keeps_waits (mode : Mode) (l : Ledger) : (keeps W see blank mode l).waits = l.waits := by
  unfold keeps
  split <;> rfl

theorem keeps_seen (mode : Mode) (l : Ledger) :
    (keeps W see blank mode l).seen = see blank (Wire.shown l.told) := by
  unfold keeps
  split <;> rfl

theorem keeps_wants (mode : Mode) (l : Ledger) : (keeps W see blank mode l).wants = l.wants := by
  unfold keeps
  split <;> simp [Client.wants, Ledger.wants, *]

theorem sees_more (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (told more : List Msg)
    (goes : ∀ m ∈ told, m.ends = false) :
    see blank (Wire.shown (told ++ more)) =
      see (see blank (Wire.shown told)) (Wire.shown more) := by
  rw [shown_append told more goes, pieces]

theorem types_eq {D : Type} (c : Client D P) (bytes : List UInt8) :
    c.types bytes =
      ({ c with
          typed := c.typed || !(if c.mode == .readOnly then [] else bytes).isEmpty
          waits :=
            if c.connection.isSome && !(if c.mode == .readOnly then [] else bytes).isEmpty then
              queued c.waits .typed
            else c.waits
          held :=
            if (if c.mode == .readOnly then [] else bytes).isEmpty then c.held
            else
              if c.keyless then 0
              else c.held + (if c.mode == .readOnly then [] else bytes).length },
        if (if c.mode == .readOnly then [] else bytes).isEmpty then []
        else [.type (if c.mode == .readOnly then [] else bytes)]) := by
  obtain
    ⟨mode, size, typed, asks, connection, waits, letIn, futile, seen, over, held, keyless, owed,
      spent⟩ :=
    c
  cases mode <;> cases bytes <;> cases connection <;> simp [Client.types, Client.says]

theorem hears_keeps (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (mode : Mode) (l : Ledger)
    (reads : List (List UInt8)) (bytes : List UInt8) (goes : ∀ m ∈ l.told, m.ends = false)
    (tidy : l.keyless = true → l.held = 0) (over : l.over = false) (has : l.reads = some reads) :
    (keeps W see blank mode l).step W see edge (.heard bytes) =
      (keeps W see blank mode (l.after W see edge blank mode (.heard bytes)),
        l.does W see edge blank mode (.heard bytes)) := by
  have shows := sees_more see blank pieces l.told (goes := goes)
  have holds := holds_eq W mode l (.heard bytes) tidy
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
      Ledger.does, Ledger.can, Ledger.owes, holds, over, has, feeds, ← ends, types, tells, why,
      shows, Bool.not_false, Bool.false_eq_true, Bool.not_true, Bool.true_and, Option.isSome_some,
      Option.any_some, ite_true, ite_false, Option.map_some, Option.map_none]
    rfl
  | none =>
    rw [why] at ends
    simp only [Client.step, Client.hears, Client.tells, types_eq, keeps, Ledger.after, Ledger.does,
      Ledger.can, Ledger.says, Ledger.owes, holds, over, has, feeds, feedAll_append, ← ends, types,
      tells, why, shows, flags, says, Bool.not_false, Bool.false_eq_true, Bool.not_true,
      Bool.true_and, Option.isSome_some, Option.isSome_none, Option.getD_some, ite_true, ite_false,
      Option.map_some, reduceCtorEq]
    rfl

theorem step_keeps (nothing : ∀ p, see p [] = p)
    (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (mode : Mode) (l : Ledger) (e : Event)
    (goes : ∀ m ∈ l.told, m.ends = false) (tidy : l.keyless = true → l.held = 0) :
    (keeps W see blank mode l).step W see edge e =
      (keeps W see blank mode (l.after W see edge blank mode e),
        l.does W see edge blank mode e) := by
  have shows := sees_more see blank pieces l.told (goes := goes)
  have none : Wire.shown [] = [] := rfl
  have holds := fun e => holds_eq W mode l e tidy
  cases over : l.over with
  | true =>
    cases e <;>
      simp [Client.step, keeps, Ledger.after, Ledger.does, Ledger.can, Ledger.ends, Ledger.types,
        Ledger.tells, over]
  | false =>
    cases has : l.reads with
    | none =>
      cases e <;>
        simp [Client.step, types_eq, Client.says, Client.ends, End.shows, keeps, Ledger.after,
          Ledger.does, Ledger.can, Ledger.ends, Ledger.types, Ledger.tells, Ledger.says,
          Ledger.owes, holds, none, Wire.feedAll, whole, over, has]
    | some reads =>
      cases e with
      | heard bytes =>
        exact hears_keeps W see edge blank pieces mode l reads bytes goes tidy over has
      | parted =>
        have vain : (if whole W reads then 0 else l.futile + 1) = l.vain W := by
          simp [Ledger.vain, has]
        by_cases between : edge (see blank (Wire.shown l.told)) = true <;> cases letIn : l.letIn <;>
          by_cases cap : futileCap ≤ l.vain W <;>
          simp [Client.step, Client.parts, Client.tells, Client.ends, End.shows, keeps,
            Ledger.after, Ledger.does, Ledger.can, Ledger.ends, Ledger.types, Ledger.tells,
            Ledger.says, Ledger.owes, holds, none, nothing, vain, over, has, shows, between, letIn,
            cap]
      | sized cols
        rows =>
        simp [Client.step, Client.says, keeps, Ledger.after, Ledger.does, Ledger.can, Ledger.ends,
          Ledger.types, Ledger.tells, Ledger.says, Ledger.owes, holds, none, over, has]
        split <;> rfl
      | _ =>
        simp [Client.step, types_eq, Client.says, Client.ends, End.shows, keeps, Ledger.after,
          Ledger.does, Ledger.can, Ledger.ends, Ledger.types, Ledger.tells, Ledger.says,
          Ledger.owes, holds, none, over, has]

theorem after_keeps (nothing : ∀ p, see p [] = p)
    (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) (mode : Mode) (events : List Event)
    (l : Ledger) (goes : ∀ m ∈ l.told, m.ends = false) (tidy : l.keyless = true → l.held = 0) :
    events.foldl (fun c e => (Client.step W see edge c e).1) (keeps W see blank mode l) =
        keeps W see blank mode (events.foldl (Ledger.after W see edge blank mode) l) ∧
      (∀ m ∈ (events.foldl (Ledger.after W see edge blank mode) l).told, m.ends = false) ∧
      ((events.foldl (Ledger.after W see edge blank mode) l).keyless = true →
        (events.foldl (Ledger.after W see edge blank mode) l).held = 0) := by
  induction events generalizing l with
  | nil => exact ⟨rfl, goes, tidy⟩
  | cons e events
    ih =>
    simp only [List.foldl_cons, step_keeps W see edge blank nothing pieces mode l e goes tidy]
    exact
      ih _ (after_goes W see edge blank mode l e goes) (after_tidy W see edge blank mode l e tidy)

theorem goes_on (nothing : ∀ p, see p [] = p) (pieces : ∀ p a b, see p (a ++ b) = see (see p a) b) :
    GoesOn W see edge blank
      { S := Client W.D P
        start := Client.start blank
        step := Client.step W see edge
        waits := Client.waits
        wants := Client.wants
        patience := leaveMs
        seen := Client.seen } := by
  refine ⟨rfl, fun mode cols rows events e => ?_⟩
  have starts :
    Client.start blank mode cols rows = keeps W see blank mode { size := (cols, rows) } := by
    have none : Wire.shown [] = [] := rfl
    simp [Client.start, keeps, none, nothing]
  obtain ⟨after, goes, tidy⟩ :=
    after_keeps W see edge blank nothing pieces mode events { size := (cols, rows) } (by simp)
      (by simp)
  simp only [Machine.after, starts, after]
  exact
    ⟨congrArg Prod.snd (step_keeps W see edge blank nothing pieces mode _ e goes tidy),
      keeps_waits W see blank mode _, keeps_wants W see blank mode _, keeps_seen W see blank mode _⟩

end Keeps

theorem attach_goes_on_holds :
    GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1)) attach :=
  goes_on wire _ _ _ (fun _ => rfl) (fun _ _ _ => List.foldl_append)

theorem offered_line : said wire [] (wire.encode (.offer [0x62])) = [.offer [0x62]] := by
  decide +kernel

theorem shown_fills :
    ∃ bytes shown,
      said wire [] bytes = [.output shown] ∧
        showCap ≤ shown.length ∧ wire.failed (wire.feed wire.start bytes).1 = false := by
  have fits : (Msg.output (List.replicate showCap 0)).WF := by
    refine ⟨?_, trivial⟩
    show (List.replicate showCap (0 : UInt8)).length ≤ Wire.maxPayload
    rewrite [List.length_replicate]
    decide
  have frame := Wire.takeFrames_encode_prefix _ fits []
  rewrite [List.append_nil, Wire.takeFrames_nil] at frame
  refine
    ⟨wire.encode (.output (List.replicate showCap 0)), List.replicate showCap 0, ?_, by simp, ?_⟩
  · simp [said, Wire.feedAll, wire, Wire.Decoder.feed, frame]
  · simp [wire, Wire.Decoder.feed, frame]

theorem attach_goes_on_rejects_typing_over_worker_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesOverWorker attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.joined] (.typed [0x61])).1 (by decide +kernel)

theorem attach_goes_on_rejects_dying_with_worker_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.diesWithWorker attach) := by
  intro h
  exact
    absurd (h.2 .writable 0 0 [.joined, .heard (wire.encode (.output [0x61]))] .parted).1
      (by decide +kernel)

theorem attach_goes_on_rejects_coming_back_forever_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.comesBackForever attach) := by
  intro h
  exact
    absurd
      (h.2 .writable 0 0
          [.joined, .heard (wire.encode (.output [0x61])), .parted, .joined, .parted, .joined]
          .parted).1
      (by decide +kernel)

theorem attach_goes_on_rejects_leaving_cut_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.leavesCut attach) := by
  intro h
  exact
    absurd (h.2 .writable 0 0 [.joined, .heard (wire.encode (.output [0x1b]))] .parted).1
      (by decide +kernel)

theorem attach_goes_on_rejects_overtyping_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.overtypes attach) := by
  intro h
  exact
    absurd
      (h.2 .writable 0 0 [.joined, .took, .typed [0x61]] (.heard (wire.encode (.offer [0x62])))).1
      (by decide +kernel)

theorem attach_goes_on_rejects_typing_looking_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesLooking attach) := by
  intro h
  exact absurd (h.2 .readOnly 0 0 [] (.typed [0x61])).1 (by decide +kernel)

theorem attach_goes_on_rejects_keeping_size_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.keepsSize attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.joined, .took, .sized 1 1] .left).2.1 (by decide +kernel)

theorem attach_goes_on_rejects_typing_unsaid_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesUnsaid attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.joined, .took, .typed [0x61]] .left).2.1 (by decide +kernel)

theorem attach_goes_on_rejects_saying_every_size_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.saysEverySize attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.joined, .sized 1 1] .left).2.1 (by decide +kernel)

theorem attach_goes_on_rejects_forgetting_asks_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.forgetsAsks attach) := by
  intro h
  exact
    absurd
      (h.2 .writable 0 0 [.joined, .heard (wire.encode (.output [0x61])), .asked, .parted, .joined]
          .left).2.1
      (by decide +kernel)

theorem attach_goes_on_rejects_losing_why_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.losesWhy attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.joined] (.heard (wire.encode (.err [])))).1 (by decide +kernel)

theorem attach_goes_on_rejects_unseeing_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.unseeing (Vt.Parser.of (Vt.Vt.init 1 1)) attach) := by
  intro h
  have seen := (h.2 .writable 0 0 [.joined, .heard (wire.encode (.output [0x1b]))] .left).2.2.2
  exact absurd (congrArg Vt.Parser.atBoundary seen) (by decide +kernel)

theorem attach_goes_on_rejects_typing_only_hearing_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.typesOnlyHearing attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [] .left).2.2.1 (by decide +kernel)

theorem attach_goes_on_rejects_reading_ahead_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.readsAhead attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.left] .left).2.2.1 (by decide +kernel)

theorem attach_goes_on_rejects_holding_all_shown_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.holdsAllShown attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [] .left).2.2.1 (by decide +kernel)

theorem attach_goes_on_rejects_leaving_holding_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.leavesHolding attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.typed [0x61], .left] .left).2.2.1 (by decide +kernel)

theorem attach_goes_on_rejects_staying_for_good_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.staysForGood attach) := by
  intro h
  exact absurd (h.2 .writable 0 0 [.typed [0x61], .left, .late] .left).2.2.1 (by decide +kernel)

theorem attach_goes_on_rejects_showing_leaver_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.showsLeaver attach) := by
  intro h
  exact
    absurd (h.2 .writable 0 0 [.joined, .heard (wire.encode (.output [0x61])), .left] .left).2.2.1
      (by decide +kernel)

theorem attach_goes_on_rejects_leaving_slowly_holds :
    ¬GoesOn wire Vt.Parser.feed Vt.Parser.atBoundary (Vt.Parser.of (Vt.Vt.init 1 1))
        (Machine.leavesSlowly attach) := by
  intro h
  exact absurd h.1 (by decide +kernel)

end Linger.Session.Attach

namespace Linger.Session

theorem attach_waits : attach.waits = Attach.Client.waits := rfl

theorem attach_seen : attach.seen = Attach.Client.seen := rfl

theorem attach_wants : attach.wants = Attach.Client.wants := rfl

theorem attach_patience : attach.patience = Attach.leaveMs := rfl

end Linger.Session
