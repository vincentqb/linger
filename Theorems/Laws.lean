module

public import Linger.Session.CoreCode.Attach
public import Linger.Session.CoreCode.Hold
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec.Laws
public import Linger.Session.CoreSpec.Wrong.Hold
public import Os.WorldSpec
public import Terminal.CoreCode.Parser
import all Linger.Session.Proofs.Attach
import all Linger.Session.Proofs.Hold
import Linger.Session.Proofs.Laws

/-! # Part 8 of `Challenge.lean`, a session's holder, its worker and its clients: the proofs of the
four laws and their kills

`Challenge.lean` states them, last of the part, whose other headlines `Theorems.Workers` proves.
Each proof cites the lemma of `Linger.Session.Laws` it restates, which holds of any holder, client
and worker that keep to their ledgers, with linger's own parts and the component theorems that
these do; `Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Session Terminal

theorem program_untouched : Laws.ProgramUntouched Session.holder :=
  Laws.programUntouched_of_exact Hold.holder_exact_holds

theorem program_untouched_rejects_repeating :
    ¬Laws.ProgramUntouched (Hold.Holder.repeats Session.holder) :=
  Laws.not_programUntouched_repeats Hold.holder_exact_holds

theorem program_untouched_rejects_hanging_up :
    ¬Laws.ProgramUntouched (Hold.Holder.hangsUp Session.holder) :=
  Laws.not_programUntouched_hangsUp Hold.holder_exact_holds

theorem program_untouched_rejects_asking_nothing :
    ¬Laws.ProgramUntouched (Hold.Holder.asksNothing Session.holder) :=
  Laws.not_programUntouched_asksNothing Session.holder

theorem program_untouched_rejects_giving_nothing :
    ¬Laws.ProgramUntouched (Hold.Holder.givesNothing Session.holder) :=
  Laws.not_programUntouched_givesNothing Session.holder

theorem program_untouched_rejects_typing_nothing :
    ¬Laws.ProgramUntouched (Hold.Holder.typesNothing Session.holder) :=
  Laws.not_programUntouched_typesNothing Session.holder

theorem program_untouched_rejects_typing_through_workers :
    ¬Laws.ProgramUntouched (Hold.Holder.typesThroughWorkers Session.holder) :=
  Laws.not_programUntouched_typesThroughWorkers Session.holder

theorem typed_arrives (read : List UInt8 → List UInt8) (kept : Os.Channel.Kept read)
    (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
    (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat)
    (carried : Laws.Carried Session.attach read mode cols rows events heard line taken) :
    Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
      (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base heard line
      taken :=
  Laws.typedArrives_of_exact kept Attach.attach_goes_on_holds Hold.holder_exact_holds mode cols rows
    events exe own base heard line taken carried

theorem typed_arrives_rejects_typing_over_worker :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried (Attach.Machine.typesOverWorker Session.attach) read mode cols rows events
                heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base
                heard line taken :=
  Laws.not_typedArrives_typesOverWorker Session.holder Attach.attach_goes_on_holds

theorem typed_arrives_rejects_overtyping :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried (Attach.Machine.overtypes Session.attach) read mode cols rows events heard
                line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base
                heard line taken :=
  Laws.not_typedArrives_overtypes Attach.attach_goes_on_holds Hold.holder_exact_holds
    Attach.offered_line (List.cons_ne_nil _ _)

theorem typed_arrives_rejects_typing_looking :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried (Attach.Machine.typesLooking Session.attach) read mode cols rows events
                heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) Session.holder mode cols rows events exe own base
                heard line taken :=
  Laws.not_typedArrives_typesLooking Attach.attach_goes_on_holds Hold.holder_exact_holds

theorem typed_arrives_rejects_typing_nothing :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried Session.attach read mode cols rows events heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) (Hold.Holder.typesNothing Session.holder) mode cols
                rows events exe own base heard line taken :=
  Laws.not_typedArrives_typesNothing Session.holder Attach.attach_goes_on_holds

theorem typed_arrives_rejects_typing_through_workers :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried Session.attach read mode cols rows events heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) (Hold.Holder.typesThroughWorkers Session.holder)
                mode cols rows events exe own base heard line taken :=
  Laws.not_typedArrives_typesThroughWorkers Session.holder Attach.attach_goes_on_holds

theorem typed_arrives_rejects_repeating :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          ∀ (mode : Session.Mode) (cols rows : UInt32) (events : List Attach.Event) (exe : String)
            (own : Bool) (base : ByteArray) (heard : List Hold.Event) (line taken : Nat),
            Laws.Carried Session.attach read mode cols rows events heard line taken →
              Laws.TypedArrives Session.wire Vt.Parser.feed Vt.Parser.atBoundary
                (Vt.Parser.of (Vt.Vt.init 1 1)) (Hold.Holder.repeats Session.holder) mode cols rows
                events exe own base heard line taken :=
  Laws.not_typedArrives_repeats Attach.attach_goes_on_holds Hold.holder_exact_holds

theorem views_true {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool)
    (base : ByteArray) (s₀ : M.State) (heard : List Hold.Event) (here : String)
    (began : (M.unpack base).map Prod.fst = some s₀)
    (honest : Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard) :
    Laws.ViewsTrue Session.eventNotes Session.holder Session.worker M exe own base s₀ heard here :=
  Laws.viewsTrue_of_exact Hold.holder_exact_holds
    (Hold.workers_cost_nothing_holds M exe own base s₀ · began) began heard here honest

theorem views_true_rejects_skipping_notes :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event) (here : String),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Laws.ViewsTrue Session.eventNotes Session.holder (Hold.Worker.skipsNotes Session.worker) M
            exe own base s₀ heard here :=
  Hold.counting_moves.elim fun _ moves =>
    Laws.not_viewsTrue_skipsNotes Hold.holder_exact_holds
      (Hold.workers_cost_nothing_holds Hold.counting "" true .empty (0 : Nat) [] rfl trivial) rfl
      moves.1 moves.2.1 moves.2.2

theorem views_true_rejects_forgetting_notes :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event) (here : String),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Laws.ViewsTrue Session.eventNotes (Hold.Holder.forgetsNotes Session.holder) Session.worker
            M exe own base s₀ heard here :=
  Hold.counting_moves.elim fun _ moves =>
    Laws.not_viewsTrue_forgetsNotes Hold.holder_exact_holds
      (Hold.workers_cost_nothing_holds Hold.counting "" true .empty (0 : Nat) [] rfl trivial) rfl
      moves.1 moves.2.1 moves.2.2

theorem newest_kept : Laws.NewestKept Session.eventNotes Session.holder :=
  Laws.newestKept_of_exact Hold.holder_exact_holds

theorem newest_kept_rejects_forgetting_newest :
    ¬Laws.NewestKept Session.eventNotes (Hold.Holder.forgetsNewest Session.holder) :=
  Laws.not_newestKept_forgetsNewest Hold.holder_exact_holds

theorem newest_kept_rejects_flushing_never :
    ¬Laws.NewestKept Session.eventNotes (Hold.Holder.flushesNever Session.holder) :=
  (Hold.large_item Hold.readAhead).elim fun _ large =>
    Laws.not_newestKept_flushesNever Hold.holder_exact_holds (Nat.le_of_lt large.1)

theorem newest_kept_rejects_telling_no_read :
    ¬Laws.NewestKept Session.eventNotes (Hold.Holder.tellsNoRead Session.holder) :=
  Laws.not_newestKept_tellsNoRead _ _

theorem nothing_waits_below :
    Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
      (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach Session.holder :=
  Laws.nothingWaitsBelow_of_exact Attach.attach_goes_on_holds Hold.holder_exact_holds

theorem nothing_waits_below_rejects_typing_over_worker :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOverWorker Session.attach)
        Session.holder :=
  Laws.not_nothingWaitsBelow_typesOverWorker Session.holder Attach.attach_goes_on_holds

theorem nothing_waits_below_rejects_typing_only_hearing :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOnlyHearing Session.attach)
        Session.holder :=
  Laws.not_nothingWaitsBelow_typesOnlyHearing Session.holder Attach.attach_goes_on_holds

theorem nothing_waits_below_rejects_reading_ahead :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.readsAhead Session.attach)
        Session.holder := Laws.not_nothingWaitsBelow_readsAhead _ _ _ _ _ _

theorem nothing_waits_below_rejects_holding_all_shown :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.holdsAllShown Session.attach)
        Session.holder :=
  Attach.shown_fills.elim fun _ fills =>
    fills.elim fun _ fills =>
      Laws.not_nothingWaitsBelow_holdsAllShown _ _ _ _ _ _ fills.1 fills.2.1 fills.2.2

theorem nothing_waits_below_rejects_leaving_holding :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesHolding Session.attach)
        Session.holder :=
  Laws.not_nothingWaitsBelow_leavesHolding Session.holder Attach.attach_goes_on_holds

theorem nothing_waits_below_rejects_staying_for_good :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.staysForGood Session.attach)
        Session.holder :=
  Laws.not_nothingWaitsBelow_staysForGood Session.holder Attach.attach_goes_on_holds

theorem nothing_waits_below_rejects_leaving_slowly :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesSlowly Session.attach)
        Session.holder := Laws.not_nothingWaitsBelow_leavesSlowly _ _ _ _ _ _

theorem nothing_waits_below_rejects_typing_through_workers :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach
        (Hold.Holder.typesThroughWorkers Session.holder) :=
  Laws.not_nothingWaitsBelow_typesThroughWorkers _ _ _ _ _ _

theorem nothing_waits_below_rejects_typing_nothing :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach (Hold.Holder.typesNothing Session.holder) :=
  Laws.not_nothingWaitsBelow_typesNothing _ _ _ _ _ _

theorem nothing_waits_below_rejects_waiting_for_good :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach (Hold.Holder.waitsForGood Session.holder) :=
  (Hold.large_item Hold.readAhead).elim fun _ large =>
    Laws.not_nothingWaitsBelow_waitsForGood _ _ _ _ _ Hold.holder_exact_holds (Nat.le_of_lt large.1)

theorem nothing_waits_below_rejects_waiting_long :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach (Hold.Holder.waitsLong Session.holder) :=
  Laws.not_nothingWaitsBelow_waitsLong _ _ _ _ _ _

theorem nothing_waits_below_rejects_reading_never :
    ¬Laws.NothingWaitsBelow Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach (Hold.Holder.readsNever Session.holder) :=
  Laws.not_nothingWaitsBelow_readsNever _ _ _ _ _ _

theorem no_worker_keeps : Laws.NoWorkerKeeps Session.holder :=
  Laws.noWorkerKeeps_of_exact Hold.holder_exact_holds

theorem no_worker_keeps_rejects_burying_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.buriesNone Session.holder) :=
  Laws.not_noWorkerKeeps_buriesNone Hold.holder_exact_holds

theorem no_worker_keeps_rejects_awaiting_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsNone Session.holder) :=
  Laws.not_noWorkerKeeps_awaitsNone _

theorem no_worker_keeps_rejects_waiting_workers_long :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsWorkersLong Session.holder) :=
  Laws.not_noWorkerKeeps_waitsWorkersLong Hold.holder_exact_holds

theorem no_worker_keeps_rejects_waiting_workers_briefly :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsWorkersBriefly Session.holder) :=
  Laws.not_noWorkerKeeps_waitsWorkersBriefly Hold.holder_exact_holds

theorem no_worker_keeps_rejects_forgetting_stalls :
    ¬Laws.NoWorkerKeeps (Hold.Holder.forgetsStalls Session.holder) :=
  Laws.not_noWorkerKeeps_forgetsStalls Hold.holder_exact_holds

theorem no_worker_keeps_rejects_nudging_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.nudgesNone Session.holder) :=
  Laws.not_noWorkerKeeps_nudgesNone Hold.holder_exact_holds

theorem no_worker_keeps_rejects_nudging_again :
    ¬Laws.NoWorkerKeeps (Hold.Holder.nudgesAgain Session.holder) :=
  Laws.not_noWorkerKeeps_nudgesAgain Hold.holder_exact_holds

theorem no_worker_keeps_rejects_burying_idle :
    ¬Laws.NoWorkerKeeps (Hold.Holder.buriesIdle Session.holder) :=
  Laws.not_noWorkerKeeps_buriesIdle Hold.holder_exact_holds

theorem no_worker_keeps_rejects_burying_coming :
    ¬Laws.NoWorkerKeeps (Hold.Holder.buriesComing Session.holder) :=
  Laws.not_noWorkerKeeps_buriesComing _

theorem no_worker_keeps_rejects_awaiting_typed :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsTyped Session.holder) :=
  Laws.not_noWorkerKeeps_awaitsTyped Hold.holder_exact_holds

theorem no_worker_keeps_rejects_awaiting_until_read :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsUntilRead Session.holder) :=
  Laws.not_noWorkerKeeps_awaitsUntilRead _

theorem no_worker_keeps_rejects_awaiting_taken :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsTaken Session.holder) :=
  Laws.not_noWorkerKeeps_awaitsTaken Hold.holder_exact_holds

theorem no_worker_keeps_rejects_awaiting_answered :
    ¬Laws.NoWorkerKeeps (Hold.Holder.awaitsAnswered Session.holder) :=
  Laws.not_noWorkerKeeps_awaitsAnswered Hold.holder_exact_holds

theorem no_worker_keeps_rejects_waiting_anew_for_words :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsAnewForWords Session.holder) :=
  Laws.not_noWorkerKeeps_waitsAnewForWords Hold.holder_exact_holds

theorem no_worker_keeps_rejects_waiting_once :
    ¬Laws.NoWorkerKeeps (Hold.Holder.waitsOnce Session.holder) :=
  Laws.not_noWorkerKeeps_waitsOnce Hold.holder_exact_holds

theorem no_worker_keeps_rejects_starting_none :
    ¬Laws.NoWorkerKeeps (Hold.Holder.startsNone Session.holder) :=
  Laws.not_noWorkerKeeps_startsNone _

end Linger
