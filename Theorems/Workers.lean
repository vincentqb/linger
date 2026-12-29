module

public import Linger.Session.CoreCode.Attach
public import Linger.Session.CoreCode.Hold
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec.Attach
public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreSpec.Wrong.Hold
public import Os.WorldSpec
public import Terminal.CoreCode.Parser
import all Linger.Session.Proofs.Attach
import all Linger.Session.Proofs.Hold
import Linger.Session.Proofs.Laws

/-! # Part 8 of `Challenge.lean`, a session's holder, its worker and its clients: the proofs of its
headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Session Terminal

theorem talk_exact (read : List UInt8 → List UInt8) (kept : Os.Channel.Kept read) :
    Hold.TalkExact Session.talk Session.eventNotes Session.wire read :=
  Hold.talk_exact_holds read kept

theorem talk_exact_rejects_unheld :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.forgetsHeld Session.talk) Session.eventNotes Session.wire
            read := Hold.talk_exact_rejects_unheld_holds

theorem talk_exact_rejects_told_cut :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.losesTold Session.talk) Session.eventNotes Session.wire
            read := Hold.talk_exact_rejects_told_cut_holds

theorem talk_exact_rejects_said_cut :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.losesSaid Session.talk) Session.eventNotes Session.wire
            read := Hold.talk_exact_rejects_said_cut_holds

theorem talk_exact_rejects_answer_cut :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact (Hold.Talk.readsCut Session.talk) Session.eventNotes Session.wire
            read := Hold.talk_exact_rejects_answer_cut_holds

theorem talk_exact_rejects_events_lost :
    ¬∀ (read : List UInt8 → List UInt8),
        Os.Channel.Kept read →
          Hold.TalkExact Session.talk (Hold.Notes.losesLast Session.eventNotes) Session.wire
            read := Hold.talk_exact_rejects_events_lost_holds

theorem talk_frozen : Hold.TalkFrozen Session.talk Session.eventNotes Session.wire :=
  Hold.talk_frozen_holds

theorem talk_frozen_rejects_undirected :
    ¬Hold.TalkFrozen (Hold.Talk.forgetsDirs Session.talk) Session.eventNotes Session.wire :=
  Hold.talk_frozen_rejects_undirected_holds

theorem talk_frozen_rejects_renamed :
    ¬Hold.TalkFrozen (Hold.Talk.renames Session.talk) Session.eventNotes Session.wire :=
  Hold.talk_frozen_rejects_renamed_holds

theorem talk_frozen_rejects_told_renumbered :
    ¬Hold.TalkFrozen (Hold.Talk.renumbersTold Session.talk) Session.eventNotes Session.wire :=
  Hold.talk_frozen_rejects_told_renumbered_holds

theorem talk_frozen_rejects_said_renumbered :
    ¬Hold.TalkFrozen (Hold.Talk.renumbersSaid Session.talk) Session.eventNotes Session.wire :=
  Hold.talk_frozen_rejects_said_renumbered_holds

theorem talk_frozen_rejects_recounted :
    ¬Hold.TalkFrozen (Hold.Talk.recounts Session.talk) Session.eventNotes Session.wire :=
  Hold.talk_frozen_rejects_recounted_holds

theorem talk_frozen_rejects_events_renumbered :
    ¬Hold.TalkFrozen Session.talk (Hold.Notes.renumbered Session.eventNotes) Session.wire :=
  Hold.talk_frozen_rejects_events_renumbered_holds

theorem talk_frozen_rejects_asks_renumbered :
    ¬Hold.TalkFrozen Session.talk (Hold.Notes.renumbersAsks Session.eventNotes)
        (Wire.Codec.renumbersAsks Session.wire) := Hold.talk_frozen_rejects_asks_renumbered_holds

theorem talk_refuses : Hold.TalkRefuses Session.talk Session.eventNotes Session.worker :=
  Hold.talk_refuses_holds

theorem talk_refuses_rejects_told_guess :
    ¬Hold.TalkRefuses (Hold.Talk.guesses Session.talk) Session.eventNotes Session.worker :=
  Hold.talk_refuses_rejects_told_guess_holds

theorem talk_refuses_rejects_said_guess :
    ¬Hold.TalkRefuses (Hold.Talk.guessesSaid Session.talk) Session.eventNotes Session.worker :=
  Hold.talk_refuses_rejects_said_guess_holds

theorem talk_refuses_rejects_events_guess :
    ¬Hold.TalkRefuses Session.talk (Hold.Notes.guesses Session.eventNotes) Session.worker :=
  Hold.talk_refuses_rejects_events_guess_holds

theorem talk_refuses_rejects_unread_note :
    ¬Hold.TalkRefuses Session.talk Session.eventNotes
        (Hold.Worker.skipsUnread Session.eventNotes Session.worker) :=
  Hold.talk_refuses_rejects_unread_note_holds

theorem holder_exact : Hold.HolderExact Session.eventNotes Session.holder := Hold.holder_exact_holds

theorem holder_exact_rejects_repeating :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.repeats Session.holder) :=
  Hold.holder_exact_rejects_repeating_holds

theorem holder_exact_rejects_hanging_up :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.hangsUp Session.holder) :=
  Hold.holder_exact_rejects_hanging_up_holds

theorem holder_exact_rejects_asking_nothing :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.asksNothing Session.holder) :=
  Hold.holder_exact_rejects_asking_nothing_holds

theorem holder_exact_rejects_giving_nothing :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.givesNothing Session.holder) :=
  Hold.holder_exact_rejects_giving_nothing_holds

theorem holder_exact_rejects_typing_nothing :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.typesNothing Session.holder) :=
  Hold.holder_exact_rejects_typing_nothing_holds

theorem holder_exact_rejects_typing_through_workers :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.typesThroughWorkers Session.holder) :=
  Hold.holder_exact_rejects_typing_through_workers_holds

theorem holder_exact_rejects_unturned :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.keepsTurns Session.holder) :=
  Hold.holder_exact_rejects_unturned_holds

theorem holder_exact_rejects_unbounded :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.hearsAlways Session.holder) :=
  Hold.holder_exact_rejects_unbounded_holds

theorem holder_exact_rejects_answering_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.answersNone Session.holder) :=
  Hold.holder_exact_rejects_answering_none_holds

theorem holder_exact_rejects_uncounted :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.countsNothing Session.holder) :=
  Hold.holder_exact_rejects_uncounted_holds

theorem holder_exact_rejects_left_open :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.leavesOpen Session.holder) :=
  Hold.holder_exact_rejects_left_open_holds

theorem holder_exact_rejects_forgetting_notes :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsNotes Session.holder) :=
  Hold.holder_exact_rejects_forgetting_notes_holds

theorem holder_exact_rejects_forgetting_items :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsItems Session.holder) :=
  Hold.holder_exact_rejects_forgetting_items_holds

theorem holder_exact_rejects_telling_taken :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.tellsTaken Session.holder) :=
  Hold.holder_exact_rejects_telling_taken_holds

theorem holder_exact_rejects_telling_typed :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.tellsTyped Session.holder) :=
  Hold.holder_exact_rejects_telling_typed_holds

theorem holder_exact_rejects_talking_on :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.talksOn Session.holder) :=
  Hold.holder_exact_rejects_talking_on_holds

theorem holder_exact_rejects_forgetting_deaths :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsDeaths Session.holder) :=
  Hold.holder_exact_rejects_forgetting_deaths_holds

theorem holder_exact_rejects_blaming_items :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.blamesItems Session.holder) :=
  Hold.holder_exact_rejects_blaming_items_holds

theorem holder_exact_rejects_losing_untold :
    ¬Hold.HolderExact Session.eventNotes
        (Hold.Holder.losesUntold Session.eventNotes Session.holder) :=
  Hold.holder_exact_rejects_losing_untold_holds

theorem holder_exact_rejects_counting_bytes :
    ¬Hold.HolderExact Session.eventNotes
        (Hold.Holder.countsBytes Session.eventNotes Session.holder) :=
  Hold.holder_exact_rejects_counting_bytes_holds

theorem holder_exact_rejects_counting_on :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.countsOn Session.holder) :=
  Hold.holder_exact_rejects_counting_on_holds

theorem holder_exact_rejects_counting_frozen :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.countsFrozen Session.holder) :=
  Hold.holder_exact_rejects_counting_frozen_holds

theorem holder_exact_rejects_counting_starts :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.countsStarts Session.holder) :=
  Hold.holder_exact_rejects_counting_starts_holds

theorem holder_exact_rejects_forgetting_discard :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsDiscard Session.holder) :=
  Hold.holder_exact_rejects_forgetting_discard_holds

theorem holder_exact_rejects_starting_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.startsNone Session.holder) :=
  Hold.holder_exact_rejects_starting_none_holds

theorem holder_exact_rejects_starting_same :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.startsSame Session.holder) :=
  Hold.holder_exact_rejects_starting_same_holds

theorem holder_exact_rejects_trusting :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.trusts Session.holder) :=
  Hold.holder_exact_rejects_trusting_holds

theorem holder_exact_rejects_no_nap :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.napsNever Session.holder) :=
  Hold.holder_exact_rejects_no_nap_holds

theorem holder_exact_rejects_ending_too :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.endsToo Session.holder) :=
  Hold.holder_exact_rejects_ending_too_holds

theorem holder_exact_rejects_reading_never :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.readsNever Session.holder) :=
  Hold.holder_exact_rejects_reading_never_holds

theorem holder_exact_rejects_reading_always :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.readsAlways Session.holder) :=
  Hold.holder_exact_rejects_reading_always_holds

theorem holder_exact_rejects_waiting_for_good :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsForGood Session.holder) :=
  Hold.holder_exact_rejects_waiting_for_good_holds

theorem holder_exact_rejects_waiting_long :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsLong Session.holder) :=
  Hold.holder_exact_rejects_waiting_long_holds

theorem holder_exact_rejects_late_for_good :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.lateForGood Session.holder) :=
  Hold.holder_exact_rejects_late_for_good_holds

theorem holder_exact_rejects_forgetting_newest :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsNewest Session.holder) := fun wrong =>
  Laws.not_newestKept_forgetsNewest Hold.holder_exact_holds (Laws.newestKept_of_exact wrong)

theorem holder_exact_rejects_flushing_never :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.flushesNever Session.holder) := fun wrong =>
  (Hold.large_item Hold.readAhead).elim fun _ large =>
    Laws.not_newestKept_flushesNever Hold.holder_exact_holds (Nat.le_of_lt large.1)
      (Laws.newestKept_of_exact wrong)

theorem holder_exact_rejects_telling_no_read :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.tellsNoRead Session.holder) := fun wrong =>
  Laws.not_newestKept_tellsNoRead _ _ (Laws.newestKept_of_exact wrong)

theorem holder_exact_rejects_burying_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.buriesNone Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_buriesNone Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_awaiting_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsNone Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_awaitsNone _ (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_waiting_workers_long :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsWorkersLong Session.holder) :=
  fun wrong =>
  Laws.not_noWorkerKeeps_waitsWorkersLong Hold.holder_exact_holds
    (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_waiting_workers_briefly :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsWorkersBriefly Session.holder) :=
  fun wrong =>
  Laws.not_noWorkerKeeps_waitsWorkersBriefly Hold.holder_exact_holds
    (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_forgetting_stalls :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.forgetsStalls Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_forgetsStalls Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_nudging_none :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.nudgesNone Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_nudgesNone Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_nudging_again :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.nudgesAgain Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_nudgesAgain Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_burying_idle :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.buriesIdle Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_buriesIdle Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_burying_coming :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.buriesComing Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_buriesComing _ (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_awaiting_typed :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsTyped Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_awaitsTyped Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_awaiting_until_read :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsUntilRead Session.holder) :=
  fun wrong => Laws.not_noWorkerKeeps_awaitsUntilRead _ (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_awaiting_taken :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsTaken Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_awaitsTaken Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_awaiting_answered :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.awaitsAnswered Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_awaitsAnswered Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_waiting_anew_for_words :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsAnewForWords Session.holder) :=
  fun wrong =>
  Laws.not_noWorkerKeeps_waitsAnewForWords Hold.holder_exact_holds
    (Laws.noWorkerKeeps_of_exact wrong)

theorem holder_exact_rejects_waiting_once :
    ¬Hold.HolderExact Session.eventNotes (Hold.Holder.waitsOnce Session.holder) := fun wrong =>
  Laws.not_noWorkerKeeps_waitsOnce Hold.holder_exact_holds (Laws.noWorkerKeeps_of_exact wrong)

theorem workers_cost_nothing {V Plan : Type} (M : Session.Machine V Plan) (exe : String)
    (own : Bool) (base : ByteArray) (s₀ : M.State) (heard : List Hold.Event)
    (began : (M.unpack base).map Prod.fst = some s₀)
    (honest : Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard) :
    Hold.WorkersCostNothing Session.eventNotes Session.worker M exe own base s₀ heard :=
  Hold.workers_cost_nothing_holds M exe own base s₀ heard began honest

theorem workers_cost_nothing_rejects_skipping_notes :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing Session.eventNotes (Hold.Worker.skipsNotes Session.worker) M exe
            own base s₀ heard := Hold.workers_cost_nothing_rejects_skipping_notes_holds

theorem workers_cost_nothing_rejects_untold_ending :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing Session.eventNotes (Hold.Worker.endsUntold Session.worker) M exe
            own base s₀ heard := Hold.workers_cost_nothing_rejects_untold_ending_holds

theorem workers_cost_nothing_rejects_kept_discarded :
    ¬∀ {V Plan : Type} (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
        (s₀ : M.State) (heard : List Hold.Event),
        (M.unpack base).map Prod.fst = some s₀ →
          Hold.AllHonest M Session.eventNotes s₀ (Hold.Ledger.begin exe own base) heard →
          Hold.WorkersCostNothing Session.eventNotes (Hold.Worker.keepsDiscarded Session.worker) M
            exe own base s₀ heard := Hold.workers_cost_nothing_rejects_kept_discarded_holds

theorem no_item_sticks : Hold.NoItemSticks Session.worker := Hold.no_item_sticks_holds

theorem no_item_sticks_rejects_taking_none :
    ¬Hold.NoItemSticks (Hold.Worker.takesNone Session.worker) :=
  Hold.no_item_sticks_rejects_taking_none_holds

theorem no_item_sticks_rejects_taking_all :
    ¬Hold.NoItemSticks (Hold.Worker.takesAll Session.worker) :=
  Hold.no_item_sticks_rejects_taking_all_holds

theorem no_item_sticks_rejects_taking_all_soon :
    ¬Hold.NoItemSticks (Hold.Worker.takesAllSoon Session.worker) :=
  Hold.no_item_sticks_rejects_taking_all_soon_holds

theorem no_item_sticks_rejects_passing_nothing :
    ¬Hold.NoItemSticks (Hold.Worker.passesNothing Session.worker) :=
  Hold.no_item_sticks_rejects_passing_nothing_holds

theorem no_item_sticks_rejects_passing_ends :
    ¬Hold.NoItemSticks (Hold.Worker.passesEnds Session.worker) :=
  Hold.no_item_sticks_rejects_passing_ends_holds

theorem no_item_sticks_rejects_passing_on :
    ¬Hold.NoItemSticks (Hold.Worker.passesOn Session.worker) :=
  Hold.no_item_sticks_rejects_passing_on_holds

theorem no_item_sticks_rejects_passing_untold :
    ¬Hold.NoItemSticks (Hold.Worker.passesUntold Session.worker) :=
  Hold.no_item_sticks_rejects_passing_untold_holds

theorem attach_goes_on :
    Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
      (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach := Attach.attach_goes_on_holds

theorem attach_goes_on_rejects_typing_over_worker :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOverWorker Session.attach) :=
  Attach.attach_goes_on_rejects_typing_over_worker_holds

theorem attach_goes_on_rejects_dying_with_worker :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.diesWithWorker Session.attach) :=
  Attach.attach_goes_on_rejects_dying_with_worker_holds

theorem attach_goes_on_rejects_coming_back_forever :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.comesBackForever Session.attach) :=
  Attach.attach_goes_on_rejects_coming_back_forever_holds

theorem attach_goes_on_rejects_leaving_cut :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesCut Session.attach) :=
  Attach.attach_goes_on_rejects_leaving_cut_holds

theorem attach_goes_on_rejects_overtyping :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.overtypes Session.attach) :=
  Attach.attach_goes_on_rejects_overtyping_holds

theorem attach_goes_on_rejects_typing_looking :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesLooking Session.attach) :=
  Attach.attach_goes_on_rejects_typing_looking_holds

theorem attach_goes_on_rejects_keeping_size :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.keepsSize Session.attach) :=
  Attach.attach_goes_on_rejects_keeping_size_holds

theorem attach_goes_on_rejects_typing_unsaid :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesUnsaid Session.attach) :=
  Attach.attach_goes_on_rejects_typing_unsaid_holds

theorem attach_goes_on_rejects_saying_every_size :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.saysEverySize Session.attach) :=
  Attach.attach_goes_on_rejects_saying_every_size_holds

theorem attach_goes_on_rejects_forgetting_asks :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.forgetsAsks Session.attach) :=
  Attach.attach_goes_on_rejects_forgetting_asks_holds

theorem attach_goes_on_rejects_losing_why :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.losesWhy Session.attach) :=
  Attach.attach_goes_on_rejects_losing_why_holds

theorem attach_goes_on_rejects_unseeing :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1))
        (Attach.Machine.unseeing (Vt.Parser.of (Vt.Vt.init 1 1)) Session.attach) :=
  Attach.attach_goes_on_rejects_unseeing_holds

theorem attach_goes_on_rejects_typing_only_hearing :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.typesOnlyHearing Session.attach) :=
  Attach.attach_goes_on_rejects_typing_only_hearing_holds

theorem attach_goes_on_rejects_reading_ahead :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.readsAhead Session.attach) :=
  Attach.attach_goes_on_rejects_reading_ahead_holds

theorem attach_goes_on_rejects_holding_all_shown :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.holdsAllShown Session.attach) :=
  Attach.attach_goes_on_rejects_holding_all_shown_holds

theorem attach_goes_on_rejects_leaving_holding :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesHolding Session.attach) :=
  Attach.attach_goes_on_rejects_leaving_holding_holds

theorem attach_goes_on_rejects_staying_for_good :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.staysForGood Session.attach) :=
  Attach.attach_goes_on_rejects_staying_for_good_holds

theorem attach_goes_on_rejects_showing_leaver :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.showsLeaver Session.attach) :=
  Attach.attach_goes_on_rejects_showing_leaver_holds

theorem attach_goes_on_rejects_leaving_slowly :
    ¬Session.Attach.GoesOn Session.wire Vt.Parser.feed Vt.Parser.atBoundary
        (Vt.Parser.of (Vt.Vt.init 1 1)) (Attach.Machine.leavesSlowly Session.attach) :=
  Attach.attach_goes_on_rejects_leaving_slowly_holds

end Linger
