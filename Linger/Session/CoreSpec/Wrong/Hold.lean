module

public import Linger.Session.CoreSpec.Hold

public section

namespace Linger.Session.Wire.Codec

@[expose]
def swapAsks : Msg → Msg
  | .kill => .detachAll
  | .detachAll => .kill
  | m => m

@[expose]
def renumbersAsks (W : Codec) : Codec :=
  { W with
    encode := fun m => W.encode (swapAsks m),
    feed := fun d chunk => ((W.feed d chunk).1, (W.feed d chunk).2.map swapAsks) }

end Linger.Session.Wire.Codec

namespace Linger.Session.Hold

namespace Talk

@[expose]
def forgetsDirs (T : Talk) : Talk := { T with within := fun _ => T.within none }

@[expose]
def forgetsHeld (T : Talk) : Talk := { T with begins := fun id chan _ => T.begins id chan false }

@[expose]
def renames (T : Talk) : Talk :=
  { T with
    begins := fun id chan held => "" :: T.begins id chan held,
    begun := fun words => T.begun words.tail }

@[expose]
def losesTold (T : Talk) : Talk := { T with told := fun b => (T.told b).map fun r => (r.1, .empty) }

@[expose]
def losesSaid (T : Talk) : Talk := { T with said := fun b => (T.said b).map fun r => (r.1, .empty) }

@[expose]
def swapTold : Told → Told
  | .mark => .took 0
  | .took 0 => .mark
  | word => word

@[expose]
def renumbersTold (T : Talk) : Talk :=
  { T with
    tell := fun word => T.tell (swapTold word),
    told := fun b => (T.told b).map fun r => (r.1.map swapTold, r.2) }

@[expose]
def swapSaid : Said → Said
  | .pause => .over
  | .over => .pause
  | word => word

@[expose]
def renumbersSaid (T : Talk) : Talk :=
  { T with
    say := fun word => T.say (swapSaid word),
    said := fun b => (T.said b).map fun r => (r.1.map swapSaid, r.2) }

@[expose]
def guesses (T : Talk) : Talk :=
  { T with told := fun b => some ((T.told b).getD ([.mark], .empty)) }

@[expose]
def guessesSaid (T : Talk) : Talk := { T with said := fun b => some ((T.said b).getD ([], .empty)) }

@[expose]
def readsCut (T : Talk) : Talk := { T with answered := fun b => some ((T.answered b).getD 0) }

@[expose]
def recounts (T : Talk) : Talk :=
  { T with
    answer := fun typed => T.answer (typed + 1), answered := fun b => (T.answered b).map (· - 1) }

end Talk

namespace Notes

@[expose]
def losesLast (N : Notes) : Notes := { N with events := fun b => (N.events b).map List.dropLast }

@[expose]
def swap : Session.Event → Session.Event
  | .malformed id => .closed id
  | .closed id => .malformed id
  | e => e

@[expose]
def renumbered (N : Notes) : Notes where
  note events := N.note (events.map swap)
  events b := (N.events b).map (·.map swap)

@[expose]
def swapAsks : Session.Event → Session.Event
  | .msg id m => .msg id (Wire.Codec.swapAsks m)
  | e => e

@[expose]
def renumbersAsks (N : Notes) : Notes where
  note events := N.note (events.map swapAsks)
  events b := (N.events b).map (·.map swapAsks)

@[expose]
def guesses (N : Notes) : Notes := { N with events := fun b => some ((N.events b).getD []) }

@[expose]
def refusesPassed (N : Notes) : Notes :=
  { N with events := fun b => if b.data.toList.head? = some 12 then none else N.events b }

end Notes

namespace Holder

@[expose]
def repeats (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2 ++ (H.step s e).2) }

@[expose]
def hangsUp (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => ((H.step s e).1, .ask .hangUp :: (H.step s e).2)
      | _ => H.step s e }

@[expose]
def asksNothing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .ask _ => false
          | _ => true) }

@[expose]
def givesNothing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .give _ => false
          | _ => true) }

@[expose]
def typesNothing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .typed .. => ((H.step s e).1, [])
      | _ => H.step s e }

@[expose]
def typesThroughWorkers (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .said (.here _) => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .died _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | .typed .. => ((s.1, (H.step s.2 e).1), if s.1 then (H.step s.2 e).2 else [])
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := if s.1 then H.hears s.2 else []
  awaits s := H.awaits s.2
  counts := H.counts

@[expose]
def keepsTurns (H : Holder) : Holder where
  State := List Nat × H.State
  begin exe own base := ([], H.begin exe own base)
  step s e :=
    match e with
    | .opened line => ((s.1 ++ [line], (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := s.1.filter (H.hears s.2).contains
  awaits s := H.awaits s.2
  counts := H.counts

@[expose]
def hearsAlways (H : Holder) : Holder where
  State := List Nat × H.State
  begin exe own base := ([], H.begin exe own base)
  step s e :=
    match e with
    | .opened line => ((s.1 ++ [line], (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := s.1
  awaits s := H.awaits s.2
  counts := H.counts

@[expose]
def answersNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .answer .. => false
          | _ => true) }

@[expose]
def uncounted : Effect → Effect
  | .answer line _ => .answer line 0
  | eff => eff

@[expose]
def countsNothing (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map uncounted) }

@[expose]
def leavesOpen (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .read _ =>
        ((H.step s e).1,
          (H.step s e).2.filter fun
            | .answer .. => false
            | _ => true)
      | _ => H.step s e }

@[expose]
def unnoted : Effect → Effect
  | .tell (.start s) => .tell (.start { s with notes := [] })
  | eff => eff

@[expose]
def forgetsNotes (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map unnoted) }

@[expose]
def forgetsItems (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.here _) => ((H.step s e).1, (H.step s e).2.take 1)
      | _ => H.step s e }

@[expose]
def tellsTaken (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.round r) => H.step s (.said (.round { r with took := 0 }))
      | _ => H.step s e }

@[expose]
def talksOn (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said .pause => (s, (H.step s e).2)
      | _ => H.step s e }

@[expose]
def tellsTyped (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .typed _ input => H.step s (.said (.round { input }))
      | _ => H.step s e }

@[expose]
def undied : Effect → Effect
  | .tell (.start s) => .tell (.start { s with deaths := 0 })
  | eff => eff

@[expose]
def forgetsDeaths (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map undied) }

@[expose]
def blamesItems (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => H.step (H.step s (.said .alone)).1 e
      | _ => H.step s e }

@[expose]
def losesUntold (N : Notes) (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .tell (.item item) => item != N.note [.ptyOut gapLine]
          | _ => true) }

@[expose]
def countsBytes (N : Notes) (H : Holder) : Holder where
  State := List ByteArray × H.State
  begin exe own base := ([], H.begin exe own base)
  step s e :=
    match e with
    | .read item => ((s.1 ++ [N.note [item]], (H.step s.2 e).1), (H.step s.2 e).2)
    | .said (.round _) => (([], (H.step s.2 e).1), (H.step s.2 e).2)
    | .said (.here _) =>
      ((s.1, (H.step s.2 e).1),
        if (s.1.map (·.size)).sum < lateAhead then
          (H.step s.2 e).2.take 1 ++ s.1.map fun item => .tell (.item item)
        else (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := H.awaits s.2
  counts := H.counts

@[expose]
def undiscarded : Effect → Effect
  | .tell (.start s) => .tell (.start { s with discarded := false })
  | eff => eff

@[expose]
def forgetsDiscard (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map undiscarded) }

@[expose]
def startsNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .run .. => false
          | _ => true) }

@[expose]
def startsSame (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => H.step (H.step s (.said (.round {}))).1 (.died false)
      | _ => H.step s e }

@[expose]
def trusts (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died soon => H.step (H.step s (.said (.round {}))).1 (.died soon)
      | _ => H.step s e }

@[expose]
def unnapped : Effect → Effect
  | .run exe _ => .run exe 0
  | eff => eff

@[expose]
def napsNever (H : Holder) : Holder :=
  { H with step := fun s e => ((H.step s e).1, (H.step s e).2.map unnapped) }

@[expose]
def endsToo (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .died _ => ((H.step s e).1, [.over])
      | _ => H.step s e }

@[expose]
def readsNever (H : Holder) : Holder := { H with reads := fun _ => false }

@[expose]
def readsAlways (H : Holder) : Holder := { H with reads := fun _ => true }

@[expose]
def waitsForGood (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .late => (s, [])
      | _ => H.step s e }

@[expose]
def waitsLong (H : Holder) : Holder := { H with patience := 60000 }

@[expose]
def lateForGood (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .late => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := s.1 || H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := H.awaits s.2
  counts := H.counts

@[expose]
def forgetsNewest (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.here _) =>
        ((H.step s e).1,
          if 1 < (H.step s e).2.length then (H.step s e).2.dropLast else (H.step s e).2)
      | _ => H.step s e }

@[expose]
def flushesNever (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .said (.round _) =>
        ((H.step s e).1,
          (H.step s e).2.filter fun
            | .tell (.item _) => false
            | _ => true)
      | _ => H.step s e }

@[expose]
def tellsNoRead (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .read _ =>
        ((H.step s e).1,
          (H.step s e).2.filter fun
            | .tell (.item _) => false
            | _ => true)
      | _ => H.step s e }

@[expose]
def buriesNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .bury => false
          | _ => true) }

@[expose]
def awaitsNone (H : Holder) : Holder := { H with awaits := fun _ => none }

@[expose]
def waitsWorkersLong (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with ms := 600000 } }

@[expose]
def waitsWorkersBriefly (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with ms := 100 } }

@[expose]
def forgetsStalls (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with ms := stallMs } }

@[expose]
def nudgesNone (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      ((H.step s e).1,
        (H.step s e).2.filter fun
          | .tell (.took 0) => false
          | _ => true) }

@[expose]
def nudgesAgain (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .opened _ => ((H.step s e).1, .tell nudge :: (H.step s e).2)
      | _ => H.step s e }

@[expose]
def buriesIdle (H : Holder) : Holder :=
  { H with
    awaits := fun s => some ((H.awaits s).getD { nth := 0, ms := stallMs })
    step := fun s e =>
      match e with
      | .silent => ((H.step s e).1, [.bury])
      | _ => H.step s e }

@[expose]
def buriesComing (H : Holder) : Holder :=
  { H with
    step := fun s e =>
      match e with
      | .opened _ => ((H.step s e).1, (H.step s e).2 ++ [.bury])
      | _ => H.step s e }

@[expose]
def awaitsTyped (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .typed .. => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .said _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then some ((H.awaits s.2).getD { nth := 0, ms := stallMs }) else H.awaits s.2
  counts := H.counts

@[expose]
def awaitsUntilRead (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .read _ => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then none else H.awaits s.2
  counts := H.counts

@[expose]
def awaitsTaken (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .read _ => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .died _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then some ((H.awaits s.2).getD { nth := 0, ms := stallMs }) else H.awaits s.2
  counts := H.counts

@[expose]
def awaitsAnswered (H : Holder) : Holder where
  State := Bool × H.State
  begin exe own base := (false, H.begin exe own base)
  step s e :=
    match e with
    | .opened _ => ((true, (H.step s.2 e).1), (H.step s.2 e).2)
    | .died _ => ((false, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := if s.1 then some ((H.awaits s.2).getD { nth := 0, ms := stallMs }) else H.awaits s.2
  counts := H.counts

@[expose]
def waitsAnewForWords (H : Holder) : Holder where
  State := Nat × H.State
  begin exe own base := (0, H.begin exe own base)
  step s e :=
    match e with
    | .said _ => ((s.1 + 1, (H.step s.2 e).1), (H.step s.2 e).2)
    | _ => ((s.1, (H.step s.2 e).1), (H.step s.2 e).2)
  reads s := H.reads s.2
  patience := H.patience
  hears s := H.hears s.2
  awaits s := (H.awaits s.2).map fun w => { w with nth := w.nth + s.1 }
  counts := H.counts

@[expose]
def countsOn (H : Holder) : Holder :=
  { H with counts := fun s now runs wait => H.counts { s with wait } now runs wait }

@[expose]
def countsFrozen (H : Holder) : Holder :=
  { H with
    counts := fun s now runs wait =>
      if runs && wait.isSome && wait == s.wait then
        ({ wait, ms := s.ms + (now - s.seen), seen := now },
          wait.any (·.ms ≤ s.ms + (now - s.seen)))
      else H.counts s now runs wait }

@[expose]
def countsStarts (H : Holder) : Holder :=
  { H with counts := fun s now _ wait => H.counts s now true wait }

@[expose]
def waitsOnce (H : Holder) : Holder :=
  { H with awaits := fun s => (H.awaits s).map fun w => { w with nth := 0 } }

end Holder

namespace Worker

@[expose]
def skipsNotes (W : Worker) : Worker :=
  { W with resume := fun M s => W.resume M { s with notes := [] } }

@[expose]
def endsUntold (W : Worker) : Worker :=
  { W with resume := fun M s => (W.resume M s).map fun r => { r with ending := [] } }

@[expose]
def keepsDiscarded (W : Worker) : Worker :=
  { W with resume := fun M s => W.resume M { s with discarded := false } }

@[expose]
def skipsUnread (N : Notes) (W : Worker) : Worker :=
  { W with
    resume := fun M s =>
      W.resume M { s with notes := s.notes.filter fun n => (N.events n).isSome } }

@[expose]
def takesAll (W : Worker) : Worker := { W with takes := fun _ _ sizes => sizes.length }

@[expose]
def takesAllSoon (W : Worker) : Worker :=
  { W with takes := fun waited taken sizes => W.takes (min 1 waited) taken sizes }

@[expose]
def takesNone (W : Worker) : Worker :=
  { W with
    takes := fun waited taken sizes => if taken < waited then 0 else W.takes waited taken sizes }

@[expose]
def passesNothing (W : Worker) : Worker := { W with steps := fun _ _ e => [e] }

@[expose]
def passesEnds (W : Worker) : Worker :=
  { W with
    steps := fun deaths taken e =>
      if taken == 0 && decide (lostAfter ≤ deaths) then gapOf e else W.steps deaths taken e }

@[expose]
def passesOn (W : Worker) : Worker := { W with steps := fun deaths _ e => W.steps deaths 0 e }

@[expose]
def passesUntold (W : Worker) : Worker :=
  { W with steps := fun deaths taken e => (W.steps deaths taken e).filter (!isGap ·) }

end Worker

end Linger.Session.Hold
