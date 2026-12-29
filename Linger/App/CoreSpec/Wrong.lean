module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Linger.App.CoreSpec.Wrong.Serve
public import Linger.Os.CoreSpec.Wrong

public section

namespace Linger.App.Commands

@[expose]
def aliased : List Command :=
  [("attach", .attach), ("a", .attach), ("ls", .list), ("list", .list), ("l", .list),
        ("start", .start), ("resume", .resume), ("send", .send), ("s", .send), ("detach", .detach),
        ("d", .detach), ("kill", .kill), ("k", .kill), ("info", .list), ("i", .list),
        ("capture", .capture), ("c", .capture), ("resize", .resize), ("wait", .wait), ("w", .wait),
        ("get", .list), ("g", .list), ("rename", .rename)].map
    fun (word, op) => { word, op, options := [], named := .all, operands := "", summary := "" }

@[expose]
def Command.wordOnly (command : Command) : Command :=
  { command with
    options := [], operands := "", summary := "" }

end Linger.App.Commands

namespace Linger.App.Api

@[expose]
def Request.crossed : Request → Act
  | .detach target => (Request.kill target).act
  | request => request.act

end Linger.App.Api

namespace Linger.App.Kill

@[expose]
def byLock : Heard → Next
  | .free => .answer .done
  | _ => .again

end Linger.App.Kill

namespace Linger.App.Handover

@[expose]
def anyBuild (act : Api.Act) (_ : Nat) (fields : List (String × String)) : Plan :=
  if act.needsWire = true ∧ (Daemon.ofInfo fields).hands = true then .handOver else .keep

@[expose]
def keepsSend (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  match act with
  | .attach .writable _ =>
    if (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then .handOver
    else .keep
  | _ => .keep

@[expose]
def handsListing (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if
      (act.needsWire || act matches .list _) = true ∧
        (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then
    .handOver
  else .keep

end Linger.App.Handover

namespace Linger.App

@[expose]
def Client.waitFails {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with wait := fun _ _ _ _ => .answer .unknown }

@[expose]
def Client.unreadPatience {V : Type} (K : Client.Policy V) (patienceMs : Nat) : Client.Policy V :=
  { K with heldNameMs := patienceMs }

@[expose]
def Client.waitsOnSaved {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .recorded (some (.saved _)) => .again none
      | heard => K.wait deadline heldSince now heard }

@[expose]
def Client.looksOn {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .ended _ | .recorded (some _) | .held => K.wait deadline heldSince now heard
      | _ => .again none }

@[expose]
def Client.restartsHold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match K.wait deadline heldSince now heard with
      | .again (some _) => .again (some now)
      | next => next }

@[expose]
def Client.daemonAsHeld {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .elsewhere => K.wait deadline heldSince now .held
      | heard => K.wait deadline heldSince now heard }

@[expose]
def Client.byLock {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kill := Kill.byLock }

@[expose]
def Client.killsLate {V : Type} (K : Client.Policy V) (stuck : Kill.Heard) : Client.Policy V :=
  { K with kill := fun heard => if heard = stuck then .answer .late else K.kill heard }

@[expose]
def Client.killsMute {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with killSays := fun _ _ => none }

@[expose]
def Client.alwaysResumes {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with visit := fun viewer _ => if viewer == .watcher then [.show] else [.resume] }

@[expose]
def Client.restarts {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with starts := fun _ => true }

@[expose]
def Client.neverStarts {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with starts := fun _ => false }

@[expose]
def Client.savedAsKilled {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.saved signal) => [.show, .tell (.signaled signal), .discard]
      | _ => K.visit viewer record }

@[expose]
def Client.visitsAsWaits {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match (K.kept record true false false).answer with
      | some (.program outcome) => [.show, .tell outcome, .discard]
      | _ => if viewer == .watcher then [.show] else [.resume] }

@[expose]
def Client.unknowing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kept := fun _ _ _ _ => .ending .unknown }

@[expose]
def Client.missingEnded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record with
      | none => [.show, .tell .unknown, .discard]
      | some bytes => K.visit viewer (some bytes) }

@[expose]
def Client.visitsKnown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.map Session.Record.decode with
      | some none | some (some .dismissed) => []
      | _ => K.visit viewer record }

@[expose]
def Client.watcherDiscards {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended outcome) =>
        if viewer == .watcher then [.show, .tell outcome, .discard] else K.visit viewer record
      | _ => K.visit viewer record }

@[expose]
def Client.agentDiscards {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended outcome) =>
        if viewer == .agent && !outcome.interrupts then [.show, .tell outcome, .discard]
        else K.visit viewer record
      | _ => K.visit viewer record }

@[expose]
def Client.interruptedShown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended (.signaled signal)) =>
        if viewer == .watcher then K.visit viewer record
        else [.show, .tell (.signaled signal), .discard]
      | _ => K.visit viewer record }

@[expose]
def Client.unknownShown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended .unknown) =>
        if viewer == .watcher then K.visit viewer record else [.show, .tell .unknown, .discard]
      | _ => K.visit viewer record }

@[expose]
def Client.heldThrough {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with phases := fun steps => [.locked steps] }

@[expose]
def Client.writesInside {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .write, .release] }

@[expose]
def Client.writesNothing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .release] }

@[expose]
def Client.readsUnlocked {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.load, .render, .write] }

@[expose]
def Client.keeps {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := fun _ _ _ => .keep }

@[expose]
def Client.anyBuild {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.anyBuild }

@[expose]
def Client.keepsSend {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.keepsSend }

@[expose]
def Client.handsListing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.handsListing }

@[expose]
def Client.unreaching {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with reach := fun _ _ => .this }

@[expose]
def Client.mute {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with refusal := fun _ _ => "" }

@[expose]
def Client.damagedAsMissing {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    recover := fun create file =>
      match file with
      | .found bytes =>
        ((store.load bytes).map Recovery.resume).getD (if create then .fresh else .refuse .notFound)
      | file => K.recover create file }

@[expose]
def Client.unreadAsMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    recover := fun create file =>
      match file with
      | .failed _ => K.recover create .missing
      | file => K.recover create file }

@[expose]
def Client.suggestsKill {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    unloaded := fun file name path _ =>
      s!"session '{name}': its {file.noun} {path} is damaged and does not decode, so it stays as \
        it is; linger kill {name} discards it" }

@[expose]
def Client.newerAsDamaged {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    unloaded := fun file name path read =>
      match read with
      | .found _ => K.unloaded file name path (.found ByteArray.empty)
      | read => K.unloaded file name path read }

@[expose]
def Client.finalFirst {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    shows := fun saved final =>
      match final with
      | .missing => K.shows saved .missing
      | final => K.shows final .missing }

@[expose]
def Client.checkpointOnly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with shows := fun saved _ => K.shows saved .missing }

@[expose]
def Client.unreadAsNoCheckpoint {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    shows := fun saved final =>
      match saved with
      | .failed _ => K.shows .missing final
      | saved => K.shows saved final }

@[expose]
def Client.unresolvedAsMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unresolved := fun name _ _ => (.notFound, s!"no session '{name}'") }

@[expose]
def Client.alwaysFresh {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with recover := fun _ _ => .fresh }

@[expose]
def Client.sendsBlind {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with send := fun _ _ => .done }

@[expose]
def Client.sendsPart {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun total heard =>
      match heard with
      | .typed count => if count = 0 then K.send total heard else .done
      | heard => K.send total heard }

@[expose]
def Client.sendsCut {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun total heard =>
      match heard with
      | .cut => .done
      | heard => K.send total heard }

@[expose]
def Client.sendsEnded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun total heard =>
      match heard with
      | .typed count => if total ≤ count then .done else .refused
      | heard => K.send total heard }

@[expose]
def Client.untold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with sendSays := fun _ _ _ => [] }

@[expose]
def Client.waitsMute {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with waitingSays := fun _ _ => "" }

@[expose]
def Client.waitsUnasked {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with waitingSays := fun name _ => K.waitingSays name false }

@[expose]
def Client.unsentUntold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unsentSays := fun _ _ => "" }

@[expose]
def Client.unsentUncounted {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unsentSays := fun name _ => Attach.says name 0 }

@[expose]
def Client.lostIsDone {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    attachFound := fun why =>
      match why with
      | .lost => .done
      | why => K.attachFound why }

@[expose]
def Client.summarizesBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with summaryMs := 250 }

@[expose]
def Client.startsBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with startWaitMs := 1000 }

@[expose]
def Client.listensBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with socketWaitCapMs := 1000 }

@[expose]
def Client.upgradesBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with upgradeWaitMs := 1000 }

@[expose]
def Client.looksBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := 1000 }

@[expose]
def Client.summarizesForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with summaryMs := 3600000 }

@[expose]
def Client.startsForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with startWaitMs := 3600000 }

@[expose]
def Client.listensForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with socketWaitCapMs := 3600000 }

@[expose]
def Client.waitsOnTakerForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with takenWaitMs := 3600000 }

@[expose]
def Client.upgradesForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with upgradeWaitMs := 3600000 }

@[expose]
def Client.looksForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := 3600000 }

@[expose]
def Client.waitsOnTakerBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with takenWaitMs := 1000 }

@[expose]
def Client.killsUnwaited {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with killHears := fun _ => .ended }

@[expose]
def Client.killsUnended {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kill := fun heard => K.kill (if heard = .ended then .asked else heard) }

@[expose]
def Client.bareEndings {V : Type} (K : Client.Policy V)
    (outcomeFields : Session.Outcome → List (String × String)) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.program outcome)) => .lists (("name", name) :: outcomeFields outcome)
      | heard => K.named name heard }

@[expose]
def Client.unlistedEndings {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.program _)) => .answer .missing
      | heard => K.named name heard }

@[expose]
def Client.unseenEndings {V : Type} (K : Client.Policy V) (L : Display.Listings)
    (S : Display.Statuses) (outcomeFields : Session.Outcome → List (String × String)) :
    Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.program outcome)) =>
        .lists
          (L.rowFields name
            (("state", "resumable") ::
              ("status", S.name (L.rowStatus (.ended outcome.status.toNat)).state) ::
              ("attention",
                S.attentionName (L.rowStatus (.ended outcome.status.toNat)).attention) ::
              outcomeFields outcome))
      | heard => K.named name heard }

@[expose]
def Client.listsDiscarded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.saved signal)) =>
        .lists [("name", name), ("saved", toString signal.toNat)]
      | heard => K.named name heard }

@[expose]
def Client.listsDismissed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some .dismissed) => .lists [("name", name)]
      | heard => K.named name heard }

@[expose]
def Client.heldMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .held => .answer .missing
      | heard => K.named name heard }

@[expose]
def Client.editsListed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .listed row => .lists (row.filter (·.1 != "attention"))
      | heard => K.named name heard }

@[expose]
def Client.savedOutlivesSave {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kept := fun record checkpoint final pane =>
      match record.bind Session.Record.decode with
      | some (.saved signal) => .save (some signal)
      | _ => K.kept record checkpoint final pane }

@[expose]
def Client.unseenAsSave {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kept := fun record checkpoint final pane =>
      match K.kept record checkpoint final pane with
      | .unseen _ => .save none
      | kept => kept }

@[expose]
def Client.finalUnread {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kept := fun record checkpoint _ pane => K.kept record checkpoint false pane }

@[expose]
def Client.keepsSaveRecord {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .save _ => .screen
      | kept => K.discard kept }

@[expose]
def Client.dismissesUnseen {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .unseen _ => .save
      | kept => K.discard kept }

@[expose]
def Client.dismissesScreen {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .screen _ => .save
      | kept => K.discard kept }

@[expose]
def Client.keepsEnding {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .ending _ => .nothing
      | kept => K.discard kept }

@[expose]
def Client.keepsPane {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .pane => .nothing
      | kept => K.discard kept }

@[expose]
def Client.dismissesNothing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .nothing _ => .ending
      | kept => K.discard kept }

@[expose]
def Client.waitsOnDismissed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .recorded (some .dismissed) => .again none
      | heard => K.wait deadline heldSince now heard }

end Linger.App

namespace Linger.App

@[expose]
def Cli.noSelector (C : Cli) : Cli := { C with route := fun args => .session args }

@[expose]
def Cli.crossed (C : Cli) : Cli := { C with plan := Api.Request.crossed }

@[expose]
def Cli.timesOut (C : Cli) : Cli := { C with answer := fun _ => .timedOut }

@[expose]
def Cli.bare (C : Cli) : Cli := { C with render := fun said => said.text ++ "\n" }

@[expose]
def Cli.raw (C : Cli) : Cli :=
  { C with
    render := fun said => (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n" }

@[expose]
def Cli.aliased (C : Cli) : Cli :=
  { C with lookup := fun word => Commands.aliased.find? fun command => command.word == word }

@[expose]
def Cli.hardcoded (C : Cli) (versionNumber : String) : Cli :=
  { C with
    versionLine :=
      "linger " ++ versionNumber ++ " build " ++ toString (241 : Nat) ++ " serve " ++
        Serve.protocolVersion }

@[expose]
def Cli.attachByName (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      (C.parse argv).orElse fun _ => some (.attach false (argv.headD "") (argv.drop 1)) }

@[expose]
def Cli.hidden (C : Cli) : Cli :=
  { C with
    table := C.table.dropLast, helpLines := C.table.dropLast.map C.helpLine }

@[expose]
def Cli.staleHelp (C : Cli) : Cli := { C with helpLines := C.helpLines.dropLast }

@[expose]
def Cli.argless (C : Cli) : Cli :=
  { C with
    lookup := fun word =>
      (C.lookup word).map fun command =>
        { command with
          options := [], operands := "" } }

@[expose]
def Cli.indented (C : Cli) : Cli :=
  { C with
    helpLine := fun command => "  " ++ C.helpLine command
    helpLines := C.helpLines.map ("  " ++ ·) }

@[expose]
def Cli.bareHelp (C : Cli) : Cli :=
  { C with
    helpLine := fun command => command.word ++ " "
    helpLines := C.table.map fun command => command.word ++ " " }

@[expose]
def Cli.summaryless (C : Cli) : Cli :=
  { C with
    table := C.table.map Commands.Command.wordOnly
    lookup := fun word => (C.lookup word).map Commands.Command.wordOnly
    helpLines := (C.table.map Commands.Command.wordOnly).map C.helpLine }

@[expose]
def Cli.bareUsage (C : Cli) : Cli :=
  { C with usageLine := fun command => "usage: linger " ++ command.word }

@[expose]
def Cli.uncomplaining (C : Cli) : Cli := { C with complaint := fun _ _ => none }

@[expose]
def Cli.refusesOneWord (C : Cli) : Cli :=
  { C with parse := fun argv => if argv.length ≤ 1 then none else C.parse argv }

@[expose]
def Cli.dashless (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      (C.parse argv).orElse fun _ =>
        match argv with
        | ["kill", target] => some (.kill target)
        | _ => none }

@[expose]
def Cli.padded (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      (C.parse argv).orElse fun _ =>
        match argv with
        | ["resize", target, cols, rows] =>
          match cols.toNat?, rows.toNat? with
          | some cols, some rows =>
            if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
              some (.resize target cols rows)
            else none
          | _, _ => none
        | _ => none }

@[expose]
def Cli.unended (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      if argv.getD 1 "" = "--" ∧ (argv.getD 2 "").startsWith "-" = false then none
      else C.parse argv }

@[expose]
def Cli.repeats (C : Cli) : Cli :=
  { C with parse := fun argv => (C.parse argv).orElse fun _ => C.parse argv.eraseDups }

@[expose]
def Cli.historyIgnored (C : Cli) : Cli :=
  { C with
    plan := fun request =>
      match request with
      | .capture _ target => C.plan (.capture false target)
      | request => C.plan request }

@[expose]
def Cli.tableAsAttach (C : Cli) : Cli :=
  { C with
    plan := fun request =>
      match request with
      | .serveTable readOnly target => C.plan (.attach readOnly target [])
      | request => C.plan request }

@[expose]
def Cli.deadOption (C : Cli) : Cli :=
  { C with
    table :=
      C.table.map fun command =>
        if command.op = .kill then { command with options := command.options ++ ["--force"] }
        else command }

@[expose]
def Cli.undocumented (C : Cli) : Cli :=
  { C with
    table :=
      C.table.map fun command =>
        if command.op = .list then { command with options := command.options.erase "--resurrect" }
        else command }

@[expose]
def Cli.helpAsUsage (C : Cli) : Cli :=
  { C with top := fun args => if args = ["--help"] then .usage none else C.top args }

@[expose]
def Cli.unparsedHelp (C : Cli) : Cli :=
  { C with
    top := fun args =>
      match C.top args with
      | .usage _ => .help
      | top => top }

@[expose]
def Cli.exitsDropped (C : Cli) : Cli :=
  { C with helpFooter := C.helpFooter.take (C.helpFooter.length - (Os.Answer.listed.length + 3)) }

@[expose]
def Cli.glyphAdded (C : Cli) : Cli :=
  { C with
    helpFooter :=
      C.helpFooter.modify (C.helpFooter.length - (Os.Answer.listed.length + 4)) (· ++ " ?") }

@[expose]
def Cli.offBuild (C : Cli) : Cli := { C with build := C.build + 1 }

@[expose]
def Cli.doneAnyway (C : Cli) : Cli := { C with answer := Serve.doneAnyway }

@[expose]
def Cli.namedTwice (C : Cli) : Cli :=
  { C with
    fields :=
      C.fields.map fun f =>
        if f.key = "description" then
          { f with
            owner := .user .rename, role := "what the user calls the session" }
        else f }

@[expose]
def Cli.unlisted (C : Cli) : Cli := { C with fields := C.fields.filter (·.key != "status") }

@[expose]
def Cli.detachOwnsClients (C : Cli) : Cli :=
  { C with
    fields :=
      C.fields.map fun f => if f.key = "clients" then { f with owner := .user .detach } else f }

@[expose]
def Cli.listedTwice (C : Cli) : Cli :=
  { C with fields := C.fields ++ C.fields.filter (·.key == "pid") }

@[expose]
def Cli.humanPid (C : Cli) : Cli :=
  { C with fields := C.fields.map fun f => if f.key = "pid" then { f with kind := .human } else f }

@[expose]
def Cli.machineStatus (C : Cli) : Cli :=
  { C with
    fields := C.fields.map fun f => if f.key = "status" then { f with kind := .machine } else f }

@[expose]
def Cli.noOwners (C : Cli) : Cli :=
  { C with
    fields :=
      C.fields.map fun f =>
        { f with
          owner := .linger, role := "" } }

@[expose]
def Cli.zero (C : Cli) : Cli := { C with code := fun _ => 0 }

@[expose]
def Cli.lumped (C : Cli) : Cli := { C with code := Os.Answer.lumped }

@[expose]
def Cli.firstFound (C : Cli) : Cli := { C with worse := fun a _ => a }

@[expose]
def Cli.lastFound (C : Cli) : Cli := { C with worse := fun _ b => b }

@[expose]
def Cli.programStatuses (C : Cli) : Cli := { C with ofCode := .program }

@[expose]
def Cli.signalStatuses (C : Cli) : Cli :=
  { C with
    ofCode := fun status =>
      if 128 < status ∧ status < 256 then .stopped (status - 128).toUInt8
      else Os.Answer.ofCode status }

@[expose]
def Cli.uncaughtRefused (C : Cli) : Cli := { C with uncaught := .notDone }

@[expose]
def Cli.threadRefused (C : Cli) : Cli := { C with noThread := .refused }

@[expose]
def Cli.threadLate (C : Cli) : Cli := { C with noThread := .late }

end Linger.App
