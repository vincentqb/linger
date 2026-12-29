module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Owners

public section

namespace Linger.App

@[expose, reducible]
def AnswersTrue.of {V W Plan : Type} (store : Session.Checkpoint.Store V) (I : Import.Importer W)
    (K : Client.Policy V) (M : Session.Machine V Plan)
    (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  AnswersTrue store I K M.outcomeFields M.endingFields afterSave

@[expose, reducible]
def Bounded.of {V Plan : Type} (M : Session.Machine V Plan) (Q : Session.Process)
    (K : Client.Policy V) (I : Import.Importer V) : Prop :=
  Bounded M.boot M.load M.step M.own M.wake Q K I

@[expose, reducible]
def ResumeRestores.of {V Plan : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop) (renewed : V → V) (M : Session.Machine V Plan)
    (I : Import.Importer V) : Prop :=
  ResumeRestores K store init feed resize quiesce decodable renewed M.boot M.step M.bootVt M.screen
    M.own M.cwd I

@[expose, reducible]
def CrashCostsLastSave.of {V Plan : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V)
    (init : Nat → Nat → V) (feed : V → List UInt8 → V) (resize : V → Nat → Nat → V)
    (quiesce : V → V) (decodable : V → Prop) (M : Session.Machine V Plan)
    (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray) : Prop :=
  CrashCostsLastSave K store init feed resize quiesce decodable M.step M.boot M.screen M.own M.wake
    afterCrash

@[expose, reducible]
def FieldsFromOwners.of {V Plan : Type} (C : Cli) (M : Session.Machine V Plan)
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (windowTitle : V → String) (reportedFg seenFg : UInt32 → Option Session.Foreground)
    (reportedEcho setEcho : UInt32 → Option Bool)
    (received : Nat → List (List UInt8) → List (List UInt8)) : Prop :=
  FieldsFromOwners C M.boot M.load M.step M.own M.record M.metadata M.owned M.status M.screen M.scan
    M.peers M.client? mediate windowTitle reportedFg seenFg reportedEcho setEcho received

@[expose, reducible]
def WritesClean.of {V P Plan : Type} (L : Display.Listings) (J : Serve.Json)
    (M : Session.Machine V Plan) (Sel : Selector.Machine) (titleAnsi : String → List UInt8)
    (titleUpdate : P → String → List UInt8) (screenText history : V → List UInt8)
    (leaveFrom : Bool → Nat → List UInt8) : Prop :=
  WritesClean L J M.boot M.load M.step M.infoText Sel titleAnsi titleUpdate screenText history
    leaveFrom

@[expose, reducible]
def KillWaits.of {V Plan : Type} (M : Session.Machine V Plan) (P : Session.Process)
    (K : Client.Policy V) : Prop := KillWaits M.boot M.load M.step M.client? M.peers P K

@[expose, reducible]
def UpgradeContinues.of {V Plan : Type} (init : Nat → Nat → V) (feed : V → List UInt8 → V)
    (resize : V → Nat → Nat → V) (quiesce : V → V) (decodable : V → Prop)
    (M : Session.Machine V Plan) (P : Session.Process) (K : Client.Policy V)
    (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat) : Prop :=
  UpgradeContinues init feed resize quiesce decodable M.boot M.load M.step M.save P K exec

@[expose, reducible]
def SavedListed.of {V Plan : Type} (store : Session.Checkpoint.Store V)
    (M : Session.Machine V Plan) : Prop :=
  SavedListed store M.outcomeFields M.endingFields M.boot M.load M.step M.record M.metadata

@[expose, reducible]
def ViewsStable.of {T Row V Plan : Type} (Sel : Selector.Machine) (ready : T → Prop)
    (feed : T → List UInt8 → T) (getRow : T → Nat → Row) (colCount rowCount : T → Nat)
    (M : Session.Machine V Plan) (L : Display.Listings) : Prop :=
  ViewsStable Sel ready feed getRow colCount rowCount M.step M.status L

end Linger.App
