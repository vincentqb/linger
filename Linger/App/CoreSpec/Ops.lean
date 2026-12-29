module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Session
public import Linger.Selector.CoreSpec.Ops
public import Terminal.CoreSpec.Ops

public section

namespace Linger.App.Serve

@[expose, reducible]
def SubscriptionsExact.of {V Q : Type} (T : Terminal.Ops V) (M : Machine) (J : Json) (C : Cli)
    (Sc : Screener V) (R : RemoteClient) (P : Table.Peer.Machine) (S : Session.Machine V Q) :
    Prop :=
  SubscriptionsExact (Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable) T.screenText
    T.rowCount T.getRow T.cursorPos T.getModes T.windowTitle T.textChar T.rowText M J C Sc R
    T.colCount T.utf8s T.trim P S.endingFields

@[expose, reducible]
def Table.Told.of {V : Type} (T : Terminal.Ops V) (Sc : Screener V) (M : Machine) (key : Id)
    (evs : List Event) (states : List V) (told : List (List (Option Terminal.Mediation.Clip))) :
    Prop :=
  Table.Told (Terminal.Vt.Live T.init T.feed T.resize T.quiesce T.Decodable) T.feed T.resize
    T.quiesce Sc.grid Sc.history Sc.clips M.watching M.step key none M.init evs states told

@[expose, reducible]
def Table.Sent.of {V : Type} (T : Terminal.Ops V) (Sc : Screener V) (M : Machine) (key : Id)
    (evs : List Event) (states : List V) (told : List (List (Option Terminal.Mediation.Clip))) :
    Prop :=
  Table.Sent T.scrollback T.pushes T.takes T.erases Sc.runs M.watching M.step key none {} [] [] []
    M.init evs states told

@[expose, reducible]
def Resumes.of {V : Type} (T : Terminal.Ops V) (Sc : Screener V) : Prop :=
  Resumes T.feed T.scrollback Sc

end Linger.App.Serve

namespace Linger.App

@[expose, reducible]
def ViewsStable.on {U V Plan : Type} (T : Terminal.Ops U) (Sel : Selector.Machine)
    (M : Session.Machine V Plan) (L : Display.Listings) : Prop :=
  ViewsStable.of Sel (Selector.Picker.Ready T) T.feed T.getRow T.colCount T.rowCount M L

end Linger.App
