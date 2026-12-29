module

public import Linger.App.CoreSpec.Serve
public import ExactJSON.Derive

@[expose] public section

namespace Linger.App.Serve

open ExactJSON

instance : ToValue Id := ⟨ExactJSON.RPC.RequestId.value⟩

instance : FromValue Id where
  fromValue? value :=
    match ExactJSON.RPC.RequestId.of? value with
    | some id => .ok id
    | none => .error "expected a string, a number or null (an id)"

derive_json ToValue, FromValue for NoParams, Named, Listed, Attaching, Tabling, Starting, Sending,
  Renaming, Capturing, Resizing, Subscription, Keys, Stroke, Strokes, Sized, Info, Initialize,
  Style, Numbered, Scrolled, Cursor, Shows, Result, Changed, ScreenChanged, HistoryChanged, Output,
  Abilities, Server, Welcome, Method, Table.Peer.Control

def Method.refusal : Value → String → String
  | .table (.cons method _ params .nil), e => (Params.callWhy Method.params method params).getD e
  | _, e => e

@[instance_reducible]
def Method.reader : FromValue Method where
  fromValue? w := ((inferInstance : FromValue Method).fromValue? w).mapError (Method.refusal w)
  view := FromValue.view (α := Method)

def Table.Peer.Control.refusal : Value → String → String
  | .table (.cons method _ params .nil), e =>
    (Params.callWhy Table.Peer.Control.params method params).getD e
  | _, e => e

@[instance_reducible]
def Table.Peer.Control.reader : FromValue Table.Peer.Control where
  fromValue? w :=
    ((inferInstance : FromValue Table.Peer.Control).fromValue? w).mapError
      (Table.Peer.Control.refusal w)
  view := FromValue.view (α := Table.Peer.Control)

end Linger.App.Serve
