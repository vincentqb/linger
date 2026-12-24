module

public import Linger.App.CoreSpec.Serve
public import ExactJSON.Derive

@[expose] public section

/-! # Linger.App.Serve — the codecs of `serve`'s typed values

Every typed value `serve` writes or reads, a call, a method's params, a result, an update and who a
party is, is written and read by the codecs ExactJSON derives (`derive_json`): an object of its
members by increasing key, each of its type, an optional member left out when absent, and a call
the object of one member, its method, that holds its params. Reading sees only the members a type
defines (`FromValue.view`), so a member a type does not define is left out of what it reads. A
session's record is ExactJSON's dictionary of fields, a colour has a codec of its own
(`Linger.App.CoreSpec`), and an id is JSON-RPC's (`RPC.RequestId`), read as the string, number or
null it is. That each codec is lawful and writes the object `Linger.App.CoreSpec` states of its
type is proved in `Linger.App.Proofs.Codec`. A call `serve` refuses says why as `Method.params`
says (`Method.refusal`), and a control the peer refuses as `Table.Peer.Control.params` says, as
`Linger.App.Proofs.Params` proves. -/

namespace Linger.App.Serve

open ExactJSON

/-- An id is written as the value it is: a string, a number or null (`RPC.RequestId.value`). -/
instance : ToValue Id := ⟨ExactJSON.RPC.RequestId.value⟩

/-- An id is read as the string, number or null it is, and nothing else
(`RPC.RequestId.of?`). -/
instance : FromValue Id where
  fromValue? value :=
    match ExactJSON.RPC.RequestId.of? value with
    | some id => .ok id
    | none => .error "expected a string, a number or null (an id)"

derive_json ToValue, FromValue for NoParams, Named, Listed, Attaching, Tabling, Starting, Sending,
  Renaming, Capturing, Resizing, Subscription, Keys, Stroke, Strokes, Sized, Info, Initialize,
  Style, Numbered, Scrolled, Cursor, Shows, Result, Changed, ScreenChanged, HistoryChanged, Output,
  Abilities, Server, Welcome, Method, Table.Peer.Control

/-- **Why `serve` refuses a value that `Method`'s codec refuses**, given the codec's reason: what
`Method.params` says of a call of a method `serve` answers (`Params.callWhy`), and else the codec's
reason. -/
def Method.refusal : Value → String → String
  | .table (.cons method _ params .nil), e => (Params.callWhy Method.params method params).getD e
  | _, e => e

/-- **How `serve` reads a call**: `Method`'s codec, which reads the object of one member, a method
`serve` answers, as that method with the named arguments its params give, and refuses what it does
not read as the codec does, saying why as `Method.params` says (`Method.refusal`), which names a
member that holds an object by its key where the codec names the object's type. -/
@[instance_reducible]
def Method.reader : FromValue Method where
  fromValue? w := ((inferInstance : FromValue Method).fromValue? w).mapError (Method.refusal w)
  view := FromValue.view (α := Method)

/-- **Why serve-table's peer refuses a value that `Table.Peer.Control`'s codec refuses**, given the
codec's reason: what `Table.Peer.Control.params` says of a control serve-table 2 has
(`Params.callWhy`), and else the codec's reason. -/
def Table.Peer.Control.refusal : Value → String → String
  | .table (.cons method _ params .nil), e =>
    (Params.callWhy Table.Peer.Control.params method params).getD e
  | _, e => e

/-- **How serve-table's peer reads a control of the pane's**: `Table.Peer.Control`'s codec, which
reads the object of one member, a control serve-table 2 has, as that control with the named
arguments its params give, and refuses what it does not read as the codec does, saying why as
`Table.Peer.Control.params` says (`Table.Peer.Control.refusal`), as `serve` reads its calls
(`Method.reader`). -/
@[instance_reducible]
def Table.Peer.Control.reader : FromValue Table.Peer.Control where
  fromValue? w :=
    ((inferInstance : FromValue Table.Peer.Control).fromValue? w).mapError
      (Table.Peer.Control.refusal w)
  view := FromValue.view (α := Table.Peer.Control)

end Linger.App.Serve
