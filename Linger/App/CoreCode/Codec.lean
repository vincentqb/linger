module

public import Linger.App.CoreSpec
public import ExactJSON.Derive
meta import ExactJSON.Derive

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
type is proved in `Linger.App.Proofs.Codec`. -/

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
  Renaming, Capturing, Resizing, Subscription, Keys, Sized, Info, Initialize, Style, Numbered,
  Scrolled, Cursor, Shows, Result, Changed, ScreenChanged, HistoryChanged, Output, Abilities,
  Server, Welcome, Method, Table.Peer.Control

/-- **How `serve` reads a call**: `Method`'s codec, which reads the object of one member, a method
`serve` answers, as that method with the named arguments its params give. -/
@[instance_reducible]
def Method.reader : FromValue Method := inferInstance

/-- **How serve-table's peer reads a control of the pane's**: `Table.Peer.Control`'s codec, which
reads the object of one member, a control serve-table 1 has, as that control with the named
arguments its params give, as `serve` reads its calls (`Method.reader`). -/
@[instance_reducible]
def Table.Peer.Control.reader : FromValue Table.Peer.Control := inferInstance

end Linger.App.Serve
