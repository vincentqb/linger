module

public import Linger.App.CoreSpec
public import ExactJSON.Derive
meta import ExactJSON.Derive

@[expose] public section

/-! # Linger.App.Serve — the codecs of `serve`'s typed values

Every typed value `serve` writes or reads, a method's params, a result, an update and who a party
is, is written and read by the codecs ExactJSON derives (`derive_json`): an object of its members
by increasing key, each of its type, an optional member left out when absent. Reading sees only
the members a type defines (`FromValue.view`), so `exactly` holds a request's params to what
writing writes: a member a type does not define, a member of another type and `null` for one left
out are refused. A session's record is ExactJSON's dictionary of fields, and an id and a colour
have codecs of their own (`Linger.App.CoreSpec`). That each codec is lawful and writes the object
`Linger.App.CoreSpec` states of its type is proved in `Linger.App.Proofs.Codec`. -/

namespace Linger.App.Serve

open ExactJSON

derive_json ToValue, FromValue for NoParams, Named, Listed, Attaching, Starting, Sending, Renaming,
  Capturing, Resizing, Subscription, Keys, Sized, Info, Initialize, Style, Numbered, Scrolled,
  Cursor, Shows, Result, Changed, ScreenChanged, HistoryChanged, Output, Abilities, Server, Welcome

/-- **A value read exactly as a type writes it**: what the type's codec reads of it, when writing
that writes the value back; none otherwise, as for a member the type does not see. -/
def exactly {α : Type} [ToValue α] [FromValue α] (value : Value) : Option α :=
  match fromValue? value with
  | .ok a => if toValue a == value then some a else none
  | .error _ => none

end Linger.App.Serve
