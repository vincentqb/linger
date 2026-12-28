module

public import Linger.App.CoreSpec.Serve
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Serve
import Input.CoreCode.Encode

public section

/-! # Linger.App.Serve.here — a control of a session of this host, one bundle

What a control of an attach or a table is to a session of this host, which `serve` hands it to
(`Effect.forward`), and what answers it (`Event.replied`), over a client's policy (`Here.of`) and of
linger's own (`here`): a control types as a person does, on the session's keyboard, and is answered
as the client's `send` is. -/

namespace Linger.App.Serve

/-- **What a control is to a session of this host**, over the policy `K` of the session's client:
its keys are typed as they are, its key events as the bytes a terminal of the session's modes and
size writes of them, by the input package's encoder, and its size is the terminal's, after which the
client asks to be told once the session took it. A control that typed is answered `done` when `send`
would be (`K.send`), and else fails, -32803, LSP's RequestFailed, in the words `send` says
(`K.sendSays`). -/
def Here.of {V : Type} (K : Client.Policy V) : Here where
  becomes modes size
    | .input bytes => [.typed bytes]
    | .keys keys =>
      [.typed
          (Session.Hears.keys
            (fun e => Input.encode (Session.keyModes modes) (Session.Hears.onScreen size e)) ""
            keys)]
    | .resize cols rows => [.sized cols rows, .asked]
    | _ => []
  answers name total heard :=
    if K.send total heard = .done then .ok (result .done {})
    else .error { code := -32803, message := String.intercalate "\n" (K.sendSays name total heard) }

/-- **What a control is to a session of this host**, of linger's client, as `serve` hands it one
(`controls_here`). -/
def here : Here := Here.of client

end Linger.App.Serve
