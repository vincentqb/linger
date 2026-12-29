module

public import Linger.App.CoreSpec.Serve
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.Serve
import Input.CoreCode.Encode

public section

namespace Linger.App.Serve

def Here.of {V : Type} (K : Client.Policy V) : Here where
  becomes modes size
    | .type bytes => [.typed bytes]
    | .keys events =>
      [.typed
          (events.flatMap fun e =>
            Input.encode (Session.keyModes modes) (Session.Hears.onScreen size e))]
    | .size cols rows => [.sized cols rows, .asked]
  answers name total heard :=
    if K.send total heard = .done then .ok (result .done {})
    else .error { code := -32803, message := String.intercalate "\n" (K.sendSays name total heard) }

def here : Here := Here.of client

end Linger.App.Serve
