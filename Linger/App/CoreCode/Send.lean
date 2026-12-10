module

public import Linger.App.CoreSpec.Commands

public section

/-! # Linger.App.Send — what `send` answers from what it heard

`send` writes its frames, and then an `info` request, on one connection to the session's daemon,
and answers from what it hears (`decide`): that it delivered them, once the daemon answers the
`info` with `done`, which it writes only once it stepped every frame before it; and otherwise that
it did not, saying why, as when nothing came within the reply budget, when what it wrote may or
may not have reached the session. -/

namespace Linger.App.Send

/-- What `send` answers once it heard `heard`: done when its daemon confirmed what it wrote, and
not done otherwise. -/
def decide : Heard → Api.Found
  | .confirmed => .done
  | .broken | .silent => .refused

end Linger.App.Send
