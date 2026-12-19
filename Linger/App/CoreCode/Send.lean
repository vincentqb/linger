module

public import Linger.App.CoreSpec.Commands

public section

/-! # Linger.App.Send — what `send` answers from what it heard

`send` asks the session's daemon its wire level, on one connection, and writes nothing until the
daemon said that it speaks this linger's; then it writes its frames, and an `info` request after
them, and answers from what it hears (`decide`): that it delivered them, once the daemon answered
each `info` with `done`, which it writes only once it stepped every frame before it, having told of
every frame it dropped; that it did not, when the daemon told it of a drop, or it knows that not all
it was to send was sent; that it was late when the daemon answered nothing in time, so that nothing
was sent; that it could not find out when it wrote what the daemon did not confirm; and that no
session holds the name when no daemon answers for it, or its daemon says that its session ended. -/

namespace Linger.App.Send

/-- What `send` answers once it heard `heard`: done when its daemon confirmed all it wrote and told
it that it dropped none; not done when the daemon told it of a drop, or `send` knows that not all it
was to send was sent; late when the daemon answered nothing in time, so that `send` sent nothing;
that it could not find out when it wrote what the daemon did not confirm, with no drop told; and
`missing` when no daemon answers for the session, or its daemon says that its session ended, one
meaning for both. A `done` with no drop told means that none was dropped only from a daemon of this
linger's wire level, which tells every drop before its `done`: `send` asks the level, and refuses
every other, before it writes (`Heard`). -/
def decide : Heard → Api.Found
  | .confirmed dropped => if dropped = 0 then .done else .refused
  | .unanswered => .late
  | .cut _ _ => .refused
  | .unconfirmed dropped _ => if dropped = 0 then .unknown else .refused
  | .gone | .ended => .missing

end Linger.App.Send
