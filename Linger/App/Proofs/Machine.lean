module

import Linger.App.CoreCode.Serve

/-! # `serve`'s connection

Each field of `serve`'s connection, `Linger.App.Serve.impl`, is the function of its name, and its
clock's interval is `Patience.noticeMs`, by which simp and the proofs of the headlines that state it
read the bundle.
-/

namespace Linger.App.Serve

/-- The connection's states are `State`'s. -/
theorem impl_State : impl.State = State := rfl

/-- The connection starts as `State.init`. -/
@[simp]
theorem impl_init : impl.init = State.init := rfl

/-- The connection's handshake stands where `State.phase` says. -/
@[simp]
theorem impl_phase : impl.phase = State.phase := rfl

/-- The connection's subscription is the one `State.subscription` gives. -/
@[simp]
theorem impl_subscription : impl.subscription = State.subscription := rfl

/-- The records the connection last told its subscriber are those `State.told` gives. -/
@[simp]
theorem impl_told : impl.told = State.told := rfl

/-- The latest records the connection holds are those `State.latest` gives. -/
@[simp]
theorem impl_latest : impl.latest = State.latest := rfl

/-- The watches the connection holds are those `State.watching` gives. -/
@[simp]
theorem impl_watching : impl.watching = State.watching := rfl

/-- The name the connection's client gave is the one `State.client` gives. -/
@[simp]
theorem impl_client : impl.client = State.client := rfl

/-- The connection steps as `step` steps. -/
@[simp]
theorem impl_step : impl.step = step := rfl

/-- The connection's turns are those `State.turns` gives. -/
@[simp]
theorem impl_turns : impl.turns = State.turns := rfl

/-- The tickets the connection's lines wait on are those `State.lines` gives. -/
@[simp]
theorem impl_lines : impl.lines = State.lines := rfl

/-- The listings the connection's subscriptions wait on are those `State.listings` gives. -/
@[simp]
theorem impl_listings : impl.listings = State.listings := rfl

/-- The connection's clock ticks once it wrote nothing for `Patience.noticeMs`. -/
@[simp]
theorem impl_noticeMs : impl.noticeMs = Patience.noticeMs := rfl

end Linger.App.Serve
