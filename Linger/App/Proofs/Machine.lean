module

import Linger.App.CoreCode.Serve

namespace Linger.App.Serve

theorem impl_State : impl.State = State := rfl

@[simp]
theorem impl_init : impl.init = State.init := rfl

@[simp]
theorem impl_phase : impl.phase = State.phase := rfl

@[simp]
theorem impl_subscription : impl.subscription = State.subscription := rfl

@[simp]
theorem impl_told : impl.told = State.told := rfl

@[simp]
theorem impl_latest : impl.latest = State.latest := rfl

@[simp]
theorem impl_watching : impl.watching = State.watching := rfl

@[simp]
theorem impl_client : impl.client = State.client := rfl

@[simp]
theorem impl_step : impl.step = step := rfl

@[simp]
theorem impl_turns : impl.turns = State.turns := rfl

@[simp]
theorem impl_lines : impl.lines = State.lines := rfl

@[simp]
theorem impl_listings : impl.listings = State.listings := rfl

@[simp]
theorem impl_noticeMs : impl.noticeMs = Patience.noticeMs := rfl

end Linger.App.Serve
