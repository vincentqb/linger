module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Serve
import Linger.Target.CoreCode.Remote
import Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Machine

namespace Linger.App.Serve

theorem dead_links_found_holds : DeadLinksFound impl remote Linger.Target.impl := by
  rw [DeadLinksFound, remote_deadMs, remote_deadSays, impl_noticeMs]
  refine ⟨fun _ => rfl, fun method ms dead => ?_, Remote.dead_eq⟩
  unfold Remote.deadMs at dead
  split at dead
  · cases dead
    decide
  · cases dead

end Linger.App.Serve
