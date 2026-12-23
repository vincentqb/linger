module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Serve
import Linger.Target.CoreCode.Remote
import Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Machine

/-! # A remote wait finds a lost link

`dead_links_found` states how long linger waits for a host's `serve` to write something while it
awaits the host's answer to a call: `Patience.remoteWaitMs` exactly of `session/wait` on a host of
`Remote.noticeBuild` or a later build, longer than a connection's silence before its notice and the
longest a live link holds a line together, and what linger says of a host that wrote nothing that
long (`DeadLinksFound`). It is proved of linger's own. -/

namespace Linger.App.Serve

/-- **A remote wait finds a lost link, and never cuts a live one** (`DeadLinksFound`). -/
theorem dead_links_found_holds : DeadLinksFound impl remote Linger.Target.impl := by
  rw [DeadLinksFound, remote_deadMs, remote_deadSays, impl_noticeMs]
  exact
    ⟨Remote.deadMs_iff, fun messages method ms dead => by
      rw [((Remote.deadMs_iff messages method ms).mp dead).2.1]
      decide, Remote.dead_eq⟩

end Linger.App.Serve
