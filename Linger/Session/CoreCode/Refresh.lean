module

import Linger.Session.CoreCode.Sockets

public section

/-! # Linger.Session.Refresh — what a daemon keeps fresh where a cleaner may clean

A daemon keeps its sockets and its socket lock in the sockets directory, below XDG_RUNTIME_DIR or
`/tmp` unless LINGER_DIR names another, and its checkpoint and daemon locks in the state
directory's `.locks`. A cleaner of a shared directory takes what has aged there, and a name whose
lock file it took is a name a second process can lock, so a daemon refreshes those files' times in
its first poll round, as a new image's is after an upgrade, and then every hour, within the six
hours XDG_RUNTIME_DIR's cleaners leave a file, and its poll never sleeps past the next refresh
(`files_outlast_cleaners`). The daemon reads these through the process bundle
(`Linger.Session.process`). -/

namespace Linger.Session

/-- How long, in milliseconds, a daemon lets pass between refreshes of its files' times: an
hour. -/
def refreshMs : Nat := 3600000

/-- Whether a daemon refreshes its files' times in a poll round at `now`, in milliseconds of the
monotonic clock, given when it last did: in its first round, `none`, and then once `refreshMs` has
passed since the last. -/
def refreshDue (last : Option Nat) (now : Nat) : Bool := last.all (· + refreshMs ≤ now)

/-- The files whose times the daemon of the session with ID `id` refreshes: in the sockets
directory `sockets`, its socket, its keyboard, its notifications' socket and its socket lock, and in
the state directory `state`, its checkpoint lock and its daemon lock, as `Paths` names them. -/
def refreshed (sockets state id : String) : List String :=
  [sockets ++ "/" ++ id ++ socketSuffix, sockets ++ "/" ++ id ++ keysSuffix,
    sockets ++ "/" ++ id ++ notifySuffix, sockets ++ "/" ++ id ++ ".lock",
    state ++ "/.locks/" ++ id ++ ".lock", state ++ "/.locks/" ++ id ++ ".daemon"]

end Linger.Session
