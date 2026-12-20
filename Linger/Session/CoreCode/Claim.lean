module

public import Linger.Session.CoreSpec.Names

public section

/-! # Linger.Session.Claim — whether a process may act as a session's owner, and its lock files

A daemon, or an offline reader, takes the session's socket lock and then its checkpoint lock,
and acts as the session's owner only when `enters` lets it: when it holds both.
`Linger.Session.Shell.Paths` asks it before every such action. `Claim.Reachable` in
`Linger/Session/CoreSpec/Names.lean` models processes doing so in any order, and the headline
`one_owner` shows that a name then has one owner. A process that finds a lock held does what
`move` says, from who holds it, which the headline `patient` shows is `Claim.moveOf`: it waits for
an offline reader until its deadline, and never for a daemon. -/

namespace Linger.Session.Claim

/-- Whether a process that holds the session's socket lock (`socket`) and its checkpoint lock
(`checkpoint`) may act as its owner: only when it holds both. -/
def enters (socket checkpoint : Bool) : Bool := socket && checkpoint

/-- What a process does about a session's lock, from who holds it, `none` when its attempt took
it, and whether the deadline of the read that waits for it has passed: it acts on a lock it took,
gives a lock a daemon holds up at once, since the daemon holds it for its life, and tries a lock
another process holds again until the deadline, then gives it up. -/
def move : Option Holder → Bool → Move
  | none, _ => .proceed
  | some .daemon, _ => .live
  | some .transient, expired => if expired then .live else .wait

end Linger.Session.Claim

namespace Linger.Session.Locks

/-- What a process that held `name`'s locks leaves of its lock files as it lets them go: it
deletes them, holding them, when no socket, checkpoint or end record names the name, and keeps
every other lock file (`locks_named`). -/
def release (records : Linger.Session.Records) (name : String) : Linger.Session.Records :=
  { records with locks := records.locks.filter fun held => held != name || records.holds held }

end Linger.Session.Locks
