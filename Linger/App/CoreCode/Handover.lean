module

public import Linger.App.CoreSpec.Commands

public section

/-! # Linger.App.Handover — whether a command hands the session's daemon over to itself

Before a command that must speak the session's wire to its daemon (`Api.Act.needsWire`), an attach
in either mode, a rename, and a send to a session with no keyboard, the command's binary reads the
daemon's `info` answer, and hands the daemon over to itself, by the handoff `Wire.Msg.upgrade`
asks for, when the daemon writes a handoff format it reads and the daemon's binary is older than
its own (`upgrade_continues`): a daemon that names no build was started by an older linger. A daemon
of another wire that cannot hand its session over it refuses, and leaves as it is
(`Handover.Refusal.says`). A send that finds its session's keyboard asks the daemon nothing, and
`ls`, the chooser, `capture`, `detach`, `resize`, `wait` and `kill` never ask it for this. -/

namespace Linger.App.Handover

/-- What a request's transition `act`, by the binary of build `b`, does with the daemon whose
`info` answer gave `fields`: hand it over when the transition must speak the session's wire, the
daemon writes a handoff format this binary reads and the daemon's build is lower than `b` or not
reported, and keep it otherwise. -/
def plan (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if act.needsWire && (Daemon.ofInfo fields).hands && (Daemon.ofInfo fields).older b then .handOver
  else .keep

end Linger.App.Handover
