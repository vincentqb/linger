module

public import Linger.App.CoreSpec.Commands

public section

namespace Linger.App.Handover

def plan (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if act.needsWire && (Daemon.ofInfo fields).hands && (Daemon.ofInfo fields).older b then .handOver
  else .keep

end Linger.App.Handover
