module

import Linger.Target.CoreCode.Remote
meta import Linger.Target.CoreCode.Remote

namespace Linger.Target.Remote.Tests

example : parseTarget "work@me@dev-a" == some { name := "work", host := some "me@dev-a" } := by
  native_decide

example : parseTarget "work" == some { name := "work", host := none } := by native_decide

example :
    ["", "work@", "-a b", "   ", "bad\x01name", "work@bad\x1bhost"].all
      (fun s => (parseTarget s).isNone) := by
  native_decide

example :
    (match checkHosts ["gpu2", "gpu3"] with
      | .ok l => l == ["gpu2", "gpu3"]
      | .error _ => false) =
      true := by
  native_decide

example :
    (match checkHosts ["bad\x1b", "gpu2", "gpu3", "gpu3", "gpu2", "gpu3"] with
      | .error e => e == "remote host 'gpu2' listed more than once"
      | .ok _ => false) =
      true := by
  native_decide

example :
    (match checkHosts ["ev\x1b[31mil", "ev\x1b[31mil"] with
      | .error e => e == "remote host 'ev[31mil' listed more than once"
      | .ok _ => false) =
      true := by
  native_decide

example :
    (match checkHosts ([] : List String) with
      | .ok l => l.isEmpty
      | .error _ => false) =
      true := by
  native_decide

example :
    (match checkHosts ["ok", "ev\x1b[31mil"] with
      | .ok _ => false
      | .error _ => true) =
      true := by
  native_decide

example :
    (match checkHosts ["ta\tb"] with
      | .ok _ => false
      | .error _ => true) =
      true := by
  native_decide

example :
    (match checkHosts ["de\x7fl"] with
      | .ok _ => false
      | .error _ => true) =
      true := by
  native_decide

example :
    (match checkHosts ["bad\u009bhost"] with
        | .ok _ => false
        | .error e => !e.contains '\u009b') =
        true ∧
      (parseTarget "work@bad\u009bhost").isNone = true := by
  native_decide

example :
    (match checkHosts ["user@gpu2.example.com", "root@10.0.0.1"] with
      | .ok l => l.length == 2
      | .error _ => false) =
      true := by
  native_decide

example :
    (match checkHosts ["ev\x1b[31mil"] with
      | .ok _ => false
      | .error e => !(e.toList.any (fun c => c.toNat == 0x1B))) =
      true := by
  native_decide

example :
    (match
        config
          ["# hosts", "", "dev", "  box\tdocker exec -i box  ", "pod kubectl exec -i pod --",
            "far\r", "old ssh -T old | mosh old", "   # indented comment"] with
      | .ok entries =>
        entries ==
          [("dev", ssh "dev"), ("box", { command := ["docker", "exec", "-i", "box"] }),
            ("pod", { command := ["kubectl", "exec", "-i", "pod", "--"] }), ("far", ssh "far"),
            ("old", { command := ["ssh", "-T", "old", "|", "mosh", "old"] })]
      | .error _ => false) =
      true := by
  native_decide

example :
    ((match config ["dev", "far ssh\x1b[31m far"] with
        | .ok _ => false
        | .error e => e.startsWith "remote host 'far'" && !e.toList.contains '\x1b') &&
        (match config ["far", "far ssh -T -- far"] with
        | .ok _ => false
        | .error e => e == "remote host 'far' listed more than once")) =
      true := by
  native_decide

example :
    (transportFor [("box", { command := ["q"] })] "box" == { command := ["q"] } &&
        transportFor [("box", { command := ["q"] })] "dev" == ssh "dev") =
      true := by
  native_decide

example :
    (argv (ssh "dev") == ["ssh", "-T", "--", "dev", "linger", "serve"] &&
        argv { command := ["docker", "exec", "-i", "box"] } ==
          ["docker", "exec", "-i", "box", "linger", "serve"]) =
      true := by
  native_decide

end Linger.Target.Remote.Tests
