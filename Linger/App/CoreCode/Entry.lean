module

public import Linger.App.CoreSpec.Commands

public section

namespace Linger.App.Entry

/-- Bare invocation explains the CLI; named commands choose their executor: `attach` with no
operand, after `--` or not, opens the selector, read-only on request, and every other command line
reaches the session CLI with its exact words (`route_eq`). -/
def route (args : List String) : Route :=
  match args with
  | [] => .session ["--help"]
  | ["attach"] | ["attach", "--"] => .selector false
  | ["attach", "--read-only"] | ["attach", "--read-only", "--"] => .selector true
  | _ => .session args

end Linger.App.Entry
