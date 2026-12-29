module

public import Linger.App.CoreSpec.Commands

public section

namespace Linger.App.Entry

def route (args : List String) : Route :=
  match args with
  | [] => .session ["--help"]
  | ["attach"] | ["attach", "--"] => .selector false
  | ["attach", "--read-only"] | ["attach", "--read-only", "--"] => .selector true
  | _ => .session args

end Linger.App.Entry
