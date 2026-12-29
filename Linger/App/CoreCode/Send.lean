module

public import Linger.App.CoreSpec.Commands

public section

namespace Linger.App.Send

def decide (total : Nat) : Heard → Api.Found
  | .typed count => if total ≤ count then .done else if count = 0 then .missing else .refused
  | .cut => .unknown
  | .refused _ => .refused
  | .gone => .missing

end Linger.App.Send
