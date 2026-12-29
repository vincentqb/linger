module

public import Linger.App.CoreSpec.Commands
import Linger.Display.CoreCode.Listing
import Linger.Session.CoreCode.Record

public section

namespace Linger.App.Named

def decide (name : String) : Heard → Next
  | .listed row => .lists row
  | .recorded (some (.program outcome)) =>
    .lists
      (Linger.Display.Listing.rowFields name
        (Linger.Display.Listing.statusFields
            (Linger.Display.Listing.rowStatus (.recorded outcome.status.toNat)) ++
          Linger.Session.outcomeFields outcome))
  | .recorded _ => .answer .missing
  | .held => .answer .refused

end Linger.App.Named
