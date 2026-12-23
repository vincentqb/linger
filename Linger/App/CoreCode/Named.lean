module

public import Linger.App.CoreSpec.Commands
import Linger.Display.CoreCode.Listing
import Linger.Session.CoreCode.Record

public section

/-! # Linger.App.Named — what `ls NAME` lists of a local name

`ls NAME` lists a name the listing of every session lists as that listing does, and a session whose
program ended and of which no checkpoint is kept, which that listing does not list, by the row of
its ending; of any other name it lists none (`decide`), as the headline `named_as_listed` states. -/

namespace Linger.App.Named

/-- What `ls NAME` does with the local name `name`, having found `heard`: a name the listing of
every session lists, it lists by that row; a session whose program ended and of which no checkpoint
is kept, by the row of its ending, its name, the status of such a row
(`Display.Listing.Row.recorded`) and how its program ended (`Session.outcomeFields`); a name that
leads to no session or that no session took, and one whose end record says that a signal to its
daemon saved a session whose checkpoint is gone or that a kill discarded what it kept, it finds
`missing`; and a name another process held throughout, `refused`. -/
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
