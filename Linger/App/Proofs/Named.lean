module

import all Linger.App.CoreSpec
import all Linger.App.CoreCode.Named
import all Linger.Display.CoreCode.Listing
import all Linger.App.Proofs.Client
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Session.CoreCode
import all Linger.Session.CoreCode.Record
import Linger.Session.Proofs.Impl

/-! # What `ls NAME` shows

`ls NAME` of a name the listing of every session lists gives that row; of a name with no socket
and no checkpoint, whose end record says how its program ended, the row of that ending, its name,
the status and attention a listing reads of such a row and its program's ending; of one whose end
record says that a signal saved a session whose checkpoint is gone or that a kill discarded what it
kept, or says nothing, no row, `missing`; and of one another process held throughout, `refused`
(`App.NamedAsListed`). -/

namespace Linger.App

/-- The row of an ending a listing gives its name, its status and attention and how its program
ended, in that order: no field of a program's ending is named `name`. -/
theorem Named.ending_row (name : String) (o : Session.Outcome) (status attention : String) :
    Display.listing.rowFields name
        (("status", status) :: ("attention", attention) :: Session.impl.outcomeFields o) =
      ("name", name) ::
        ("status", status) :: ("attention", attention) :: Session.impl.outcomeFields o := by
  simp only [Display.listing_rowFields, Display.Listing.rowFields_eq, Session.impl_outcomeFields]
  cases o <;> simp [Session.outcomeFields]

/-- **`ls NAME` shows what the name holds, or how the last session to hold it ended**
(`named_as_listed`): linger's client lists a name the listing of every session lists by that row,
and a name whose end record alone says how its program ended by the row of that ending, read as a
listing reads such a row; it finds `missing` a name whose record says nothing, that a signal saved
a session whose checkpoint is gone or that a kill discarded what it kept, and `refused` one another
process held throughout. -/
theorem named_as_listed_holds :
    NamedAsListed client Display.listing Display.status Session.impl.outcomeFields := by
  simp only [NamedAsListed, client_named, Display.listing_rowFields, Display.listing_rowStatus,
    Display.status_name, Display.status_attentionName, Session.impl_outcomeFields]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Linger.App
