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

namespace Linger.App

theorem Named.ending_row (name : String) (o : Session.Outcome) (status attention : String) :
    Display.listing.rowFields name
        (("status", status) :: ("attention", attention) :: Session.impl.outcomeFields o) =
      ("name", name) ::
        ("status", status) :: ("attention", attention) :: Session.impl.outcomeFields o := by
  simp only [Display.listing_rowFields, Display.Listing.rowFields_eq, Session.impl_outcomeFields]
  cases o <;> simp [Session.outcomeFields]

theorem named_as_listed_holds :
    NamedAsListed client Display.listing Display.status Session.impl.outcomeFields := by
  simp only [NamedAsListed, client_named, Display.listing_rowFields, Display.listing_rowStatus,
    Display.status_name, Display.status_attentionName, Session.impl_outcomeFields]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Linger.App
