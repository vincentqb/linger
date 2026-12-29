module

import Linger.App.CoreSpec.Frozen
import Linger.Display.CoreCode.Listing
import ExactJSON.Solution.Read
meta import Linger.App.CoreSpec.Frozen
meta import Linger.Display.CoreCode.Listing
meta import ExactJSON.Solution.Read

/-! Fixtures of the lines an older host's `serve` wrote (`Linger.App.Serve.Frozen`): ExactJSON reads
each text, at most `Listing.depth` deep, as exactly its value. -/

namespace Linger.App.Tests.Frozen

open Linger.App.Serve.Frozen

/-- Whether ExactJSON reads `text`, at most `Listing.depth` deep, as exactly `value`. -/
def readsAs (text : String) (value : ExactJSON.Value) : Bool :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run text.toUTF8 with
  | .ok read => read == value
  | .error _ => false

-- the welcome, the listing of no record and the refusal of a call build 619 wrote
#guard readsAs welcome619Text welcome619

#guard readsAs listed619Text listed619

#guard readsAs refused619Text refused619

-- its update of an attach and of a table
#guard readsAs output619Text output619

#guard readsAs changed619Text changed619

-- a text is not read as another's value
#guard !readsAs listed619Text refused619

end Linger.App.Tests.Frozen
