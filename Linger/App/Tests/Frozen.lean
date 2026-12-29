module

import Linger.App.CoreSpec.Frozen
import Linger.Display.CoreCode.Listing
import ExactJSON.Solution.Read
meta import Linger.App.CoreSpec.Frozen
meta import Linger.Display.CoreCode.Listing
meta import ExactJSON.Solution.Read

namespace Linger.App.Tests.Frozen

open Linger.App.Serve.Frozen

def readsAs (text : String) (value : ExactJSON.Value) : Bool :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run text.toUTF8 with
  | .ok read => read == value
  | .error _ => false

#guard readsAs welcome619Text welcome619

#guard readsAs listed619Text listed619

#guard readsAs refused619Text refused619

#guard readsAs output619Text output619

#guard readsAs changed619Text changed619

#guard !readsAs listed619Text refused619

end Linger.App.Tests.Frozen
