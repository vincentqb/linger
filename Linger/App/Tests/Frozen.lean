module

import Linger.App.CoreSpec.Frozen
import Linger.Display.CoreCode.Listing
import ExactJSON.Solution.Read
meta import Linger.App.CoreSpec.Frozen
meta import Linger.Display.CoreCode.Listing
meta import ExactJSON.Solution.Read

/-! Fixtures of the lines older hosts' `serve` wrote (`Linger.App.Serve.Frozen`): ExactJSON reads
each text, at most `Listing.depth` deep, as exactly its value, and each update of an attach holds
in base64 the bytes it carries. -/

namespace Linger.App.Tests.Frozen

open Linger.App.Serve.Frozen

/-- Whether ExactJSON reads `text`, at most `Listing.depth` deep, as exactly `value`. -/
def readsAs (text : String) (value : ExactJSON.Value) : Bool :=
  match (ExactJSON.Value.reader Linger.Display.Listing.depth).run text.toUTF8 with
  | .ok read => read == value
  | .error _ => false

-- each host's welcome, as it wrote it
#guard readsAs welcome243Text welcome243

#guard readsAs welcome245Text welcome245

#guard readsAs welcome257Text welcome257

-- the listing of no record each wrote
#guard readsAs listedText listed

-- 243's refusal, whose data is an object, and 245's and 257's, whose data is text
#guard readsAs refused243Text refused243

#guard readsAs refused245Text refused245

-- each host's update of an attach, and of 257 its update of a table
#guard readsAs output243Text output243

#guard readsAs output245Text output245

#guard readsAs output257Text output257

#guard readsAs changed257Text changed257

-- a text is not read as another's value
#guard !readsAs welcome243Text welcome245

#guard !readsAs refused243Text refused245

end Linger.App.Tests.Frozen
