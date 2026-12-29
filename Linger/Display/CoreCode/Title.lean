module

import Linger.Target.CoreSpec
import Linger.Display.CoreSpec
import Terminal.CoreCode.Cut

public section

namespace Linger.Display.Title

def compose (session application summary : String) (capacity : Nat) : String :=
  let session := Linger.Target.Name.shown session
  let suffix := if summary.isEmpty then "" else " · " ++ summary
  let application :=
    String.ofList
      (Terminal.Cut.glyphs (fun _ => 1) (capacity - session.length - suffix.length - 3)
        (application.toList.map Linger.Display.drawnChar))
  session ++ (if application.isEmpty then "" else " · " ++ application) ++ suffix

end Linger.Display.Title
