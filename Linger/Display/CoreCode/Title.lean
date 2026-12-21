module

import Linger.Target.CoreSpec
import Linger.Display.CoreSpec
import Terminal.CoreCode.Cut

public section

/-! Session title composition. Sampling belongs to the runtime and safe OSC 2
emission belongs to the VT toolkit's `Terminal.Title`. -/

namespace Linger.Display.Title

/-- Shared display order: session, application title, then attention, where empty optional parts
contribute neither text nor a separator. Draw each bidirectional control of the application as
U+FFFD (`Display.drawnChar`), and clip it between glyphs (`Terminal.Cut.glyphs`) to the encoder's
budget after reserving the session and attention. -/
def compose (session application summary : String) (capacity : Nat) : String :=
  let session := Linger.Target.Name.shown session
  let suffix := if summary.isEmpty then "" else " · " ++ summary
  let application :=
    String.ofList
      (Terminal.Cut.glyphs (fun _ => 1) (capacity - session.length - suffix.length - 3)
        (application.toList.map Linger.Display.drawnChar))
  session ++ (if application.isEmpty then "" else " · " ++ application) ++ suffix

end Linger.Display.Title
