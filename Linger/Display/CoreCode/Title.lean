module

import Linger.Target.CoreSpec
import Linger.Display.CoreSpec

public section

/-! Session title composition. Sampling belongs to the runtime and safe OSC 2
emission belongs to the VT toolkit's `Terminal.Title`. -/

namespace Linger.Display.Title

/-- Shared display order: session, application title, then attention.
Empty optional parts contribute neither text nor a separator. Clip the
application to the encoder's budget after reserving the session and attention, and draw each
bidirectional control it holds as U+FFFD (`Display.drawnChar`). -/
def compose (session application summary : String) (capacity : Nat) : String :=
  let session := Linger.Target.Name.shown session
  let suffix := if summary.isEmpty then "" else " · " ++ summary
  let application :=
    (application.take (capacity - session.length - suffix.length - 3)).copy.map
      Linger.Display.drawnChar
  session ++ (if application.isEmpty then "" else " · " ++ application) ++ suffix

end Linger.Display.Title
