module

public import Linger.App.CoreSpec.Commands

public section

namespace Linger.App.Kill

def decide : Heard → Next
  | .free | .newer | .ended => .answer .done
  | .asked | .held => .again

def discard : Kept → Discard
  | .save _ => .save
  | .unseen _ | .screen _ => .screen
  | .ending _ => .ending
  | .pane => .pane
  | .nothing _ => .nothing

end Linger.App.Kill
