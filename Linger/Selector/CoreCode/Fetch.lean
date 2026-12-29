module

public import Linger.Selector.CoreSpec

public section

namespace Linger.Selector.Picker

def fetch (due : Bool) : Event → Bool
  | .key .refresh => true
  | .key _ => due
  | .list => false

end Linger.Selector.Picker
