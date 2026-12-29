module

import Linger.Selector.CoreCode.Fetch
meta import Linger.Selector.CoreCode.Fetch

namespace Linger.Selector.Tests.Fetch

open Linger.Selector.Picker

def listings (events : List Event) : List Bool :=
  (events.foldl
      (fun (due, out) event =>
        match event with
        | .list => (fetch due .list, out ++ [due])
        | other => (fetch due other, out))
      (true, [])).2

#guard listings [.list, .list, .list] == [true, false, false]

#guard listings [.list, .list, .key .refresh, .list, .list] == [true, false, true, false]

#guard
  listings [.key (.text 'a'), .list, .key .down, .key .accept, .key .cancel, .list] == [true, false]

#guard
  listings [.list, .key .refresh, .key .refresh, .key .refresh, .list, .list] == [true, true, false]

#guard listings [.key .refresh, .list, .list] == [true, false]

#guard
  due fetch [] && !due fetch [.list] && due fetch [.list, .key .refresh] &&
    !due fetch [.list, .key .refresh, .list]

end Linger.Selector.Tests.Fetch
