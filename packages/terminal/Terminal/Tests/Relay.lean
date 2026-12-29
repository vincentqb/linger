module

import all Terminal.CoreSpec

namespace Terminal.Vt.Tests

def newestRunsOn : List (Row × End) :=
  [(#[{ base := 'a' }, { width := 0 }], .soft), (#[{ base := 'b' }, {}, {}], .hard)]

theorem relay_then_judge_differs :
    Ref.glyphLines (Ref.loadedEnds ((Ref.runs newestRunsOn).flatMap (Ref.relaidRun 2))) ≠
      Ref.glyphLines (Ref.loadedEnds newestRunsOn) := by
  decide +kernel

end Terminal.Vt.Tests
