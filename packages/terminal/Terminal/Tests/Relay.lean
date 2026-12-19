module

import all Terminal.CoreSpec

/-! # The order of judging and relaying

Relaying rows before judging how they end reads other lines than judging first, as `Ref.relay`
does. -/

namespace Terminal.Vt.Tests

/-- The history's newest row, two columns wide and not laid out (`Ref.laid`), ending soft before a
screen row three columns wide. -/
def newestRunsOn : List (Row × End) :=
  [(#[{ base := 'a' }, { width := 0 }], .soft), (#[{ base := 'b' }, {}, {}], .hard)]

/-- Relaying `newestRunsOn` and then judging its ends (`Ref.loadedEnds`) gives other glyph lines
than the judged text. -/
theorem relay_then_judge_differs :
    Ref.glyphLines (Ref.loadedEnds ((Ref.runs newestRunsOn).flatMap (Ref.relaidRun 2))) ≠
      Ref.glyphLines (Ref.loadedEnds newestRunsOn) := by
  decide +kernel

end Terminal.Vt.Tests
