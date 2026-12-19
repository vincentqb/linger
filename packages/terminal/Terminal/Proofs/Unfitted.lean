module

import all Terminal.CoreSpec
import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Vt

/-! # A padded end the door loads soft

A record that a fit keeping its ends as written (`Ref.unfitted`) does not show laid out. -/

namespace Terminal.Vt.Relays

/-- A record of a main screen four columns wide and two rows high, with no history: row 0, `abc `,
ends padded before row 1, `ef  `, which begins with a glyph of one column. -/
def paddedBeforeNarrow : Vt.Vt :=
  { Vt.Vt.init 4 2 with
    grid :=
      #[#[{ base := 'a' }, { base := 'b' }, { base := 'c' }, {}],
        #[{ base := 'e' }, { base := 'f' }, {}, {}]],
    ends := #[.padded, .hard] }

/-- A fit that keeps a record's ends as written (`Ref.unfitted`) does not show `paddedBeforeNarrow`
laid out (`Ref.FitShows`). -/
theorem not_fitShows_unfitted :
    ¬Vt.Ref.FitShows Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd
        Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick (Vt.Ref.unfitted paddedBeforeNarrow)
        paddedBeforeNarrow := by
  intro h
  obtain ⟨-, -, -, hrow, -⟩ := h
  exact absurd (hrow 0 (by decide +kernel)) (by decide +kernel)

end Terminal.Vt.Relays
