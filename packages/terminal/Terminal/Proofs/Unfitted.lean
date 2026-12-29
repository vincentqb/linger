module

import all Terminal.CoreSpec
import Terminal.CoreSpec.Wrong
import all Terminal.CoreCode.Vt

namespace Terminal.Vt.Relays

def paddedBeforeNarrow : Vt.Vt :=
  { Vt.Vt.init 4 2 with
    grid :=
      #[#[{ base := 'a' }, { base := 'b' }, { base := 'c' }, {}],
        #[{ base := 'e' }, { base := 'f' }, {}, {}]],
    ends := #[.padded, .hard] }

theorem not_fitShows_unfitted :
    ¬Vt.Ref.FitShows Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd
        Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick (Vt.Ref.unfitted paddedBeforeNarrow)
        paddedBeforeNarrow := by
  intro h
  obtain ⟨-, -, -, hrow, -⟩ := h
  exact absurd (hrow 0 (by decide +kernel)) (by decide +kernel)

end Terminal.Vt.Relays
