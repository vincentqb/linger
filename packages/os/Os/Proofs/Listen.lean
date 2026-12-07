module

public import Os.CoreSpec
public import Os.CoreCode.Listen
import all Os.CoreCode.Listen

/-! # A report names exactly the endpoints of the sockets held -/

namespace Os.Listen

/-- **A report names an endpoint exactly when a row of a socket held has it**: no endpoint of a
socket the process does not hold, and every endpoint of one it does. -/
theorem mem_report (held : List Nat) (rows : List Row) (e : Endpoint) :
    e ∈ report held rows ↔ ∃ row ∈ rows, row.inode ∈ held ∧ row.endpoint = some e := by
  simp only [report, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨row, mem, found⟩
    split at found
    · exact ⟨row, mem, List.contains_iff_mem.mp ‹_›, found⟩
    · cases found
  · rintro ⟨row, mem, inHeld, found⟩
    exact ⟨row, mem, by simp [inHeld, found]⟩

end Os.Listen
