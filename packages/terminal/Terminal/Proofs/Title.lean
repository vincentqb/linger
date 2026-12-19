module

public import Terminal.CoreCode.Title
public import Terminal.CoreCode.Render
import all Terminal.CoreCode.Title
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Parser
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen

/-! Safe title emission is a terminal contract, independent of how an
application composes its title. Parser observations stay with the VT. -/

namespace Terminal.Title

open Terminal.Vt (Parser)
open Terminal.Render

/-- A title payload never exceeds `maxChars` characters. -/
public theorem payload_bound (title : String) : (payload title).length ≤ maxChars := by
  simp only [payload, List.length_map, List.length_take]
  omega

/-- A bounded composition keeps every part through payload encoding. -/
public theorem payload_append (left right : String) (h : left.length + right.length ≤ maxChars) :
    payload (left ++ right) = payload left ++ payload right := by
  have hl : left.toList.length ≤ maxChars := by
    rw [String.length_toList]; omega
  have hr : right.toList.length ≤ maxChars := by
    rw [String.length_toList]; omega
  have hb : (left.toList ++ right.toList).length ≤ maxChars := by
    simpa only [List.length_append, String.length_toList] using h
  simp only [payload, String.toList_append, List.take_of_length_le hb, List.take_of_length_le hl,
    List.take_of_length_le hr, List.map_append]

/-- Every payload character is printable: no C0, DEL or C1 control survives. -/
public theorem payload_safe (title : String) (c : Char) (h : c ∈ payload title) :
    0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0) := by
  simp only [payload, List.mem_map] at h
  obtain ⟨x, _, rfl⟩ := h
  exact textChar_safe x

/-- The payload itself cannot introduce an ESC or BEL to escape the title. -/
public theorem ansi_payload_safe (title : String) (b : UInt8) (h : b ∈ utf8s (payload title)) :
    b ≥ 0x20 ∧ b ≠ 0x7F := utf8s_no_ctl _ b h

/-- The title fits the VT's OSC bound, including its two-byte command prefix. -/
public theorem ansi_payload_bound (title : String) : 2 + (utf8s (payload title)).length ≤ 2048 := by
  have := utf8s_length_le (payload title)
  have := payload_bound title
  simp only [maxChars] at *
  omega

theorem ansi_ends (title : String) : Ends (ansi title) := by
  simpa only [ansi, escB, List.append_assoc, List.cons_append, List.nil_append] using
    ends_osc (payload title)

/-- An observer away from a boundary gets no title update. -/
public theorem update_waits (v : Parser) (title : String) (h : v.atBoundary = false) :
    update v title = [] := by simp [update, h]

/-- At a boundary the update is the complete title sequence. -/
public theorem update_complete (v : Parser) (title : String) (h : v.atBoundary = true) :
    update v title = ansi title := by simp [update, h]

/-- An update emits a complete title exactly when the observer permits it. -/
public theorem update_nonempty_iff (v : Parser) (title : String) :
    update v title ≠ [] ↔ v.atBoundary = true := by
  cases hb : v.atBoundary <;> simp [update, hb, ansi]

/-- Any actual title write requires both parser and character completion. -/
theorem update_requires_boundary (v : Parser) (title : String) (h : update v title ≠ []) :
    v.pstate = .ground ∧ v.u8need = 0 :=
  (Terminal.Vt.Parser.atBoundary_iff v).mp ((update_nonempty_iff v title).mp h)

/-- **The title is the one the specification states**: OSC 2 of the title's first `maxChars`
characters, each scrubbed, ended by BEL. -/
public theorem ansi_stated (title : String) : ansi title = (Write.title (shown title)).bytes := by
  simp only [ansi, payload, Write.bytes, shown, cap, maxChars, utf8s, List.flatMap_map,
    List.cons_append, List.nil_append, safeChar_scrub, utf8_eq_utf8EncodeChar, textChar_eq_scrub]

/-- **An update writes the title at a boundary of the output it follows, and nothing elsewhere.** -/
public theorem update_stated (v : Parser) (title : String) :
    update v title = if v.atBoundary then (Write.title (shown title)).bytes else [] := by
  rw [update, ansi_stated]

end Terminal.Title
