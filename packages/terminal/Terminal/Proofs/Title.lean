module

public import Terminal.CoreCode.Title
public import Terminal.CoreCode.Render
import all Terminal.CoreCode.Title
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Parser
import all Terminal.Proofs.Render.Ends
import all Terminal.Proofs.Render.Pen
import all Terminal.Proofs.Cut

namespace Terminal.Title

open Terminal.Vt (Parser)
open Terminal.Render

public theorem payload_bound (title : String) : (payload title).length ≤ maxChars := by
  have h := Cut.glyphs_fits (fun _ => 1) maxChars (title.toList.map Render.textChar)
  rw [Cut.sum_ones] at h
  exact h

theorem payload_of_le {title : String} (h : title.length ≤ maxChars) :
    payload title = title.toList.map Render.textChar := by
  unfold payload
  apply Cut.glyphs_of_fits
  rw [Cut.sum_ones, List.length_map, String.length_toList]
  exact h

public theorem payload_append (left right : String) (h : left.length + right.length ≤ maxChars) :
    payload (left ++ right) = payload left ++ payload right := by
  rw [payload_of_le (title := left ++ right)
      (by
        rw [String.length_append]; exact h),
    payload_of_le (title := left) (by omega), payload_of_le (title := right) (by omega),
    String.toList_append, List.map_append]

public theorem payload_shown (title : String) : payload title = shown title := by
  unfold payload shown
  rw [show (Render.textChar : Char → Char) = Render.scrub from funext textChar_eq_scrub,
    Cut.glyphs_eq]
  rfl

public theorem payload_mem {title : String} {c : Char} (h : c ∈ payload title) :
    ∃ d ∈ title.toList, Render.textChar d = c := by
  unfold payload at h
  exact List.mem_map.mp ((Cut.glyphs_prefix _ _ _).subset h)

public theorem payload_safe (title : String) (c : Char) (h : c ∈ payload title) :
    0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0) := by
  obtain ⟨x, _, rfl⟩ := payload_mem h
  exact textChar_safe x

public theorem ansi_payload_safe (title : String) (b : UInt8) (h : b ∈ utf8s (payload title)) :
    b ≥ 0x20 ∧ b ≠ 0x7F := utf8s_no_ctl _ b h

public theorem ansi_payload_bound (title : String) : 2 + (utf8s (payload title)).length ≤ 2048 := by
  have := utf8s_length_le (payload title)
  have := payload_bound title
  simp only [maxChars] at *
  omega

theorem ansi_ends (title : String) : Ends (ansi title) := by
  simpa only [ansi, escB, List.append_assoc, List.cons_append, List.nil_append] using
    ends_osc (payload title)

public theorem update_waits (v : Parser) (title : String) (h : v.atBoundary = false) :
    update v title = [] := by simp [update, h]

public theorem update_complete (v : Parser) (title : String) (h : v.atBoundary = true) :
    update v title = ansi title := by simp [update, h]

public theorem update_nonempty_iff (v : Parser) (title : String) :
    update v title ≠ [] ↔ v.atBoundary = true := by
  cases hb : v.atBoundary <;> simp [update, hb, ansi]

theorem update_requires_boundary (v : Parser) (title : String) (h : update v title ≠ []) :
    v.pstate = .ground ∧ v.u8need = 0 :=
  (Terminal.Vt.Parser.atBoundary_iff v).mp ((update_nonempty_iff v title).mp h)

theorem utf8s_scrubbed {l : List Char} (h : ∀ c ∈ l, ∃ x, c = scrub x) :
    utf8s l = l.flatMap String.utf8EncodeChar := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨x, rfl⟩ := h c List.mem_cons_self
    simp only [utf8s, List.flatMap_cons] at ih ⊢
    rw [safeChar_scrub, utf8_eq_utf8EncodeChar, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

public theorem ansi_stated (title : String) : ansi title = (Write.title (shown title)).bytes := by
  have hs : ∀ c ∈ shown title, ∃ x, c = scrub x := fun c hc => by
    rw [← payload_shown] at hc
    obtain ⟨x, _, rfl⟩ := payload_mem hc
    exact ⟨x, textChar_eq_scrub x⟩
  rw [ansi, payload_shown, utf8s_scrubbed hs]
  rfl

public theorem update_stated (v : Parser) (title : String) :
    update v title = if v.atBoundary then (Write.title (shown title)).bytes else [] := by
  rw [update, ansi_stated]

end Terminal.Title
