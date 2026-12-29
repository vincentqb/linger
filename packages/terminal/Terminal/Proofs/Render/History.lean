module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.Sticky

namespace Terminal.Render

open Terminal.Vt

theorem rowChars_scrubbed (row : Row) :
    ∀ c ∈ rowChars row, 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0) := by
  intro c hc
  obtain ⟨cell, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · simp at hc
  · rcases List.mem_cons.mp hc with rfl | h
    · exact textChar_safe cell.base
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
      exact textChar_safe m

theorem dropTrailingBlanks_subset (cs : List Char) : ∀ c ∈ dropTrailingBlanks cs, c ∈ cs := by
  intro c hc
  unfold dropTrailingBlanks at hc
  rw [List.mem_reverse] at hc
  exact List.mem_reverse.mp ((List.dropWhile_sublist _).mem hc)

theorem rowText_scrubbed (row : Row) : ∀ b ∈ rowText row, 0x20 ≤ b ∧ b ≠ 0x7F := utf8s_no_ctl _

theorem rowText_no_lf (row : Row) : ∀ b ∈ rowText row, b ≠ 0x0A := by
  intro b hb; have := rowText_scrubbed row b hb; grind

theorem rows_framing (rows : List Row) :
    ∀ b ∈ rows.flatMap (fun row => rowText row ++ [0x0A]), b = 0x0A ∨ (0x20 ≤ b ∧ b ≠ 0x7F) := by
  intro b hb
  obtain ⟨row, -, hmem⟩ := List.mem_flatMap.mp hb
  rcases List.mem_append.mp hmem with h | h
  · exact Or.inr (rowText_scrubbed row b h)
  · exact Or.inl (List.mem_singleton.mp h)

theorem rows_text (rows : List Row) :
    ∃ cs : List Char,
      rows.flatMap (fun row => rowText row ++ [0x0A]) = cs.flatMap utf8 ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  refine
    ⟨rows.flatMap fun row => (dropTrailingBlanks (rowChars row)).map safeChar ++ ['\n'], ?_, ?_⟩
  · simp only [rowText, utf8s_eq_flatMap, List.flatMap_assoc, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  · intro c hc
    obtain ⟨row, -, hmem⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      have hs := rowChars_scrubbed row d (dropTrailingBlanks_subset _ d hd)
      rw [safeChar_eq_self hs]
      exact Or.inr hs
    · exact Or.inl (List.mem_singleton.mp h)

theorem history_framing (v : Vt) : ∀ b ∈ history v, b = 0x0A ∨ (0x20 ≤ b ∧ b ≠ 0x7F) :=
  rows_framing _

theorem count_rows :
    ∀ (rows : List Row), (rows.flatMap (fun row => rowText row ++ [0x0A])).count 0x0A = rows.length
  | [] => rfl
  | row :: t => by
    rw [List.flatMap_cons, List.count_append, count_rows t, List.count_append,
      List.count_eq_zero.mpr (fun hmem => rowText_no_lf row 0x0A hmem rfl)]
    simp
    omega

theorem history_lines (v : Vt) :
    (history v).count 0x0A = (v.sb.toList ++ v.grid.toList).length := by
  unfold history
  exact count_rows _

theorem screenText_framing (v : Vt) : ∀ b ∈ screenText v, b = 0x0A ∨ (0x20 ≤ b ∧ b ≠ 0x7F) :=
  rows_framing _

theorem screenText_text (v : Vt) :
    ∃ cs : List Char,
      screenText v = cs.flatMap utf8 ∧
        ∀ c ∈ cs,
          c = '\n' ∨
            (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := rows_text _

theorem history_text (v : Vt) :
    ∃ cs : List Char,
      history v = cs.flatMap utf8 ∧
        ∀ c ∈ cs,
          c = '\n' ∨
            (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := rows_text _

theorem screenText_lines (v : Vt) : (screenText v).count 0x0A = v.grid.toList.length := by
  unfold screenText
  exact count_rows _

theorem linesLF_record (x rest : Bytes) (hx : ∀ b ∈ x, b ≠ 0x0A) :
    linesLF (x ++ 0x0A :: rest) = x :: linesLF rest := by
  induction x with
  | nil => simp [linesLF]
  | cons b x
    ih =>
    have hb : (b == 0x0A) = false := beq_eq_false_iff_ne.mpr (hx b (List.mem_cons_self ..))
    rw [List.cons_append, linesLF, ite_eq_right (by simp [hb]),
      ih (fun b' hb' => hx b' (List.mem_cons_of_mem _ hb'))]

theorem linesLF_rows (rows : List Row) :
    linesLF (rows.flatMap (fun row => rowText row ++ [0x0A])) = rows.map rowText := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.map_cons, List.append_assoc, List.singleton_append,
      linesLF_record _ _ (fun b hb => rowText_no_lf r b hb), ih]

theorem screenText_records (v : Vt) :
    linesLF (screenText v) = v.grid.toList.map rowText := linesLF_rows _

theorem rowText_rowLine (row : Row) :
    rowText row = (rowLine row).flatMap String.utf8EncodeChar := by
  have same : textChar = scrub := funext textChar_eq_scrub
  have scrubbed : ∀ c ∈ rowLine row, safeChar c = c := by
    intro c member
    unfold rowLine at member
    rw [List.mem_reverse] at member
    have kept := List.mem_reverse.mp ((List.dropWhile_sublist _).subset member)
    simp only [List.mem_flatMap] at kept
    obtain ⟨cell, -, shown⟩ := kept
    split at shown
    · simp at shown
    · simp only [List.mem_cons, List.mem_map] at shown
      rcases shown with base | ⟨mark, -, marked⟩
      · rw [base]; exact safeChar_scrub _
      · rw [← marked]; exact safeChar_scrub _
  unfold rowText dropTrailingBlanks rowChars
  rw [utf8s_eq_flatMap, same]
  have kept : (rowLine row).map safeChar = rowLine row := by
    conv =>
      rhs; rw [← List.map_id (rowLine row)]
    exact List.map_congr_left scrubbed
  change ((rowLine row).map safeChar).flatMap utf8 = _
  rw [kept]
  exact congrArg (List.flatMap · (rowLine row)) (funext utf8_eq_utf8EncodeChar)

theorem screenText_rowLines {v : Vt} (h : v.grid.size = v.rowCount) :
    screenText v =
      ((List.range v.rowCount).flatMap fun y => rowLine (v.getRow y) ++ ['\n']).flatMap
        String.utf8EncodeChar := by
  have rows : v.grid.toList = (List.range v.rowCount).map v.getRow := by
    apply List.ext_getElem
    · simp [h]
    · intro n inside _
      have below : n < v.grid.size := by simpa using inside
      simp [Vt.getRow, Array.getD, below]
  unfold screenText
  rw [rows, List.flatMap_map, List.flatMap_assoc]
  congr 1
  funext y
  rw [List.flatMap_append, ← rowText_rowLine]
  rfl

theorem history_rowLines {v : Vt} (h : v.grid.size = v.rowCount) :
    history v =
      ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
            rowLine row ++ ['\n']).flatMap
        String.utf8EncodeChar := by
  have rows : v.grid.toList = (List.range v.rowCount).map v.getRow := by
    apply List.ext_getElem
    · simp [h]
    · intro n inside _
      have below : n < v.grid.size := by simpa using inside
      simp [Vt.getRow, Array.getD, below]
  unfold history
  rw [rows, List.flatMap_assoc, show v.scrollback = v.sb.toList from rfl]
  congr 1
  funext row
  rw [List.flatMap_append, ← rowText_rowLine]
  rfl

theorem history_records (v : Vt) :
    linesLF (history v) = (v.sb.toList ++ v.grid.toList).map rowText := by
  unfold history
  exact linesLF_rows _

theorem history_screenText_suffix (v : Vt) :
    history v = v.sb.toList.flatMap (fun row => rowText row ++ [0x0A]) ++ screenText v := by
  unfold history screenText
  rw [List.flatMap_append]

theorem safeChar_of_emittable {c : Char} (h : Emittable c) : safeChar c = c := safeChar_eq_self h

theorem screenText_observed : screenText ((Vt.init 2 1).feed [0x41]) = [0x41, 0x0A] := by
  decide +kernel

end Terminal.Render
