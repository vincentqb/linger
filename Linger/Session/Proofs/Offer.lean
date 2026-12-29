module

import all Linger.Session.CoreCode.Offer
import Terminal.CoreCode.Ops
public import Linger.Session.CoreSpec.Offer

/-! # Proofs for the command a resume offers

That sh, bash, zsh and fish read the line of a program's words as those words (`words_line`), and so
that a save holds what the spec says (`holds_holds`), and that it is never far behind what runs
(`offer_known`). -/

namespace Linger.Session.Offer

/-- What a word's quoted text reads as within single quotes: its characters after those before. -/
theorem wordsFrom_escape (word before rest : List Char) :
    wordsFrom (some before) .quoted (word.flatMap escape ++ rest) =
      wordsFrom (some (before ++ word)) .quoted rest := by
  induction word generalizing before with
  | nil => simp
  | cons c word ih =>
    by_cases h : c = '\'' ∨ c = '\\'
    · have step :
        wordsFrom (some before) .quoted (escape c ++ (word.flatMap escape ++ rest)) =
          wordsFrom (some (before ++ [c])) .quoted (word.flatMap escape ++ rest) := by
        rcases h with rfl | rfl <;> simp [escape, wordsFrom]
      simp only [List.flatMap_cons, List.append_assoc]
      rw [step, ih]
      simp
    · have hq : ¬c = '\'' := fun e => h (.inl e)
      have hb : ¬c = '\\' := fun e => h (.inr e)
      simp only [List.flatMap_cons, List.append_assoc, escape, h, ite_false]
      simp only [List.cons_append, List.nil_append, wordsFrom, hq, hb, ite_false, Option.getD_some]
      rw [ih]
      simp

/-- A plain character is no blank, no quote and no backslash. -/
theorem plain_ne {begun : List Char} {c : Char} (h : plain begun c = true) :
    ¬c = ' ' ∧ ¬c = '\'' ∧ ¬c = '\\' := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [plain, bare] at h

/-- What a word of plain characters reads as after the first ones: its characters after those. -/
theorem wordsFrom_plain (word : List Char) (first : Char) (before rest : List Char)
    (h : word.all (plain (first :: before)) = true) :
    wordsFrom (some (first :: before)) .open (word ++ rest) =
      wordsFrom (some (first :: before ++ word)) .open rest := by
  induction word generalizing before with
  | nil => simp
  | cons c word ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hs, hq, hb⟩ := plain_ne h.1
    simp only [List.cons_append, wordsFrom, hs, hq, hb, h.1, ite_false, ite_true, Option.getD_some]
    rw [ih (before ++ [c]) h.2]
    simp

/-- A quoted word reads as the word, whatever follows it. -/
theorem wordsFrom_quote (word rest : List Char) :
    wordsFrom none .open (quote word ++ rest) = wordsFrom (some word) .open rest := by
  unfold quote
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨c, word, rfl⟩ := List.exists_cons_of_ne_nil h.1
    have hall := h.2
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hs, hq, hb⟩ := plain_ne hall.1
    have first : plain [] c = true := by
      have := hall.1
      by_cases e : c = '='
      · subst e
        simp only [plain, List.head?_cons] at this
        exact absurd this (by decide)
      · simpa [plain, e] using this
    have step := wordsFrom_plain word c [] rest hall.2
    simp only [List.cons_append, List.nil_append] at step
    rw [← step]
    simp [wordsFrom, hs, hq, hb, first]
  · have step := wordsFrom_escape word [] ('\'' :: rest)
    simp only [List.nil_append] at step
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    have blank : ¬('\'' : Char) = ' ' := by decide
    simp only [wordsFrom, blank, ite_true, ite_false, Option.getD_none]
    rw [step]
    simp [wordsFrom]

/-- The line of words reads as those words, of one or more. -/
theorem wordsFrom_line (ws : List (List Char)) (some' : ws ≠ []) :
    wordsFrom none .open ([' '].intercalate (ws.map quote)) = some ws := by
  induction ws with
  | nil => exact absurd rfl some'
  | cons w ws ih =>
    cases ws with
    | nil =>
      have step := wordsFrom_quote w []
      simp only [List.append_nil] at step
      simp [List.intercalate, step, wordsFrom]
    | cons w' ws =>
      have rest := ih (by simp)
      have split :
        [' '].intercalate ((w :: w' :: ws).map quote) =
          quote w ++ ' ' :: [' '].intercalate ((w' :: ws).map quote) := by
        simp [List.intercalate]
      rw [split, wordsFrom_quote, wordsFrom, rest]
      simp

/-- **sh, bash, zsh and fish read the line of a program's words as those words.** -/
theorem words_line (ws : List String) (some' : ws ≠ []) : words (line ws) = some ws := by
  unfold words line
  have read := wordsFrom_line (ws.map String.toList) (by simpa using some')
  simp only [List.map_map] at read
  rw [String.toList_ofList]
  simp only [Function.comp_def] at read
  rw [read]
  simp

/-- A quoted word holds nothing but printable characters when the word does. -/
theorem all_quote {word : List Char} (h : word.all Input.printing = true) :
    (quote word).all Input.printing = true := by
  unfold quote
  split
  · exact h
  · simp only [List.cons_append, List.all_cons, List.all_append, List.all_nil, Bool.and_true,
      Bool.and_eq_true]
    refine ⟨by decide, ?_, by decide⟩
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨d, hd, hc⟩ := List.mem_flatMap.mp hc
    have printable := List.all_eq_true.mp h d hd
    unfold escape at hc
    split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact printable
      · decide
    · simp only [List.mem_singleton] at hc
      exact hc ▸ printable

/-- A quoted word holds a character. -/
theorem quote_ne_nil (word : List Char) : quote word ≠ [] := by
  unfold quote
  split
  · rename_i h
    intro e
    simp [e] at h
  · simp

/-- The line of a program's whole words can be typed. -/
theorem typeable_line {ws : List String} (h : whole ws = true) : typeable (line ws) = true := by
  simp only [whole, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨first, chars⟩, -⟩ := h
  have quoted : ∀ q ∈ ws.map (fun w => quote w.toList), q.all Input.printing = true := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    refine all_quote ?_
    have all := List.all_eq_true.mp chars w hw
    rw [List.all_eq_true] at all ⊢
    intro c hc
    have both := all c hc
    simp only [Bool.and_eq_true] at both
    exact both.1
  have allOf :
    ∀ (qs : List (List Char)),
      (∀ q ∈ qs, q.all Input.printing = true) →
        ([' '].intercalate qs).all Input.printing = true := by
    intro qs
    induction qs with
    | nil =>
      intro _; rfl
    | cons q qs ih =>
      intro all
      cases qs with
      | nil => simpa [List.intercalate] using all q (by simp)
      | cons q'
        qs =>
        have split :
          [' '].intercalate (q :: q' :: qs) = q ++ ' ' :: [' '].intercalate (q' :: qs) := by
          simp [List.intercalate]
        rw [split]
        simp only [List.all_append, List.all_cons, Bool.and_eq_true]
        exact ⟨all q (by simp), by decide, ih fun p hp => all p (by simp [hp])⟩
  unfold typeable line
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · cases ws with
    | nil => simp at first
    | cons w
      ws =>
      have ne : [' '].intercalate ((w :: ws).map fun w => quote w.toList) ≠ [] := by
        obtain ⟨c, q, hq⟩ := List.exists_cons_of_ne_nil (quote_ne_nil w.toList)
        cases ws <;> simp [List.intercalate, hq]
      simp only [Bool.not_eq_true']
      rw [Bool.eq_false_iff]
      intro empty
      rw [String.isEmpty_iff] at empty
      exact ne (by simpa using congrArg String.toList empty)
  · rw [String.toList_ofList]
    exact allOf _ quoted

/-- A program's whole words are one or more. -/
theorem ne_nil_of_whole {ws : List String} (h : whole ws = true) : ws ≠ [] := by
  rintro rfl
  simp [whole] at h

/-- **A save holds the line the spec says**, at every terminal and whatever the daemon knows. -/
theorem holds_holds (v : Terminal.Vt.Vt) (s : Seen) : Holds Terminal.ops v s (holds v s) := by
  unfold Holds holds
  split
  · rfl
  · cases (goes s).or s.command with
    | none => rfl
    | some ws =>
      by_cases h : whole ws = true
      · simp only [h, ite_true]
        exact ⟨_, rfl, typeable_line h, words_line ws (ne_nil_of_whole h)⟩
      · simp [h]

/-- **A save is never far behind what runs in its session**, as the spec says. -/
theorem offer_known : Known offer := by
  refine ⟨fun wrote looked since => ?_, fun saved ran none' => ?_⟩
  · refine ⟨min (wrote + quietMs) (looked + busyMs), ?_, Nat.min_le_left .., Nat.min_le_right ..⟩
    show looks wrote looked = _
    simp [looks, Nat.not_le.mpr since]
  · simpa [offer, saves] using none'

/-- The files of `claudeFiles` are this agent's. -/
theorem claudeFiles_agent : claudeFiles.agent = claude := rfl

/-- The files of `kiroFiles` are this agent's. -/
theorem kiroFiles_agent : kiroFiles.agent = kiro := rfl

end Linger.Session.Offer

namespace Linger.Session

/-- The bundle's field is this definition: `offer.holds`. -/
theorem offer_holds : offer.holds = Offer.holds := rfl

/-- The bundle's field is this definition: `offer.looks`. -/
theorem offer_looks : offer.looks = Offer.looks := rfl

/-- The bundle's field is this definition: `offer.saves`. -/
theorem offer_saves : offer.saves = Offer.saves := rfl

end Linger.Session
