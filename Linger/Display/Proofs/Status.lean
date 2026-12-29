module

import all Linger.Display.CoreCode.Status
public import Linger.Display.CoreSpec

namespace Linger.Display.Status

theorem attentionOf_iff (o : Obs) (a : Attention) : attentionOf o = a ↔ a.Is o := by
  cases a <;> simp only [Attention.Is] <;> grind [attentionOf]

theorem stateOf_iff (o : Obs) (s : State) : stateOf o = s ↔ s.Is o := by
  cases s <;> simp only [State.Is] <;> grind (branches := 64) [stateOf]

theorem classify_iff (o : Obs) (s : Status) : classify o = s ↔ Is s o := by
  obtain ⟨a, st⟩ := s
  rw [Is, ← attentionOf_iff, ← stateOf_iff]
  simp [classify]

theorem cover (o : Obs) : ∃ s, Is s o := ⟨classify o, (classify_iff o _).mp rfl⟩

theorem disjoint (o : Obs) (s t : Status) (hs : Is s o) (ht : Is t o) : s = t :=
  ((classify_iff o s).mpr hs).symm.trans ((classify_iff o t).mpr ht)

theorem classify_sound (o : Obs) : Is (classify o) o := (classify_iff o _).mp rfl

theorem classify_running_asks (progress : Option Terminal.Mediation.Progress)
    (running unseen asks : Bool) :
    (classify { progress, running, unseen, asks }).attention = .asked ↔ asks = true := by
  cases asks <;> cases unseen <;> simp [classify, attentionOf]

theorem classify_unique (o : Obs) (s : Status) (h : Is s o) : classify o = s :=
  (classify_iff o s).mpr h

theorem attention_independent (o o' : Obs) (asks : o.asks = o'.asks)
    (unseen : o.unseen = o'.unseen) : (classify o).attention = (classify o').attention := by
  simp [classify, attentionOf, asks, unseen]

theorem state_independent (o o' : Obs) (known : o.known = o'.known)
    (daemonUp : o.daemonUp = o'.daemonUp) (exit : o.exit = o'.exit)
    (progress : o.progress = o'.progress) (running : o.running = o'.running) :
    (classify o).state = (classify o').state := by
  simp [classify, stateOf, known, daemonUp, exit, progress, running]

theorem reachable (a : Attention) (s : State) : ∃ o : Obs, classify o = ⟨a, s⟩ := by
  have ha : ∃ asks unseen, attentionOf { asks, unseen } = a := by
    cases a
    · exact ⟨true, false, rfl⟩
    · exact ⟨false, true, rfl⟩
    · exact ⟨false, false, rfl⟩
  obtain ⟨asks, unseen, ha⟩ := ha
  have hs :
    ∃ known daemonUp exit progress running,
      stateOf { known, daemonUp, exit, progress, running } = s := by
    cases s
    · exact ⟨false, true, none, none, false, rfl⟩
    · exact ⟨true, true, some 1, none, false, rfl⟩
    · exact ⟨true, true, some 0, none, false, rfl⟩
    · exact ⟨true, false, none, none, false, rfl⟩
    · exact ⟨true, true, none, some .error, false, rfl⟩
    · exact ⟨true, true, none, none, true, rfl⟩
    · exact ⟨true, true, none, some .paused, false, rfl⟩
    · exact ⟨true, true, none, none, false, rfl⟩
  obtain ⟨known, daemonUp, exit, progress, running, hs⟩ := hs
  refine ⟨{ known, daemonUp, exit, progress, running, unseen, asks }, ?_⟩
  simp only [classify, Status.mk.injEq]
  exact
    ⟨by
      rw [← ha]; rfl, by
      rw [← hs]; rfl⟩

theorem icon_injective (s t : State) (h : icon s = icon t) : s = t := by
  cases s <;> cases t <;> simp_all [icon]

theorem mark_injective (a b : Attention) (h : mark a = mark b) : a = b := by
  cases a <;> cases b <;> simp_all [mark]

theorem mark_ne_icon (a : Attention) (s : State) : mark a ≠ icon s := by
  cases a <;> cases s <;> decide

theorem legend_listed :
    legend =
      "Attention" :: [Attention.asked, .unread].map (fun a => legendLine (mark a) a.meaning) ++
        "State" :: State.listed.map fun st => legendLine (icon st) st.meaning := rfl

theorem counted_eq : counted = [.asked, .unread] := rfl

theorem legendLine_glyph {g g' : Char} {m m' : String} (h : legendLine g m = legendLine g' m') :
    g = g' := by
  have := congrArg String.toList h
  simp [legendLine, toString, Char.toString] at this
  exact this.1

theorem icon_conventional (x : State) (c : Char) (h : (x, c) ∈ State.conventional) :
    icon x = c := by
  simp only [State.conventional, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem name_clean (s : State) : ∀ c ∈ (name s).toList, c ≠ '\t' ∧ c ≠ '\n' := by
  cases s <;> simp [name]

theorem attentionName_clean (a : Attention) :
    ∀ c ∈ (attentionName a).toList, c ≠ '\t' ∧ c ≠ '\n' := by cases a <;> simp [attentionName]

theorem ofName_name (s : State) : ofName (name s) = s := by cases s <;> rfl

theorem ofAttentionName_attentionName (a : Attention) : ofAttentionName (attentionName a) = a := by
  cases a <;> rfl

theorem name_injective (s t : State) (h : name s = name t) : s = t := by
  simpa only [ofName_name] using congrArg ofName h

theorem style_palette (s : State) :
    Linger.Display.Status.style s ∈ [[36], [33], [32], [31], [2, 39]] := by cases s <;> decide

theorem attentionCounts_exact (attentions : List Attention) :
    Linger.Display.Status.attentionCounts attentions =
      (if attentions.count .asked = 0 then [] else [(.asked, attentions.count .asked)]) ++
        (if attentions.count .unread = 0 then [] else [(.unread, attentions.count .unread)]) := by
  simp only [attentionCounts, counted, List.filterMap_cons, List.filterMap_nil]
  split <;> split <;> simp_all

theorem attentionCounts_mem (attentions : List Attention) (a : Attention) (n : Nat) :
    (a, n) ∈ Linger.Display.Status.attentionCounts attentions ↔
      a ∈ counted ∧ n = attentions.count a ∧ n ≠ 0 := by
  simp only [attentionCounts, List.mem_filterMap]
  constructor
  · rintro ⟨st, hm, he⟩
    split at he
    · contradiction
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      exact ⟨hm, rfl, by simpa using ‹¬(attentions.count st == 0) = true›⟩
  · rintro ⟨hm, rfl, hn⟩
    exact ⟨a, hm, by simp [hn]⟩

theorem summary_exact (attentions : List Attention) :
    Linger.Display.Status.summary attentions =
      String.intercalate " "
        ((if attentions.count .asked = 0 then []
          else [(toString (attentions.count .asked)).push (mark .asked)]) ++
          (if attentions.count .unread = 0 then []
          else [(toString (attentions.count .unread)).push (mark .unread)])) := by
  rw [summary, attentionCounts_exact]
  split <;> split <;> simp_all

theorem summary_omits_zero (attentions : List Attention) (ha : attentions.count .asked = 0)
    (hu : attentions.count .unread = 0) : Linger.Display.Status.summary attentions = "" := by
  simp [summary_exact, ha, hu]

theorem summary_token_clean (attentions : List Attention) (a : Attention) (n : Nat)
    (h : (a, n) ∈ attentionCounts attentions) :
    ∀ c ∈ ((toString n).push (mark a)).toList, c.isDigit = true ∨ c ∈ ['⚑', '∙'] := by
  intro c hc
  simp only [String.toList_push, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · left
    rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  · right
    have hs := ((attentionCounts_mem attentions a n).mp h).1
    simp only [counted, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide

theorem summary_alphabet (attentions : List Attention) :
    ∀ c ∈ (Linger.Display.Status.summary attentions).toList,
      c.isDigit = true ∨ c ∈ [' ', '⚑', '∙'] := by
  have joinClean (strings : List String)
    (hs : ∀ text ∈ strings, ∀ c ∈ text.toList, c.isDigit = true ∨ c ∈ [' ', '⚑', '∙']) :
    ∀ c ∈ (String.intercalate " " strings).toList, c.isDigit = true ∨ c ∈ [' ', '⚑', '∙'] := by
    induction strings with
    | nil => simp
    | cons text rest ih =>
      cases rest with
      | nil => simpa using hs text (by simp)
      | cons next tail =>
        intro c hc
        simp only [String.intercalate_cons_cons, String.toList_append, List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · exact hs text (by simp) c hc
        · have space : (" " : String).toList = [' '] := by decide
          rw [space, List.mem_singleton] at hc
          subst c
          exact Or.inr (by simp)
        · exact ih (fun value hm => hs value (by simp [hm])) c hc
  apply joinClean
  intro text ht c hc
  obtain ⟨⟨a, n⟩, hm, rfl⟩ := List.mem_map.mp ht
  rcases summary_token_clean attentions a n hm c hc with hd | hi
  · exact Or.inl hd
  · exact Or.inr (by simp_all)

theorem summary_printable (attentions : List Attention) :
    ∀ c ∈ (Linger.Display.Status.summary attentions).toList,
      32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat) := by
  intro c hc
  rcases summary_alphabet attentions c hc with hd | hi
  · have := Char.isDigit_iff_toNat.mp hd
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at this
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide

theorem State.mem_listed (s : State) : s ∈ State.listed := by cases s <;> simp [State.listed]

theorem State.listed_nodup : State.listed.Nodup := by decide

theorem meaning_injective (s t : State) (h : s.meaning = t.meaning) : s = t := by
  cases s <;> cases t <;>
    first
    | rfl
    | exact absurd h (by decide)

theorem attention_counted (attentions : List Attention) (a : Attention) :
    (∃ n, (a, n) ∈ attentionCounts attentions) ↔ a ≠ .none ∧ attentions.count a ≠ 0 := by
  have hc : a ∈ counted ↔ a ≠ .none := by cases a <;> simp [counted]
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨hs, rfl, hn⟩ := (attentionCounts_mem attentions a n).mp h
    exact ⟨hc.mp hs, hn⟩
  · rintro ⟨hs, hn⟩
    exact ⟨_, (attentionCounts_mem attentions a _).mpr ⟨hc.mpr hs, rfl, hn⟩⟩

end Linger.Display.Status

namespace Linger.Display

@[simp]
theorem status_classify : status.classify = Status.classify := rfl

@[simp]
theorem status_mark : status.mark = Status.mark := rfl

@[simp]
theorem status_icon : status.icon = Status.icon := rfl

@[simp]
theorem status_legend : status.legend = Status.legend := rfl

@[simp]
theorem status_summary : status.summary = Status.summary := rfl

@[simp]
theorem status_attentionName : status.attentionName = Status.attentionName := rfl

@[simp]
theorem status_ofAttentionName : status.ofAttentionName = Status.ofAttentionName := rfl

@[simp]
theorem status_name : status.name = Status.name := rfl

@[simp]
theorem status_ofName : status.ofName = Status.ofName := rfl

end Linger.Display
