module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Replay
public import Terminal.CoreSpec.Wrong
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Joined
import all Terminal.Proofs.Render.Scrollback

/-! # A stream with its chunks respelled

A wrong step that respells each chunk of the replay's, within the budget, and leaves its plans
(`Replay.refit`), such as `Replay.releading` (`releading_refit`), `Replay.unpopping`
(`unpopping_refit`), `Replay.erasingWhole` (`erasingWhole_refit`), `Replay.clearingHistory`
(`clearingHistory_refit`), and those of its ED 3: `Replay.erasingOnAlt` (`erasingOnAlt_refit`),
`Replay.erasingTwice` (`erasingTwice_refit`), `Replay.unerasing` (`unerasing_refit`),
`Replay.doublingHistory` (`doublingHistory_refit`), `Replay.rewritingHistory`
(`rewritingHistory_refit`) and `Replay.scrollingFirst` (`scrollingFirst_refit`), streams from a
plan to its end (`emits_refit`). Its stream is its first chunks, which the kernel computes, then
the replay's from the plan they leave (`Emits.peel`, `planAfter_refit`), which is the plan's
remaining bytes when no chunk there is respelled (`refit_tail`): when they hold no pattern the
respelling looks for (`relead_fixed`, `unpopped_fixed`, `wholeErased_fixed`,
`historyCleared_fixed`, and no ED 3 for those of ED 3, `erase_fixed`). For a repaint of an empty
title, that is its first chunks up to the title's text, then its last stage (`refit_stream`), as
for a session with one line of history (`retained_plan`). -/

namespace Terminal.Replay

open Terminal.Vt

/-- `next`, with each chunk respelled by `f` when the respelling fits the budget. -/
def refit {P : Type} (f : Render.Bytes → Render.Bytes) (next : Nat → P → Option (Render.Bytes × P))
    (budget : Nat) (p : P) : Option (Render.Bytes × P) :=
  (next budget p).map fun r => (if (f r.1).length ≤ budget then f r.1 else r.1, r.2)

/-- A respelled stream ends where the replay's does: `refit` changes a chunk's bytes, within the
budget, and never the plan the step leaves. -/
theorem emits_refit (f : Render.Bytes → Render.Bytes) (budget : Nat) (positive : 0 < budget)
    (p : Plan) : ∃ bytes, Emits (refit f next) budget p bytes := by
  match h : next budget p with
  | none => exact ⟨[], .done (by simp [refit, h])⟩
  | some (bytes, q) =>
    obtain ⟨rest, hrest⟩ := emits_refit f budget positive q
    have hstep :
      refit f next budget p = some (if (f bytes).length ≤ budget then f bytes else bytes, q) := by
      simp [refit, h]
    refine ⟨_, .step hstep ?_ hrest⟩
    split
    · assumption
    · exact next_bounded h
termination_by work p
decreasing_by exact next_progress positive h

/-- The plan a stream reaches after its first `steps` steps, or the one it ends at before. -/
def planAfter {P : Type} (next : Nat → P → Option (Render.Bytes × P)) (budget : Nat) : Nat → P → P
  | 0, p => p
  | steps + 1, p =>
    match next budget p with
    | none => p
    | some (_, q) => planAfter next budget steps q

/-- A stream is its first chunks, then the stream of the plan they leave. -/
theorem Emits.peel {P : Type} {next : Nat → P → Option (Render.Bytes × P)} {budget : Nat}
    (steps : Nat) :
    ∀ {p : P} {bytes : Render.Bytes},
      Emits next budget p bytes →
        ∃ rest,
          bytes = firstChunks next budget steps p ++ rest ∧
            Emits next budget (planAfter next budget steps p) rest := by
  induction steps with
  | zero =>
    intro p bytes h; exact ⟨bytes, by simp [firstChunks], h⟩
  | succ steps ih =>
    intro p bytes h
    cases h with
    | done h => exact ⟨[], by simp [firstChunks, h], by simpa [planAfter, h] using Emits.done h⟩
    | step h _ more =>
      obtain ⟨rest, hb, hr⟩ := ih more
      exact ⟨rest, by simp [firstChunks, h, hb], by simpa [planAfter, h] using hr⟩

/-- Respelling leaves the plans. -/
theorem planAfter_refit {P : Type} (f : Render.Bytes → Render.Bytes)
    (next : Nat → P → Option (Render.Bytes × P)) (budget steps : Nat) (p : P) :
    planAfter (refit f next) budget steps p = planAfter next budget steps p := by
  induction steps generalizing p with
  | zero => rfl
  | succ steps ih =>
    simp only [planAfter, refit]
    cases next budget p with
    | none => rfl
    | some r => exact ih r.2

/-- From a plan whose remaining bytes hold no `pat`, a respelling that changes only bytes holding
`pat` streams the replay's bytes. -/
theorem refit_tail (f : Render.Bytes → Render.Bytes) (pat : Render.Bytes)
    (fixes : ∀ {c : Render.Bytes}, ¬pat <:+: c → f c = c) {budget : Nat} {p : Plan}
    {bytes : Render.Bytes} (h : Emits (refit f next) budget p bytes) :
    ¬pat <:+: remaining p → bytes = remaining p := by
  induction h with
  | @done p0 h =>
    intro _
    have hn : next budget p0 = none := by simpa [refit] using h
    rw [next_done hn]
  | @step p0 q0 chunk rest h _ _ ih =>
    intro hs
    simp only [refit] at h
    cases hn : next budget p0 with
    | none => simp [hn] at h
    | some r =>
      obtain ⟨c, q1⟩ := r
      simp only [hn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hc, hq⟩ := h
      subst hq
      have hf := next_faithful hn
      rw [hf] at hs ⊢
      have hfc : f c = c := fixes fun hi => hs (hi.trans (List.prefix_append c _).isInfix)
      have hrest : ¬pat <:+: remaining q1 := fun hi =>
        hs (hi.trans (List.suffix_append c _).isInfix)
      rw [← hc, hfc, ite_self, ih hrest]

/-- What a repaint writes after its title's text: `start`'s last stage. -/
def afterTitle (v : Vt) : Render.Bytes :=
  [0x07] ++ Render.modesAnsi v ++ Render.charsetAnsi v ++ Render.penSgr v.getPen ++
    Render.cursorAnsi v ++
    Render.cursorPendingAnsi v ++
    Render.syncEnd

/-- A plan left with an empty title's text and the last stage has the last stage left. -/
theorem remaining_untitled (title : String) (h : title = "") (bytes : Render.Bytes) :
    remaining { parts := [.text title.toSlice, .bytes bytes], pending := [] } = bytes := by
  subst h
  simp [remaining, partsBytes, partBytes, Render.utf8s]

/-- A respelled repaint of `v` with an empty title streams its first `steps` chunks, then its last
stage, when those steps reach its title's text and the last stage holds no `pat`. -/
theorem refit_stream (f : Render.Bytes → Render.Bytes) (pat : Render.Bytes)
    (fixes : ∀ {c : Render.Bytes}, ¬pat <:+: c → f c = c) (v : Vt) (steps : Nat)
    (hplan :
      planAfter next 4096 steps (start v) =
        { parts := [.text v.title.toSlice, .bytes (afterTitle v)], pending := [] })
    (htitle : v.title = "") (hsafe : ¬pat <:+: afterTitle v) {bytes : Render.Bytes}
    (emits : Emits (refit f next) 4096 (start v) bytes) :
    bytes = firstChunks (refit f next) 4096 steps (start v) ++ afterTitle v := by
  obtain ⟨rest, hb, hr⟩ := emits.peel steps
  rw [planAfter_refit, hplan] at hr
  have htail := remaining_untitled v.title htitle (afterTitle v)
  rw [hb,
    refit_tail f pat fixes hr
      (by
        rw [htail]; exact hsafe),
    htail]

/-- A wrong lead is a respelling of the chunk that begins with the lead (`Render.relead`). -/
theorem releading_refit (wrong : List Render.Write) :
    releading wrong next = refit (Render.relead wrong) next := rfl

/-- A chunk that holds no lead keeps its bytes under a wrong lead. -/
theorem relead_fixed (wrong : List Render.Write) {c : Render.Bytes}
    (h : ¬(Render.lead.flatMap Render.Write.bytes) <:+: c) : Render.relead wrong c = c := by
  unfold Render.relead
  rw [ite_eq_right fun hp => h (List.isPrefixOf_iff_prefix.mp hp).isInfix]

/-- A switch to the alternate screen without its pop is a respelling of each chunk
(`Render.unpopped`). -/
theorem unpopping_refit : unpopping next = refit Render.unpopped next := rfl

/-- Bytes that hold no switch to the alternate screen with its pop (`Render.switchPop`) keep their
bytes without the pop. -/
theorem unpopped_fixed :
    ∀ {bytes : Render.Bytes}, ¬Render.switchPop <:+: bytes → Render.unpopped bytes = bytes
  | [], _ => rfl
  | b :: rest, h => by
    have hp : Render.switchPop.isPrefixOf (b :: rest) = false := by
      cases hq : Render.switchPop.isPrefixOf (b :: rest)
      · rfl
      · exact absurd (List.isPrefixOf_iff_prefix.mp hq).isInfix h
    have hr : ¬Render.switchPop <:+: rest := fun hi =>
      h (hi.trans (List.suffix_cons b rest).isInfix)
    have ih := unpopped_fixed hr
    simp only [Render.unpopped] at ih ⊢
    simp only [Render.unpoppedFrom, hp, Bool.false_eq_true, ite_false, ih]

/-- A clean slate written as ED 2 is a respelling of each chunk (`Render.wholeErased`). -/
theorem erasingWhole_refit : erasingWhole next = refit Render.wholeErased next := rfl

/-- Bytes that hold no clean slate (`Render.slate`) keep their bytes when each slate is written as
ED 2. -/
theorem wholeErased_fixed :
    ∀ {bytes : Render.Bytes}, ¬Render.slate <:+: bytes → Render.wholeErased bytes = bytes
  | [], _ => rfl
  | b :: rest, h => by
    have hp : Render.slate.isPrefixOf (b :: rest) = false := by
      cases hq : Render.slate.isPrefixOf (b :: rest)
      · rfl
      · exact absurd (List.isPrefixOf_iff_prefix.mp hq).isInfix h
    have hr : ¬Render.slate <:+: rest := fun hi => h (hi.trans (List.suffix_cons b rest).isInfix)
    have ih := wholeErased_fixed hr
    simp only [Render.wholeErased] at ih ⊢
    simp only [Render.wholeFrom, hp, Bool.false_eq_true, ite_false, ih]

/-- ED 2 after a repaint's history is a respelling of each chunk (`Render.historyCleared`). -/
theorem clearingHistory_refit : clearingHistory next = refit Render.historyCleared next := rfl

theorem clearedFrom_fixed :
    ∀ {cr : Bool} {bytes : Render.Bytes},
      ¬Render.historyEnd <:+: bytes →
        (cr = true → ¬(0x0A :: Vt.Ref.csi [4] 0x6C) <+: bytes) → Render.clearedFrom cr bytes = bytes
  | _, [], _, _ => rfl
  | cr, b :: rest, h, hcr => by
    have hn : ¬(cr = true ∧ b = 0x0A ∧ (Vt.Ref.csi [4] 0x6C).isPrefixOf rest = true) := by
      rintro ⟨hc, hb, hp⟩
      subst hb
      exact hcr hc ((List.prefix_cons_inj _).mpr (List.isPrefixOf_iff_prefix.mp hp))
    have hr : ¬Render.historyEnd <:+: rest := fun hi =>
      h (hi.trans (List.suffix_cons b rest).isInfix)
    have ih : Render.clearedFrom (b == 0x0D) rest = rest := by
      refine clearedFrom_fixed hr fun hc hp => ?_
      have hb : b = 0x0D := by simpa using hc
      subst hb
      exact h ((List.prefix_cons_inj _).mpr hp).isInfix
    simp only [Render.clearedFrom, hn, ite_false, ih]

/-- Bytes that hold no end of a repaint's history (`Render.historyEnd`) keep their bytes when ED 2
is written after each. -/
theorem historyCleared_fixed {bytes : Render.Bytes} (h : ¬Render.historyEnd <:+: bytes) :
    Render.historyCleared bytes = bytes := clearedFrom_fixed h (fun hc => absurd hc (by decide))

/-- A respelling that keeps each byte where no ED 3 (`Render.historyErase`) begins keeps the bytes
that hold none. -/
theorem erase_fixed {g : Render.Bytes → Render.Bytes} (nil : g [] = [])
    (cons :
      ∀ {b : UInt8} {rest : Render.Bytes},
        Render.historyErase.isPrefixOf (b :: rest) = false → g (b :: rest) = b :: g rest) :
    ∀ {bytes : Render.Bytes}, ¬Render.historyErase <:+: bytes → g bytes = bytes
  | [], _ => nil
  | b :: rest, h => by
    have hp : Render.historyErase.isPrefixOf (b :: rest) = false := by
      cases hq : Render.historyErase.isPrefixOf (b :: rest)
      · rfl
      · exact absurd (List.isPrefixOf_iff_prefix.mp hq).isInfix h
    rw [cons hp,
      erase_fixed nil cons (bytes := rest) fun hi => h (hi.trans (List.suffix_cons b rest).isInfix)]

/-- ED 3 written on the alternate screen is a respelling of each chunk (`Render.altErased`). -/
theorem erasingOnAlt_refit : erasingOnAlt next = refit Render.altErased next := rfl

/-- Bytes that hold no ED 3 (`Render.historyErase`) keep their bytes when each is written on the
alternate screen. -/
theorem altErased_fixed :
    ∀ {bytes : Render.Bytes}, ¬Render.historyErase <:+: bytes → Render.altErased bytes = bytes :=
  erase_fixed (g := Render.altErased) rfl fun hp => by
    simp only [Render.altErased, Render.altFrom, hp, Bool.false_eq_true, ite_false]

/-- ED 3 written twice is a respelling of each chunk (`Render.erasedTwice`). -/
theorem erasingTwice_refit : erasingTwice next = refit Render.erasedTwice next := rfl

/-- Bytes that hold no ED 3 keep their bytes when each is written twice. -/
theorem erasedTwice_fixed :
    ∀ {bytes : Render.Bytes}, ¬Render.historyErase <:+: bytes → Render.erasedTwice bytes = bytes :=
  erase_fixed (g := Render.erasedTwice) rfl fun hp => by
    simp only [Render.erasedTwice, Render.twiceFrom, hp, Bool.false_eq_true, ite_false]

/-- A repaint without its ED 3 is a respelling of each chunk (`Render.unerased`). -/
theorem unerasing_refit : unerasing next = refit Render.unerased next := rfl

/-- Bytes that hold no ED 3 keep their bytes when each is left out. -/
theorem unerased_fixed :
    ∀ {bytes : Render.Bytes}, ¬Render.historyErase <:+: bytes → Render.unerased bytes = bytes :=
  erase_fixed (g := Render.unerased) rfl fun hp => by
    simp only [Render.unerased, Render.unerasedFrom, hp, Bool.false_eq_true, ite_false]

/-- The history after each ED 3 written twice is a respelling of each chunk
(`Render.historyDoubled`). -/
theorem doublingHistory_refit : doublingHistory next = refit Render.historyDoubled next := rfl

/-- Bytes that hold no ED 3 keep their bytes when the history after each is written twice. -/
theorem historyDoubled_fixed :
    ∀ {bytes : Render.Bytes},
      ¬Render.historyErase <:+: bytes → Render.historyDoubled bytes = bytes :=
  erase_fixed (g := Render.historyDoubled) rfl fun hp => by
    simp only [Render.historyDoubled, Render.doubledFrom, hp, Bool.false_eq_true, ite_false]

/-- Each ED 3 and the history after it written twice is a respelling of each chunk
(`Render.historyRewritten`). -/
theorem rewritingHistory_refit : rewritingHistory next = refit Render.historyRewritten next := rfl

/-- Bytes that hold no ED 3 keep their bytes when each and the history after it are written
twice. -/
theorem historyRewritten_fixed :
    ∀ {bytes : Render.Bytes},
      ¬Render.historyErase <:+: bytes → Render.historyRewritten bytes = bytes :=
  erase_fixed (g := Render.historyRewritten) rfl fun hp => by
    simp only [Render.historyRewritten, Render.rewrittenFrom, hp, Bool.false_eq_true, ite_false]

/-- A line feed before each ED 3 is a respelling of each chunk (`Render.scrolledFirst`). -/
theorem scrollingFirst_refit : scrollingFirst next = refit Render.scrolledFirst next := rfl

/-- Bytes that hold no ED 3 keep their bytes when a line feed is written before each. -/
theorem scrolledFirst_fixed :
    ∀ {bytes : Render.Bytes},
      ¬Render.historyErase <:+: bytes → Render.scrolledFirst bytes = bytes :=
  erase_fixed (g := Render.scrolledFirst) rfl fun hp => by
    simp only [Render.scrolledFirst, Render.scrolledFrom, hp, Bool.false_eq_true, ite_false]

/-- The first thirteen steps of the repaint of a session of two columns and one row whose one line
of history is `A` reach its title's text. -/
theorem retained_plan :
    planAfter next 4096 13 (start ((Vt.init 2 1).feed [0x41, 0x0A])) =
      {
        parts :=
          [.text ((Vt.init 2 1).feed [0x41, 0x0A]).title.toSlice,
            .bytes (afterTitle ((Vt.init 2 1).feed [0x41, 0x0A]))],
        pending := [] } := by
  decide +kernel

/-- A plan whose step writes the end of a history, which `clearingHistory` respells. -/
theorem next_cleared : ∃ p : Plan, next 4096 p ≠ clearingHistory next 4096 p :=
  ⟨{ parts := [], pending := Render.historyEnd }, by decide +kernel⟩

end Terminal.Replay
