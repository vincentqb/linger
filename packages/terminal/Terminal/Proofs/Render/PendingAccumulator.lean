module

import all Terminal.CoreCode.Render
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Render.History

/-! Margin replay accepts a stale UTF-8 accumulator when no continuation is
pending. ASCII retains it; a fresh multibyte lead overwrites it. -/

namespace Terminal.Render

open Terminal.Vt

theorem utf8_feed_any_acc {v : Vt} (c : Char) (hc : Printable c) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) :
    v.feed (utf8 c) = (if c.toNat < 0x80 then v else { v with u8acc := 0 }).print c := by
  have hle := char_le c
  have hn : min c.toNat 0x10FFFF = c.toNat := by omega
  by_cases h1 : c.toNat < 0x80
  · simp only [ite_eq_left h1, utf8, hn]
    rw [feed1, step_ascii hg hu hc.1 h1 hc.2.1, acceptChar_toNat _ hc.2.2]
  rw [ite_eq_right h1]
  calc
    v.feed (utf8 c) = (Vt.feed { v with u8acc := 0 }) (utf8 c) := by
      unfold utf8
      dsimp only
      rw [hn, ite_eq_right h1]
      by_cases h2 : c.toNat < 0x800
      · simp only [ite_eq_left h2, feed2]
        rw [step_lead2 hg hu (by omega),
          step_lead2 (v := { v with u8acc := 0 }) (m := c.toNat / 64) hg hu (by omega)]
      rw [ite_eq_right h2]
      by_cases h3 : c.toNat < 0x10000
      · simp only [ite_eq_left h3, feed3]
        rw [step_lead3 hg hu (by omega),
          step_lead3 (v := { v with u8acc := 0 }) (m := c.toNat / 4096) hg hu (by omega)]
      simp only [ite_eq_right h3, feed4]
      rw [step_lead4 hg hu (by omega),
        step_lead4 (v := { v with u8acc := 0 }) (m := c.toNat / 262144) hg hu (by omega)]
    _ = _ := utf8_feed c hc hg hu rfl

theorem utf8_feed_ground_need {v : Vt} (c : Char) (hc : Printable c) (hg : v.pstate = .ground)
    (hu : v.u8need = 0) : (v.feed (utf8 c)).pstate = .ground ∧ (v.feed (utf8 c)).u8need = 0 := by
  rw [utf8_feed_any_acc c hc hg hu]
  split <;> simpa only [ps_print, un_print] using And.intro hg hu

theorem utf8s_feed_ground_need (cs : List Char) {v : Vt} (hg : v.pstate = .ground)
    (hu : v.u8need = 0) :
    (v.feed (utf8s cs)).pstate = .ground ∧ (v.feed (utf8s cs)).u8need = 0 := by
  induction cs generalizing v with
  | nil => exact ⟨hg, hu⟩
  | cons c cs ih =>
    rw [utf8s_cons, feed_append]
    obtain ⟨hg', hu'⟩ := utf8_feed_ground_need (safeChar c) (safeChar_printable c) hg hu
    exact ih hg' hu'

/-- Cell text completes every emitted codepoint, even with a stale initial
accumulator. The decoder starts and ends in ground with no pending bytes. -/
theorem cellText_ground_need_any_acc (w : Vt) (c : Cell) (hps : w.pstate = .ground)
    (hun : w.u8need = 0) :
    (w.feed (cellText c)).pstate = .ground ∧ (w.feed (cellText c)).u8need = 0 := by
  unfold cellText
  rw [feed_append]
  obtain ⟨hg, hu⟩ :=
    utf8_feed_ground_need (safeChar (baseGlyph c.base)) (safeChar_printable _) hps hun
  exact utf8s_feed_ground_need c.marks hg hu

end Terminal.Render
