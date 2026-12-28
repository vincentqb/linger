module

public import Linger.App.CoreSpec.Serve
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Here
import all Linger.App.CoreCode.Json
import Input.Proofs.Encode

/-! # A control of a session of this host

linger's part, over any client's policy, types a control as a person does and answers it as the
client's `send` is answered (`Here.TypesAlike`, `controls_here`), and its wrong parts do not: one
that types nothing of a control's keys, that types its key events as a terminal just started writes
them, that never asks whether the session took a size, that takes what the program was given of a
control for all of it, or whose failures say nothing. -/

namespace Linger.App.Serve

/-- **linger's part types a control as a person does, and answers it as `send` is answered**
(`controls_here`), over any client's policy. -/
theorem Here.of_typesAlike {V : Type} (K : Client.Policy V) :
    (Here.of K).TypesAlike K (json.result .done {}) :=
  ⟨fun _ _ _ => rfl, fun modes size keys => by
    simp only [Here.of]
    rw [show
        (fun e => Input.encode (Session.keyModes modes) (Session.Hears.onScreen size e)) =
          Session.Hears.enc modes size
        from funext fun e => Input.encode_eq_bytes _ _],
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **A part that types nothing of a control's keys** types none of a control's bytes. -/
theorem Here.rejects_mute {V : Type} (H : Here) (K : Client.Policy V) (done : ExactJSON.Value) :
    ¬H.mute.TypesAlike K done := fun h => by
  have typed := h.1 {} (1, 1) []
  cases typed

/-- **A part that types key events as a terminal just started writes them** types the up arrow of a
session whose program set DECCKM as the bytes it does not read. -/
theorem Here.rejects_freshKeys {V : Type} {H : Here} {K : Client.Policy V} {done : ExactJSON.Value}
    (alike : H.TypesAlike K done) : ¬H.freshKeys.TypesAlike K done := fun h => by
  have fresh :=
    (alike.2.1 {} (1, 1) [.event (.key .up {})]).symm.trans
      (h.2.1 { appCursor := true } (1, 1) [.event (.key .up {})])
  simp only [List.cons.injEq, Session.Attach.Event.typed.injEq, and_true] at fresh
  exact absurd fresh (by decide +kernel)

/-- **A part that never asks whether the session took a size** asks nothing after a size. -/
theorem Here.rejects_unasked {V : Type} (H : Here) (K : Client.Policy V) (done : ExactJSON.Value) :
    ¬H.unasked.TypesAlike K done := fun h => by
  have asked : Session.Attach.Event.asked ∈ H.unasked.becomes {} (1, 1) (.resize 1 1) := by
    rw [h.2.2.1]
    simp
  simp [Here.unasked] at asked

/-- **A part that takes what the program was given of a control for all of it** answers `done` a
control of two bytes whose program ended after one, which `send` does not. -/
theorem Here.rejects_agrees {V : Type} {H : Here} {K : Client.Policy V} {done : ExactJSON.Value}
    (alike : H.TypesAlike K done)
    (typed :
      ∀ total count,
        K.send total (.typed count) =
          if total ≤ count then .done else if count = 0 then .missing else .refused) :
    ¬H.agrees.TypesAlike K done := fun h => by
  have both := (alike.2.2.2 "" 1 (.typed 1)).symm.trans (h.2.2.2 "" 2 (.typed 1))
  simp [typed] at both

/-- **A part whose failures say nothing** says nothing of a control that `send` says is lost. -/
theorem Here.rejects_wordless {V : Type} (H : Here) (K : Client.Policy V) (done : ExactJSON.Value)
    (cut : ∀ total, K.send total .cut = .unknown)
    (says : ∀ name total heard, K.sendSays name total heard = Send.says name total heard) :
    ¬H.wordless.TypesAlike K done := fun h => by
  have said := h.2.2.2 "" 1 .cut
  simp only [cut, says, Send.says, Here.wordless] at said
  cases answered : H.answers "" 1 .cut <;> simp [answered, Except.mapError] at said
  exact absurd said.2.1.1.1 (by decide)

end Linger.App.Serve
