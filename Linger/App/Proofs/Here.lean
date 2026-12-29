module

public import Linger.App.CoreSpec.Serve
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Here
import all Linger.App.CoreCode.Json
import Input.Proofs.Encode

namespace Linger.App.Serve

theorem Here.of_typesAlike {V : Type} (K : Client.Policy V) :
    (Here.of K).TypesAlike K (json.result .done {}) :=
  ⟨fun _ _ _ => rfl, fun modes size events => by
    simp only [Here.of]
    rw [show
        (fun e => Input.encode (Session.keyModes modes) (Session.Hears.onScreen size e)) =
          Session.Hears.enc modes size
        from funext fun e => Input.encode_eq_bytes _ _],
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Here.rejects_mute {V : Type} (H : Here) (K : Client.Policy V) (done : ExactJSON.Value) :
    ¬H.mute.TypesAlike K done := fun h => by
  have typed := h.1 {} (1, 1) []
  cases typed

theorem Here.rejects_freshKeys {V : Type} {H : Here} {K : Client.Policy V} {done : ExactJSON.Value}
    (alike : H.TypesAlike K done) : ¬H.freshKeys.TypesAlike K done := fun h => by
  have fresh :=
    (alike.2.1 {} (1, 1) [.key .up {}]).symm.trans
      (h.2.1 { appCursor := true } (1, 1) [.key .up {}])
  simp only [List.cons.injEq, Session.Attach.Event.typed.injEq, and_true] at fresh
  exact absurd fresh (by decide +kernel)

theorem Here.rejects_unasked {V : Type} (H : Here) (K : Client.Policy V) (done : ExactJSON.Value) :
    ¬H.unasked.TypesAlike K done := fun h => by
  have asked : Session.Attach.Event.asked ∈ H.unasked.becomes {} (1, 1) (.size 1 1) := by
    rw [h.2.2.1]
    simp
  simp [Here.unasked] at asked

theorem Here.rejects_agrees {V : Type} {H : Here} {K : Client.Policy V} {done : ExactJSON.Value}
    (alike : H.TypesAlike K done)
    (typed :
      ∀ total count,
        K.send total (.typed count) =
          if total ≤ count then .done else if count = 0 then .missing else .refused) :
    ¬H.agrees.TypesAlike K done := fun h => by
  have both := (alike.2.2.2 "" 1 (.typed 1)).symm.trans (h.2.2.2 "" 2 (.typed 1))
  simp [typed] at both

theorem Here.rejects_wordless {V : Type} (H : Here) (K : Client.Policy V) (done : ExactJSON.Value)
    (cut : ∀ total, K.send total .cut = .unknown)
    (says : ∀ name total heard, K.sendSays name total heard = Send.says name total heard) :
    ¬H.wordless.TypesAlike K done := fun h => by
  have said := h.2.2.2 "" 1 .cut
  simp only [cut, says, Send.says, Here.wordless] at said
  cases answered : H.answers "" 1 .cut <;> simp [answered, Except.mapError] at said
  exact absurd said.2.1.1.1 (by decide)

end Linger.App.Serve
