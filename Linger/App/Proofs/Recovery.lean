module

import all Linger.App.CoreCode.Recovery
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Record
import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Commands

namespace Linger.App.Recovery

theorem recovery_exact (create : Bool) (file : Os.Found ByteArray) :
    decide create file =
      match file with
      | .missing => if create then .fresh else .refuse .notFound
      | .found bytes =>
        ((Linger.Session.Checkpoint.loadBytes bytes).map Recovery.resume).getD (.refuse .notDone)
      | .failed _ => .refuse .failed := by
  cases file <;> rfl

theorem visit_ended (viewer : Visit.Viewer) (o : Linger.Session.Outcome) :
    visit viewer (some (Linger.Session.Record.encode (.ended o))) =
      if viewer = .watcher then [.show, .tell o]
      else
        if o.interrupts = true then [.resume]
        else if viewer = .typist then [.show, .tell o, .discard] else [.show, .tell o] := by
  cases viewer <;> simp [visit, Linger.Session.Record.decode_encode]

theorem visit_saved (viewer : Visit.Viewer) (n : UInt8) :
    visit viewer (some (Linger.Session.Record.encode (.saved n))) =
      if viewer = .watcher then [.show] else [.resume] := by
  cases viewer <;> simp [visit, Linger.Session.Record.decode_encode]

theorem visit_running (viewer : Visit.Viewer) (seen : Option Linger.Session.Seen) :
    visit viewer (some (Linger.Session.Record.encode (.running seen))) =
      if viewer = .watcher then [.show] else [.resume] := by
  cases viewer <;> simp [visit, Linger.Session.Record.decode_encode]

theorem visit_none (viewer : Visit.Viewer) :
    visit viewer none = if viewer = .watcher then [.show] else [.resume] := by cases viewer <;> rfl

@[simp]
theorem starts_eq (began : Bool) : starts began = !began := rfl

end Linger.App.Recovery

namespace Linger.App

theorem ResumeRestores.resumes_decoded {V S P : Type} {K : Client.Policy V}
    {store : Session.Checkpoint.Store V} {init : Nat → Nat → V} {feed : V → List UInt8 → V}
    {resize : V → Nat → Nat → V} {quiesce : V → V} {decodable : V → Prop} {renewed : V → V}
    {boot : V → List (String × String) → List (String × String) → S}
    {step : S → Session.Event → S × List (Session.Effect P)} {bootVt : Option V → V}
    {terminal : S → V} {fieldList : S → List (String × String)} {cwd : S → String}
    {I : Import.Importer V}
    (h :
      ResumeRestores K store init feed resize quiesce decodable renewed boot step bootVt terminal
        fieldList cwd I)
    (loads :
      ∀ {b : ByteArray} {c : Session.Checkpoint.Ckpt V}, store.load b = some c → decodable c.vt)
    (c : Session.Checkpoint.Ckpt V)
    (live : Terminal.Vt.Live init feed resize quiesce (Session.Checkpoint.Decoded store.load) c.vt)
    (metaKv : List (String × String)) :
    terminal
          (boot (bootVt ((store.load (store.save c)).map (·.vt)))
            (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
        renewed (quiesce c.vt) ∧
      fieldList
          (boot (bootVt ((store.load (store.save c)).map (·.vt)))
            (((store.load (store.save c)).map (·.fields)).getD []) metaKv) =
        (c.fields.filter (Session.recordField ·.1)).take Session.maxFields :=
  h.1 c (Session.live_mono (fun _ ⟨_, _, loaded, same⟩ => .ofDecoded (same ▸ loads loaded)) live)
    metaKv

theorem CrashCostsLastSave.mono {V S P : Type} {K : Client.Policy V}
    {store : Session.Checkpoint.Store V} {init : Nat → Nat → V} {feed : V → List UInt8 → V}
    {resize : V → Nat → Nat → V} {quiesce : V → V} {p q : V → Prop}
    {step : S → Session.Event → S × List (Session.Effect P)}
    {boot : V → List (String × String) → List (String × String) → S} {terminal : S → V}
    {fieldList : S → List (String × String)} {nextTick : S → Option Nat}
    {afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray}
    (admitted : ∀ v, p v → Terminal.Vt.Live init feed resize quiesce q v)
    (h :
      CrashCostsLastSave K store init feed resize quiesce q step boot terminal fieldList nextTick
        afterCrash) :
    CrashCostsLastSave K store init feed resize quiesce p step boot terminal fieldList nextTick
      afterCrash :=
  ⟨fun create synced old new hold hnew =>
    h.1 create synced old new (Session.live_mono admitted hold) (Session.live_mono admitted hnew),
    h.2⟩

end Linger.App
