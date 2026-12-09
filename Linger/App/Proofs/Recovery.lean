module

import all Linger.App.CoreCode.Recovery
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Record

/-! # What a command does with a saved session

No checkpoint starts a new session when the command may start one, and is no session otherwise;
bytes that decode resume the session they saved; and bytes that do not are never taken for no
checkpoint: the command starts nothing and answers `notDone`. A resume and a crash, as
`resume_restores` and `crash_costs_last_save` state them over the terminals a session can hold,
say as much of the terminals a session can hold where the decoder's door admits what `loadBytes`
returns, the door the headlines they took the place of read. -/

namespace Linger.App.Recovery

/-- **A checkpoint that does not decode is not a missing one**: what a command does, from the
bytes at the name's checkpoint path, or `none` for no file. -/
theorem recovery_exact (create : Bool) (file : Option ByteArray) :
    decide create file =
      (file.map fun bytes =>
            ((Linger.Session.Checkpoint.loadBytes bytes).map Recovery.resume).getD
              (.refuse .notDone)).getD
        (if create then .fresh else .refuse .notFound) := by
  cases file <;> rfl

/-- **A result is shown once, then discarded**: an attach to a saved session whose end record says
its program ended this way, typist or watcher alike, shows its last screen, tells how the program
ended and discards it. -/
theorem visit_ended (readOnly : Bool) (o : Linger.Session.Outcome) :
    visit readOnly (some (Linger.Session.Record.encode (.ended o))) =
      [.show, .tell o, .discard] := by
  simp [visit, Linger.Session.Record.decode_encode]

/-- **Any other saved session is resumed, or viewed**: one a signal to its daemon saved, or one
whose daemon ended without saying how its program ended. -/
theorem visit_saved (readOnly : Bool) (n : UInt8) :
    visit readOnly (some (Linger.Session.Record.encode (.saved n))) =
      if readOnly then [.show] else [.resume] := by
  simp [visit, Linger.Session.Record.decode_encode]

/-- …and so is one whose record its daemon left while the program still ran. -/
theorem visit_running (readOnly : Bool) (seen : Option Linger.Session.Seen) :
    visit readOnly (some (Linger.Session.Record.encode (.running seen))) =
      if readOnly then [.show] else [.resume] := by
  simp [visit, Linger.Session.Record.decode_encode]

/-- …and one with no end record. -/
theorem visit_none (readOnly : Bool) : visit readOnly none = if readOnly then [.show] else [.resume] :=
  rfl

end Linger.App.Recovery

namespace Linger.App

/-- **A checkpoint resumes to its screen and the fields it may keep where the door admits what
`loadBytes` returns**, of a program whose resume restores (`resume_restores`), when every
checkpoint that loads holds a terminal the door admits, as the formats' round trip states it
(`Session.FormatsRoundTrip.decodable_of_loaded`). -/
theorem ResumeRestores.resumes_decoded {V S : Type}
    {decide : Bool → Option ByteArray → Recovery (Session.Checkpoint.Ckpt V)}
    {saveBytes : Session.Checkpoint.Ckpt V → ByteArray}
    {loadBytes : ByteArray → Option (Session.Checkpoint.Ckpt V)} {init : Nat → Nat → V}
    {feed : V → List UInt8 → V} {resize : V → Nat → Nat → V} {quiesce : V → V}
    {decodable : V → Prop} {boot : V → List (String × String) → List (String × String) → S}
    {bootVt : Option V → V} {terminal : S → V} {fieldList : S → List (String × String)}
    {checkpoint : Import.Resurrect.Pane → Option String → Session.Checkpoint.Ckpt V}
    {shows : Option ByteArray → Option ByteArray → Capture.Shown V}
    (h :
      ResumeRestores decide saveBytes loadBytes init feed resize quiesce decodable boot bootVt
        terminal fieldList checkpoint shows)
    (loads :
      ∀ {b : ByteArray} {c : Session.Checkpoint.Ckpt V}, loadBytes b = some c → decodable c.vt)
    (c : Session.Checkpoint.Ckpt V)
    (live : Terminal.Vt.Live init feed resize quiesce (Session.Checkpoint.Decoded loadBytes) c.vt)
    (metaKv : List (String × String)) :
    terminal
          (boot (bootVt ((loadBytes (saveBytes c)).map (·.vt)))
            (((loadBytes (saveBytes c)).map (·.fields)).getD []) metaKv) =
        quiesce c.vt ∧
      fieldList
          (boot (bootVt ((loadBytes (saveBytes c)).map (·.vt)))
            (((loadBytes (saveBytes c)).map (·.fields)).getD []) metaKv) =
        (c.fields.filter (Session.recordField ·.1)).take Session.maxFields :=
  h.1 c (Session.live_mono (fun _ ⟨_, _, loaded, same⟩ => .ofDecoded (same ▸ loads loaded)) live)
    metaKv

/-- **A crash costs a session its last save under a door that admits less**: a program whose
crash costs its session its last save of the terminals a session can hold under one door does of
those it can hold under another, when every state the other admits is one a session can hold
under the first, so that `crash_costs_last_save` gives a crash's cost under the door that admits
what `loadBytes` returns. -/
theorem CrashCostsLastSave.mono {V S P : Type}
    {decide : Bool → Option ByteArray → Recovery (Session.Checkpoint.Ckpt V)}
    {saveBytes : Session.Checkpoint.Ckpt V → ByteArray} {init : Nat → Nat → V}
    {feed : V → List UInt8 → V} {resize : V → Nat → Nat → V} {quiesce : V → V}
    {p q : V → Prop} {step : S → Session.Event → S × List (Session.Effect P)}
    {boot : V → List (String × String) → List (String × String) → S} {terminal : S → V}
    {fieldList : S → List (String × String)} {nextTick : S → Option Nat}
    {afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray}
    (admitted : ∀ v, p v → Terminal.Vt.Live init feed resize quiesce q v)
    (h :
      CrashCostsLastSave decide saveBytes init feed resize quiesce q step boot terminal fieldList
        nextTick afterCrash) :
    CrashCostsLastSave decide saveBytes init feed resize quiesce p step boot terminal fieldList
      nextTick afterCrash :=
  ⟨fun create synced old new hold hnew =>
      h.1 create synced old new (Session.live_mono admitted hold) (Session.live_mono admitted hnew),
    h.2⟩

end Linger.App
