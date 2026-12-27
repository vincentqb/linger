module

import all Linger.App.CoreCode.Recovery
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Record
import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Commands

/-! # What a command does with a saved session

No checkpoint starts a new session when the command may start one, and is no session otherwise;
bytes that decode resume the session they saved; bytes that do not are never taken for no
checkpoint: the command starts nothing and answers `notDone`; and a read that failed for any
reason but ENOENT is never taken for no checkpoint either: the command starts nothing and answers
`failed`. A resume and a crash, as
`resume_restores` and `crash_costs_last_save` state them over the terminals a session can hold,
say as much of the terminals a session can hold where the decoder's door admits what `loadBytes`
returns, the door the headlines they took the place of read. -/

namespace Linger.App.Recovery

/-- **A checkpoint that does not decode, or could not be read, is not a missing one**: what a
command does, from what its read of the name's checkpoint path found: no file, which ENOENT alone
says, the bytes there, or why the read failed. -/
theorem recovery_exact (create : Bool) (file : Os.Found ByteArray) :
    decide create file =
      match file with
      | .missing => if create then .fresh else .refuse .notFound
      | .found bytes =>
        ((Linger.Session.Checkpoint.loadBytes bytes).map Recovery.resume).getD (.refuse .notDone)
      | .failed _ => .refuse .failed := by
  cases file <;> rfl

/-- **A result is shown, and discarded only once a typist saw it**: an attach to a saved session
whose end record says its program ended this way shows its last screen and tells how the program
ended, to a watcher, and to a writer when the program exited by itself, discarding it only for a
typist; a writer resumes a session whose program a signal linger did not send ended, or whose end
linger did not see (`Session.Outcome.interrupts`). -/
theorem visit_ended (viewer : Visit.Viewer) (o : Linger.Session.Outcome) :
    visit viewer (some (Linger.Session.Record.encode (.ended o))) =
      if viewer = .watcher then [.show, .tell o]
      else
        if o.interrupts = true then [.resume]
        else if viewer = .typist then [.show, .tell o, .discard] else [.show, .tell o] := by
  cases viewer <;> simp [visit, Linger.Session.Record.decode_encode]

/-- **Any other saved session is resumed, or viewed**: one a signal to its daemon saved, or one
whose daemon ended without saying how its program ended. -/
theorem visit_saved (viewer : Visit.Viewer) (n : UInt8) :
    visit viewer (some (Linger.Session.Record.encode (.saved n))) =
      if viewer = .watcher then [.show] else [.resume] := by
  cases viewer <;> simp [visit, Linger.Session.Record.decode_encode]

/-- …and so is one whose record its daemon left while the program still ran. -/
theorem visit_running (viewer : Visit.Viewer) (seen : Option Linger.Session.Seen) :
    visit viewer (some (Linger.Session.Record.encode (.running seen))) =
      if viewer = .watcher then [.show] else [.resume] := by
  cases viewer <;> simp [visit, Linger.Session.Record.decode_encode]

/-- …and one with no end record. -/
theorem visit_none (viewer : Visit.Viewer) :
    visit viewer none = if viewer = .watcher then [.show] else [.resume] := by cases viewer <;> rfl

/-- **An attach begins one daemon at most**: at a look that found no session, it begins one only
when it began none at an earlier look. -/
@[simp]
theorem starts_eq (began : Bool) : starts began = !began := rfl

end Linger.App.Recovery

namespace Linger.App

/-- **A checkpoint resumes to its screen and the fields it may keep where the door admits what
its store loads**, of a program whose resume restores (`resume_restores`), when every
checkpoint that loads holds a terminal the door admits, as the formats' round trip states it
(`Session.FormatsRoundTrip.decodable_of_loaded`). -/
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

/-- **A crash costs a session its last save under a door that admits less**: a program whose
crash costs its session its last save of the terminals a session can hold under one door does of
those it can hold under another, when every state the other admits is one a session can hold
under the first, so that `crash_costs_last_save` gives a crash's cost under the door that admits
what the store's `load` returns. -/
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
