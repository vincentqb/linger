module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Serve
import all Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Request.Counts
import all Linger.App.Proofs.InFlight

namespace Linger.App.Serve

theorem step_ticked_ready (s : State) (version : String) (ready : s.phase = .ready version) :
    (step s .ticked).2 =
      if awaiting State.lines State.listings s = 0 then [] else [Effect.pending] := by
  simp only [step, ready]

theorem pending_noticed_holds : PendingNoticed impl :=
  ⟨rfl, fun _ =>
    ⟨step_ticked_state _, fun version ready => step_ticked_ready _ version ready, fun unready =>
      others_unready _ .ticked unready fun _ same => by cases same⟩⟩

theorem reach_heard {f : State → Event → State × List Effect}
    (lines : ∀ s read, f s (.received read) = step s (.received read)) (evs : List Event)
    (heard : ∀ ev ∈ evs, ∃ read, ev = .received read) :
    reach State.init f evs = reach State.init step evs :=
  reach_congr _ evs fun s ev mem => by
    obtain ⟨read, rfl⟩ := heard ev mem
    rw [lines]

theorem killed_heard : ∀ ev ∈ cleanHandshake ++ [killLine], ∃ read, ev = .received read := by
  intro ev mem
  simp only [cleanHandshake, killLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem handshake_heard : ∀ ev ∈ cleanHandshake, ∃ read, ev = .received read := fun ev mem =>
  killed_heard ev (List.mem_append_left _ mem)

theorem PendingNoticed.rejects_unnoticing : ¬PendingNoticed (Machine.unnoticing impl) := by
  intro h
  have same :
    reach (Machine.unnoticing impl).init (Machine.unnoticing impl).step
        (cleanHandshake ++ [killLine]) =
      reach State.init step (cleanHandshake ++ [killLine]) :=
    reach_heard (f := (Machine.unnoticing impl).step) (fun _ _ => rfl) _ killed_heard
  have told := (h.2 (cleanHandshake ++ [killLine])).2.1 protocolVersion
  rw [same, reach_killed] at told
  have wrote := told rfl
  simp [Machine.unnoticing, impl, awaiting, State.lines, State.listings, Slot.ticket?] at wrote

theorem PendingNoticed.rejects_noticingIdle : ¬PendingNoticed (Machine.noticingIdle impl) := by
  intro h
  have same :
    reach (Machine.noticingIdle impl).init (Machine.noticingIdle impl).step cleanHandshake =
      reach State.init step cleanHandshake :=
    reach_heard (f := (Machine.noticingIdle impl).step) (fun _ _ => rfl) _ handshake_heard
  have told := (h.2 cleanHandshake).2.1 protocolVersion
  rw [same, reach_cleanHandshake] at told
  have wrote := told rfl
  simp [Machine.noticingIdle, impl, awaiting, State.lines, State.listings, State.phase] at wrote

theorem PendingNoticed.rejects_noticingEarly : ¬PendingNoticed (Machine.noticingEarly impl) := by
  intro h
  have wrote := (h.2 []).2.2 fun _ same => by cases same
  simp [Machine.noticingEarly, impl, reach, State.init, State.phase] at wrote

theorem PendingNoticed.rejects_tickForgets : ¬PendingNoticed (Machine.tickForgets impl) := by
  intro h
  have same :
    reach (Machine.tickForgets impl).init (Machine.tickForgets impl).step cleanHandshake =
      reach State.init step cleanHandshake :=
    reach_heard (f := (Machine.tickForgets impl).step) (fun _ _ => rfl) _ handshake_heard
  have kept := (h.2 cleanHandshake).1
  rw [same, reach_cleanHandshake] at kept
  have stage := congrArg StateRec.stage kept
  simp [Machine.tickForgets, impl, State.init] at stage

theorem PendingNoticed.rejects_sparse : ¬PendingNoticed (Machine.sparse impl) := fun h =>
  absurd h.1 (by decide)

end Linger.App.Serve
