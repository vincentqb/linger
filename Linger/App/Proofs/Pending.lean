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

/-! # A connection's clock

A connection's clock ticks once it wrote nothing for `Patience.noticeMs`; a tick changes nothing,
and writes, once the connection is ready and has yet to answer a request, that it still works on
its requests (`Effect.pending`), and nothing otherwise (`PendingNoticed`). Each wrong connection
fails it at a state some run reaches: after `leanvim`'s handshake, or that and a kill, which waits
on its ticket. -/

namespace Linger.App.Serve

/-- What a tick writes once the connection is ready: that it still works on its requests, when it
has yet to answer one. -/
theorem step_ticked_ready (s : State) (version : String) (ready : s.phase = .ready version) :
    (step s .ticked).2 =
      if awaiting State.lines State.listings s = 0 then [] else [Effect.pending] := by
  simp only [step, ready]

/-- **linger's connection tells a client it has yet to answer that it still works on its
requests** (`PendingNoticed`). -/
theorem pending_noticed_holds : PendingNoticed impl :=
  ⟨rfl, fun _ =>
    ⟨step_ticked_state _, fun version ready => step_ticked_ready _ version ready, fun unready =>
      others_unready _ .ticked unready fun _ same => by cases same⟩⟩

/-- A run of lines only, as a connection that steps as linger's at each line hears it. -/
theorem reach_heard {f : State → Event → State × List Effect}
    (lines : ∀ s read, f s (.received read) = step s (.received read)) (evs : List Event)
    (heard : ∀ ev ∈ evs, ∃ read, ev = .received read) :
    reach State.init f evs = reach State.init step evs :=
  reach_congr _ evs fun s ev mem => by
    obtain ⟨read, rfl⟩ := heard ev mem
    rw [lines]

/-- `leanvim`'s handshake and a kill are lines. -/
theorem killed_heard : ∀ ev ∈ cleanHandshake ++ [killLine], ∃ read, ev = .received read := by
  intro ev mem
  simp only [cleanHandshake, killLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- `leanvim`'s handshake is lines. -/
theorem handshake_heard : ∀ ev ∈ cleanHandshake, ∃ read, ev = .received read := fun ev mem =>
  killed_heard ev (List.mem_append_left _ mem)

/-- **A connection that writes nothing at its clock's tick does not tell its client it still works
on its requests**: after `leanvim`'s handshake and a kill, which waits on its ticket, its tick
writes nothing. -/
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

/-- **A connection that writes that it still works on its requests when it has none does not tell
its client so as `PendingNoticed` says**: after `leanvim`'s handshake, which leaves it nothing to
answer, its tick writes that it still works on its requests. -/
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

/-- **A connection that writes that it still works on its requests before it is ready does not
tell its client so as `PendingNoticed` says**: in a fresh connection, its tick writes that it still
works on its requests. -/
theorem PendingNoticed.rejects_noticingEarly : ¬PendingNoticed (Machine.noticingEarly impl) := by
  intro h
  have wrote := (h.2 []).2.2 fun _ same => by cases same
  simp [Machine.noticingEarly, impl, reach, State.init, State.phase] at wrote

/-- **A connection whose clock's tick takes it back to its first state does not keep what it held
as `PendingNoticed` says**: after `leanvim`'s handshake, its tick forgets the handshake. -/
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

/-- **A connection whose clock ticks only as often as linger waits for a silent host does not tick
as `PendingNoticed` says.** -/
theorem PendingNoticed.rejects_sparse : ¬PendingNoticed (Machine.sparse impl) := fun h =>
  absurd h.1 (by decide)

end Linger.App.Serve
