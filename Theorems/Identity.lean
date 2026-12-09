module

public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Mediation
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Fetch
import all Linger.Display.Proofs.Title
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Asked
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreCode.Start
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Vt.State

/-! # Part 4 of `Challenge.lean`, program identity: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem runs_what_was_asked :
    Start.RunsWhatWasAsked Mediation.versionNumber Start.programOf Start.environment Start.reset
      Start.metadata Start.started := Start.runs_what_was_asked_holds

theorem runs_what_was_asked_rejects_passing :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber Start.programOf
        (fun (id notify : String) (_ : List String) => Start.environment id notify []) Start.reset
        Start.metadata Start.started := by
  -- the command's `LINGER_DIR`, which an environment that unsets nothing leaves set
  intro h
  have passed := h.2.1 "x" "n" ["LINGER_DIR"] "LINGER_DIR"
  simp [Start.envOf, Start.lingers, Start.environment, Start.session, List.lookup] at passed

theorem runs_what_was_asked_rejects_inherited :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber Start.programOf Start.environment
        ({ dispositions := false, mask := true, descriptors := true } : Spawn.Reset) Start.metadata
        Start.started := by
  -- a start that leaves ignored the signals the command ignored
  intro h
  have reset := congrArg Spawn.Reset.dispositions h.2.2.1
  simp [Start.cleanReset] at reset

theorem runs_what_was_asked_rejects_silent :
    ¬Start.RunsWhatWasAsked Mediation.versionNumber Start.programOf Start.environment Start.reset
        (fun (_ _ _ _ dir : String) (_ : Option String) => [("start_dir", dir)]) Start.started := by
  -- metadata that names the directory alone
  intro h
  have said := congrArg List.length (h.2.2.2.1 "a" "1" "0" "sh" "/" none)
  simp [Start.metadataOf] at said

end Linger
