module

public import Linger.Session.CoreSpec
public import Linger.App.CoreSpec
public import Os.WorldSpec
public import Linger.Session.CoreCode.Names
public import Linger.Target.CoreCode.Name
public import Linger.Target.CoreCode.Remote
public import Linger.Session.WorldSpec
public import Linger.Import.CoreCode.Resurrect
public import Linger.Session.CoreCode.Claim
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
import all Linger.App.Proofs.Owner
import all Linger.App.Proofs.Names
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

theorem names_one_to_one
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) :
    App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename Names.Rename.plan
      Names.call Names.entryFile Names.entryName Name.check Name.accept Remote.targetValid
      Remote.targetArgs Remote.checkHosts := App.names_one_to_one_holds placed noReplace

theorem names_one_to_one_rejects_stale :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolveStale Names.nameOf Names.claim Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.accept
            Remote.targetValid Remote.targetArgs Remote.checkHosts := by
  intro h
  -- `x` renamed `y`: the stale resolution still reaches it by `x`
  have wf : Names.Wf [("y", "x")] := by simp [Names.Wf]
  have :=
    ((h App.placeNew App.placeNew_noReplace).1 [("y", "x")] wf "x" "y" "x").1 (by decide)
      (by decide)
  exact absurd this (by decide)

theorem names_one_to_one_rejects_reid :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.renameReid
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.accept
            Remote.targetValid Remote.targetArgs Remote.checkHosts := by
  intro h
  have valid : Name.check "a" = some "a" :=
    (Name.check_eq_some_iff "a" "a").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have found : Names.resolve [] "a" = some "a" := by rw [Names.resolve_nil, valid]
  have moved :=
    ((h App.placeNew App.placeNew_noReplace).2.2.1 [] (by simp [Names.Wf]) "a" "b" "a" found
        (by decide) (by decide)).2.1
  have : Names.resolve (Names.renameReid [] "a" "b" "a") "b" = some "b" := by
    simp [Names.renameReid, Names.resolve]
  rw [this] at moved
  exact absurd moved (by decide)

theorem names_one_to_one_rejects_self :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claimSelf Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.accept
            Remote.targetValid Remote.targetArgs Remote.checkHosts := by
  intro h
  -- `n` renamed `x`, so `n` leads nowhere; a start that took `n` for the ID would share it
  have unnamed : Names.resolve [("x", "n")] "n" = none := by simp [Names.resolve, List.lookup_cons]
  have fresh : Names.Fresh ".a" := ⟨['a'], rfl, by simp, by decide⟩
  have :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.1 [("x", "n")] (by simp [Names.Wf]) "n" ".a"
        unnamed fresh (by decide)).2.1
  simp [Names.claimSelf, Names.resolve] at this

theorem names_one_to_one_rejects_bare :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOfBare Names.claim Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.accept
            Remote.targetValid Remote.targetArgs Remote.checkHosts := by
  intro h
  rcases (h App.placeNew App.placeNew_noReplace).2.2.2.2.1 [] ".a" ".a" rfl with mem | checked
  · simp at mem
  · have := ((Name.check_eq_some_iff ".a" ".a").mp checked).2
    exact absurd this.2.2.2 (by decide)

theorem names_one_to_one_rejects_move :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename
            (fun (_ _ _ _ : Bool) => Names.Rename.Plan.move) Names.call Names.entryFile
            Names.entryName Name.check Name.accept Remote.targetValid Remote.targetArgs
            Remote.checkHosts := by
  intro h
  have := (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.1 false true false false
  simp [Names.Rename.planOf] at this

theorem names_one_to_one_rejects_replace :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename
            Names.Rename.plan (fun (_ : Names.Op) => Names.Call.replace) Names.entryFile
            Names.entryName Name.check Name.accept Remote.targetValid Remote.targetArgs
            Remote.checkHosts := by
  intro h
  have :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.1 .create .create
        (fun p => if p = "s" then some 0 else none) "s" "s" "d" 0
        (fun p =>
          if p = "d" then (if "s" = "s" then some 0 else none)
          else if p = "s" then none else (if p = "s" then some 0 else none))
        (by simp) rfl).2
  simp [Names.Call.run] at this

theorem names_one_to_one_rejects_keyed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.keyed
            Remote.targetValid Remote.targetArgs Remote.checkHosts := by
  intro h
  have :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.1 "a b" "a b").1.mpr
      ⟨rfl, .inl ((Name.usable_iff _).mp (by decide))⟩
  revert this
  decide

theorem names_one_to_one_rejects_any_name :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName (fun s => some s)
            Name.accept Remote.targetValid Remote.targetArgs Remote.checkHosts := by
  intro h
  exact
    absurd (((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.1 "" "").mp rfl).2.1
      (by simp)

theorem names_one_to_one_rejects_any_target :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.accept
            (fun (_ : String) => true) Remote.targetArgs Remote.checkHosts := by
  intro h
  have := (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2 ""
  simp [Remote.validOf] at this

theorem names_one_to_one_rejects_any_hosts :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Names.resolve Names.nameOf Names.claim Names.rename
            Names.Rename.plan Names.call Names.entryFile Names.entryName Name.check Name.accept
            Remote.targetValid Remote.targetArgs
            (fun (hosts : List String) => (.ok hosts : Except String (List String))) := by
  intro h
  have twice :=
    (((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.1 ["a", "a"] ["a", "a"]).mp
        rfl).2.1
  simp at twice

theorem one_owner (grant : Claim.State → Nat → Nat → Bool) (exclusive : Claim.Exclusive grant) :
    App.OneOwner grant Claim.enters Start.plan Start.result Start.proceeds Start.answer
      Import.Resurrect.listed Import.Resurrect.adopt Import.Resurrect.checkpoint
      Session.Locks.release := App.one_owner_holds grant exclusive

theorem one_owner_rejects_socket :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (fun (socket _ : Bool) => socket) Start.plan Start.result
            Start.proceeds Start.answer Import.Resurrect.listed Import.Resurrect.adopt
            Import.Resurrect.checkpoint Session.Locks.release := by
  intro h
  -- process 1 takes socket 1 and acts on lease (1, 3); process 2 takes socket 2 and checkpoint 3
  let s1 : Claim.State := { Claim.initial with locks := Claim.put Claim.initial.locks 1 (some 1) }
  let s2 : Claim.State := { s1 with active := Claim.put s1.active 1 (some ⟨1, 3⟩) }
  let s3 : Claim.State := { s2 with locks := Claim.put s2.locks 2 (some 2) }
  let s4 : Claim.State := { s3 with locks := Claim.put s3.locks 3 (some 2) }
  let s5 : Claim.State := { s4 with active := Claim.put s4.active 2 (some ⟨2, 3⟩) }
  have reached : Claim.Reachable App.freeGrant (fun (socket _ : Bool) => socket) s5 :=
    ((((Claim.Reachable.initial.next (.acquire _ 1 1 rfl)).next (.enter _ 1 ⟨1, 3⟩ rfl rfl)).next
              (.acquire _ 2 2 rfl)).next
          (.acquire _ 2 3 rfl)).next
      (.enter _ 2 ⟨2, 3⟩ rfl rfl)
  have same :=
    (h _ App.freeGrant_exclusive).1 s5 reached 1 2 3 ⟨1, 3⟩ ⟨2, 3⟩ rfl rfl (.inr rfl) (.inr rfl)
  exact absurd same (by decide)

theorem one_owner_rejects_take :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters (fun (_ _ : Bool) => Start.Plan.take) Start.result
            Start.proceeds Start.answer Import.Resurrect.listed Import.Resurrect.adopt
            Import.Resurrect.checkpoint Session.Locks.release := by
  intro h
  -- a plan that takes a name a live session holds
  have taken := (h _ App.freeGrant_exclusive).2.1 true false
  simp [Start.planOf] at taken

theorem one_owner_rejects_saved :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters Start.plan
            (fun (live _ : Bool) (fails : Option Spawn.Failure) => Start.result live false fails)
            Start.proceeds Start.answer Import.Resurrect.listed Import.Resurrect.adopt
            Import.Resurrect.checkpoint Session.Locks.release := by
  intro h
  -- the wrong start takes the name a saved session holds
  have taken := (h _ App.freeGrant_exclusive).2.2.1 false true none
  simp [App.result_expected, Start.expected, Start.planOf] at taken

theorem one_owner_rejects_proceed :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters Start.plan Start.result (fun (_ : Bool) => true)
            Start.answer Import.Resurrect.listed Import.Resurrect.adopt Import.Resurrect.checkpoint
            Session.Locks.release := by
  intro h
  have taken :=
    Start.Reachable.step (proceeds := fun (_ : Bool) => true) (answer := Start.answer) .init
      (.commandTakes {} rfl rfl)
  have ran := Start.Reachable.step taken (.daemonDecides _ rfl rfl true)
  exact
    absurd (((h _ App.freeGrant_exclusive).2.2.2.1 _ ran).2 (by simp [Start.answer_command]))
      (by decide)

theorem one_owner_rejects_started :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters Start.plan Start.result Start.proceeds
            (fun (_ _ : Bool) => Start.Answer.started) Import.Resurrect.listed
            Import.Resurrect.adopt Import.Resurrect.checkpoint Session.Locks.release := by
  intro h
  have taken :=
    Start.Reachable.step (proceeds := Start.proceeds) (answer := fun (_ _ : Bool) =>
      Start.Answer.started) .init (.commandTakes {} rfl rfl)
  exact absurd (((h _ App.freeGrant_exclusive).2.2.2.1 _ taken).1 rfl) (by decide)

theorem one_owner_rejects_never :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters Start.plan Start.result Start.proceeds Start.answer
            (fun (_ : Session.Records) (_ : List Import.Resurrect.Pane) =>
              ([] : List Import.Resurrect.Pane))
            Import.Resurrect.adopt Import.Resurrect.checkpoint Session.Locks.release := by
  intro h
  -- a pane no record holds, which a listing of nothing leaves out
  have offered :=
    (h _ App.freeGrant_exclusive).2.2.2.2.1 ⟨[], [], [], [], [], []⟩
      [{ name := "a", dir := "", line := 0 }]
  simp [Session.Records.holds] at offered

theorem one_owner_rejects_overwrite :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters Start.plan Start.result Start.proceeds Start.answer
            Import.Resurrect.listed
            (fun (_ : Session.Records) (pane : Import.Resurrect.Pane) (contents : Option String) =>
              some (Import.Resurrect.checkpoint pane contents))
            Import.Resurrect.checkpoint Session.Locks.release := by
  intro h
  -- a record that holds the pane's name, which the wrong adoption overwrites
  have written :=
    (h _ App.freeGrant_exclusive).2.2.2.2.2.1 ⟨["a"], [], [], [], [], []⟩
      { name := "a", dir := "", line := 0 } none
  simp [Session.Records.holds] at written

theorem one_owner_rejects_kept :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Claim.enters Start.plan Start.result Start.proceeds Start.answer
            Import.Resurrect.listed Import.Resurrect.adopt Import.Resurrect.checkpoint
            (fun (records : Session.Records) (_ : String) => records) := by
  intro h
  -- the lock of a name no record holds, which a release that keeps everything keeps
  have kept :=
    congrArg Session.Records.locks
      ((h _ App.freeGrant_exclusive).2.2.2.2.2.2
        { sockets := [], checkpoints := [], endings := [], locks := ["a"] } "a")
  simp [Session.Locks.releaseOf, Session.Records.holds] at kept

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
