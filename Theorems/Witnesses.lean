module

public import Linger.App.CoreCode.Serve
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreSpec
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Serve
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Display.CoreCode.Listing
import all Terminal.CoreCode.Render
import all Linger.Selector.Proofs.Picker
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Names
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
import Linger.Target.Proofs.Name
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt

/-! # The witnesses of the headline theorems' hypotheses

A headline whose hypotheses are about a hole has a witness in `Challenge.lean`, marked
`@[witness headline]`: the existence of inputs that meet them, up to the last that mentions a hole,
so that the headline is not true only because nothing meets its hypotheses. Each is proved here of
the implementation, by inputs the kills use too; `Theorems.Solution` gathers them for
`./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem input_unrecorded_applies :
    ∃ (_ : Session.Origin Vt.Vt) (evs : List Session.Event) (evs' : List Session.Event) (_ :
      ∀ (ev : Session.Event), ev ∈ evs → Session.Framed Session.Wire.encode ev),
      Session.Typed Session.Wire.encode evs evs' :=
  ⟨.boot (Vt.Vt.init 1 1) [] [], [], [], by simp, .nil⟩

theorem table_follows_applies :
    ∃ (s : App.Serve.State) (version : String), s.phase = App.Serve.Phase.ready version :=
  ⟨({ stage := .ready "1" } : App.Serve.StateRec), "1", rfl⟩

theorem controls_reach_applies :
    ∃ (s : App.Serve.State) (version : String), s.phase = App.Serve.Phase.ready version :=
  ⟨({ stage := .ready "1" } : App.Serve.StateRec), "1", rfl⟩

end Linger
