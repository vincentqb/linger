module

public import Os.WorldSpec
public import Linger.Session.WorldSpec
public import Linger.App.CoreSpec.Ops
public import Linger.App.CoreCode.Serve
public import Linger.App.CoreCode.Screener
public import Linger.App.CoreCode.RemoteClient
public import Terminal.CoreCode.Ops
import all Linger.App.Proofs.Signals
import all Linger.App.Proofs.Passed.Kills

/-! # The witnesses of the headline theorems' hypotheses

A headline whose hypotheses are about a hole has a witness in `Challenge.lean`, marked
`@[witness headline]`: the existence of inputs that meet them, up to the last that mentions a hole,
so that the headline is not true only because nothing meets its hypotheses. Two headlines'
hypotheses are about a hole: `table_history`'s, of the looks linger's connection tells a table,
and `remote_table_joined`'s, of the looks it takes of a host's frames; a table's first look and
frame meets each. Four of those that rest on a world claim have a witness too, that some behaviour
meets each claim it rests on: `environment_exact`, of how a program lists its environment,
`handed_fits`, of what an exec takes, `stop_heard`, of what a signal pipe's reads hold, and
`end_heard`, of those reads and of whether a terminal's master reads its end. Each is proved here
by the behaviour or the run the kills use too; `Theorems.Solution` gathers them for
`./lake comparator`. -/

public section

namespace Linger

theorem table_history_applies :
    ∃ (evs : List App.Serve.Event) (key : App.Serve.Id) (states : List Terminal.Vt.Vt) (told :
      List (List (Option Terminal.Mediation.Clip))) (_ : ∃ ev ∈ evs, (ev.look? key).isSome),
      App.Serve.Table.Told.of Terminal.ops App.Serve.screen App.Serve.impl key evs states told :=
  App.Serve.Table.Told.applies

theorem remote_table_joined_applies :
    ∃ (evs : List App.Serve.Event) (key : App.Serve.Id) (frames : List App.Serve.Table.Frame) (_ :
      ∃ ev ∈ evs, (ev.look? key).isSome),
      App.Serve.Table.Relayed.of App.Serve.remote App.Serve.impl key evs frames :=
  App.Serve.Table.Relayed.applies

theorem environment_exact_applies :
    ∃ listed : List (List UInt8) → List (List UInt8), Os.Env.Lists listed := ⟨id, fun _ _ => rfl⟩

theorem handed_fits_applies :
    ∃ starts : List (List UInt8) → List (List UInt8) → Bool, Os.Exec.Within Os.Exec.argCap starts :=
  ⟨fun _ _ => false, fun _ _ ok => absurd ok Bool.false_ne_true⟩

theorem stop_heard_applies :
    ∃ reads : List UInt8 → List UInt8 → List (List UInt8), Os.Signal.Piped reads :=
  ⟨_, App.Signals.drained_piped⟩

theorem end_heard_applies :
    ∃ (reads : List UInt8 → List UInt8 → List (List UInt8)) (hangs : Bool → Bool),
      Os.Signal.Piped reads ∧ Linger.Session.Pty.Hangs hangs :=
  ⟨_, fun _ => true, App.Signals.drained_piped, rfl⟩

end Linger
