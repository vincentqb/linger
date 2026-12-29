module

public import Os.WorldSpec
public import Linger.Session.WorldSpec
public import Linger.App.CoreSpec.Ops
public import Linger.App.CoreCode.Serve
public import Linger.App.CoreCode.Screener
public import Linger.App.CoreCode.RemoteClient
public import Terminal.CoreCode.Ops
public import Linger.Session.CoreSpec.Hold
public import Linger.Session.CoreSpec.Laws
public import Linger.Session.CoreCode.Attach
public import Linger.Session.CoreCode.Hold
import all Linger.Session.Proofs.Hold
import Linger.Session.Proofs.Laws
import all Linger.App.Proofs.Signals
import all Linger.App.Proofs.Passed.Kills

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

theorem workers_cost_nothing_applies :
    ∃ (V Plan : Type) (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
      (s₀ : M.State) (heard : List Session.Hold.Event) (_ : (M.unpack base).map Prod.fst = some s₀),
      Session.Hold.AllHonest M Session.eventNotes s₀ (Session.Hold.Ledger.begin exe own base) heard :=
  Session.Hold.workers_cost_nothing_applies_holds

theorem typed_arrives_applies :
    ∃ (read : List UInt8 → List UInt8) (_ : Os.Channel.Kept read) (mode : Session.Mode) (cols rows :
      UInt32) (events : List Session.Attach.Event) (_exe : String) (_own : Bool) (_base : ByteArray)
      (heard : List Session.Hold.Event) (line taken : Nat),
      Session.Laws.Carried Session.attach read mode cols rows events heard line taken :=
  Session.Laws.typedArrives_applies Session.attach

theorem views_true_applies :
    ∃ (V Plan : Type) (M : Session.Machine V Plan) (exe : String) (own : Bool) (base : ByteArray)
      (s₀ : M.State) (heard : List Session.Hold.Event) (_here : String) (_ :
      (M.unpack base).map Prod.fst = some s₀),
      Session.Hold.AllHonest M Session.eventNotes s₀ (Session.Hold.Ledger.begin exe own base) heard :=
  Session.Laws.viewsTrue_applies Session.eventNotes Session.Hold.counting .empty (0 : Nat) rfl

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
