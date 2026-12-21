module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.JsonRpc
import all Linger.App.CoreCode.Serve
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions

/-! # `serve` speaks JSON-RPC 2.0: each call's answer at its own place

The refutations behind the kills of `serve_is_jsonrpc` whose wrong part is linger's connection
answering again a line whose one effect is its response (`reanswered`): with the answers of a
batch's first two calls traded (`traded`), `done` for each `sessions/unsubscribe` or each control
of a batch of them, or the `refused` result for each subscription's request of one
(`batchAnswered`), or `unsupported` for `initialize` at a ready connection (`initializedAgain`).
Each wrong connection reaches the states linger's does, and at a state linger's connection
reaches from a clean handshake, or from an attach open after it, the line its kill gives gets
another response than the one its calls come to (`Line.slots`, `Line.answers`), which the
line's clause refuses. -/

namespace Linger.App.Serve

open ExactJSON (Value)
open Terminal

/-! ## A line answered otherwise than its calls come to -/

/-- **A connection that answers again a line whose one effect is its response steps every state as
the step it wraps does.** -/
theorem reanswered_fst {σ : Type} (reader : ExactJSON.FromValue Method)
    (answers :
      σ → Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value)))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (reanswered reader answers step s ev).1 = (step s ev).1 := by
  unfold reanswered
  split
  · split <;> rfl
  · rfl

/-- **A connection whose one effect at a line, at a state it reaches, is a response other than the
one the line's calls come to** (`Line.answers`, the line performing nothing) does not speak
JSON-RPC 2.0. -/
theorem IsJsonRpc.rejects_response {W : Session.Wire.Codec} {J : Json}
    {valueRead : Nat → ByteArray → Except ExactJSON.ReadError Value} {M : Machine W}
    {versionNumber : String} {C : Cli} (evs : List Event) (s : M.State)
    (reached : reach M.init M.step evs = s) (read : Except ExactJSON.ReadError Value) (out : Value)
    (wrote : (M.step s (.received read)).2 = [.respond out])
    (differs :
      [out] ≠
        (respondIn J.reader read
            (Line.answers J.result (fun _ => (.done, {}))
              (Line.slots J versionNumber C.build (M.phase s) (M.subscription s) (M.watching s)
                read)
              [])).toList) :
    ¬IsJsonRpc J valueRead M versionNumber C := by
  intro h
  have k := h.2.2.2.2.1 evs
  rw [reached] at k
  obtain ⟨-, amid⟩ :=
    k read (fun _ => (.done, {})) []
      (fun _ _ _ _ _ held => by
        rw [wrote] at held
        simp at held)
      (fun _ _ _ =>
        ⟨fun held => by
          rw [wrote] at held
          simp at held, fun held => by
          rw [wrote] at held
          simp at held⟩)
      (by
        rw [wrote]
        exact List.Perm.refl _)
  have same := amid (fun _ => []) fun _ _ held => by cases held
  simp only [Responses.amid, List.foldl_nil, wrote, responses, tickets, List.filterMap_cons,
    List.filterMap_nil] at same
  exact differs same

/-- The ready state leanvim's handshake leaves. -/
abbrev handshaken : State :=
  ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec)

/-- `initialized` and `sessions/unsubscribe` of the subscription 9, as the requests 1 and 2, in a
batch. -/
def tradedLine : Except ExactJSON.ReadError Value :=
  .ok
    (.array
      #[request (.integer 1) "initialized" (.table #[]),
        request (.integer 2) "sessions/unsubscribe" (Subscription.json ⟨.integer 9⟩)])

/-- `sessions/unsubscribe` of the subscription 9, as the request 1, alone in a batch. -/
def dropLine : Except ExactJSON.ReadError Value :=
  .ok (.array #[request (.integer 1) "sessions/unsubscribe" (Subscription.json ⟨.integer 9⟩)])

/-- `session/input` of the key `a`, for the attach 2, as the request 1, alone in a batch. -/
def typedBatch : Except ExactJSON.ReadError Value :=
  .ok
    (.array
      #[request (.integer 1) "session/input"
          (Keys.json { data := Base64.encode [97], subscription := .integer 2 })])

/-- leanvim's `initialize` again, as the request 3, alone on its line. -/
def initializeAgain : Except ExactJSON.ReadError Value :=
  .ok
    (request (.integer 3) "initialize"
      ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
         protocolVersion := protocolVersion } :
          Initialize).json)

/-- `sessions/subscribe`, as the request 1, alone in a batch. -/
def subscribeBatch : Except ExactJSON.ReadError Value :=
  .ok (.array #[request (.integer 1) "sessions/subscribe" (.table #[])])

/-- **A connection that trades the answers of a batch's first two calls** answers `initialized`
and `sessions/unsubscribe` of nothing open, after a clean handshake, each with the other's
refusal. -/
theorem IsJsonRpc.rejects_traded :
    ¬IsJsonRpc json ExactJSON.Value.read (Machine.traded impl json) Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    tradedLine
    (.array
      #[ExactJSON.RPC.response (.integer 1) (.error noSuchSubscription),
        ExactJSON.RPC.response (.integer 2) (.error (refused alone))])
    rfl
    (by
      change
        ([_] : List Value) ≠
          [.array
              #[ExactJSON.RPC.response (.integer 1) (.error (refused alone)),
                ExactJSON.RPC.response (.integer 2) (.error noSuchSubscription)]]
      decide)

/-- **A connection that answers `done` each `sessions/unsubscribe` of a batch of them** answers so,
after a clean handshake, one of nothing open. -/
theorem IsJsonRpc.rejects_unsubscribedDone :
    ¬IsJsonRpc json ExactJSON.Value.read (Machine.unsubscribedDone impl json)
        Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    dropLine (.array #[ExactJSON.RPC.response (.integer 1) (.ok (json.result .done {}))]) rfl
    (by
      change
        ([_] : List Value) ≠
          [.array #[ExactJSON.RPC.response (.integer 1) (.error noSuchSubscription)]]
      decide)

/-- **A connection that answers `done` each control of a batch of them** answers so, at a writable
attach open, keys a batch may not hold. -/
theorem IsJsonRpc.rejects_controlsDone :
    ¬IsJsonRpc json ExactJSON.Value.read (Machine.controlsDone impl json) Mediation.versionNumber
        cli :=
  IsJsonRpc.rejects_response (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
    ({ stage := .ready protocolVersion, clientName := "leanvim",
       watches := [(.integer 2, .stream false {} [] (.near {}))], queue := [.watch (.integer 2)] } :
      StateRec)
    ((reach_states State.init (reanswered_fst _ _ step) _).trans reach_stream) typedBatch
    (.array #[ExactJSON.RPC.response (.integer 1) (.ok (json.result .done {}))]) rfl
    (by
      change
        ([_] : List Value) ≠
          [.array #[ExactJSON.RPC.response (.integer 1) (.error (refused controlAlone))]]
      decide)

/-- **A connection that answers `initialize` at a ready connection with `unsupported`** answers so
leanvim's `initialize` again, after a clean handshake, where it is refused as answered already. -/
theorem IsJsonRpc.rejects_unsupportedAgain :
    ¬IsJsonRpc json ExactJSON.Value.read (Machine.unsupportedAgain impl json.reader)
        Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    initializeAgain (ExactJSON.RPC.response (.integer 3) (.error unsupported)) rfl
    (by
      change
        ([_] : List Value) ≠
          [ExactJSON.RPC.response (.integer 3) (.error (refused alreadyInitialized))]
      decide)

/-- **A connection that answers each subscription's request of a batch of them with the `refused`
result** answers so, after a clean handshake, `sessions/subscribe` in a batch, which is refused as
no message of its own. -/
theorem IsJsonRpc.rejects_asAlone :
    ¬IsJsonRpc json ExactJSON.Value.read (Machine.asAlone impl json) Mediation.versionNumber cli :=
  IsJsonRpc.rejects_response cleanHandshake handshaken
    ((reach_states State.init (reanswered_fst _ _ step) cleanHandshake).trans reach_cleanHandshake)
    subscribeBatch (.array #[ExactJSON.RPC.response (.integer 1) (.ok (json.result .refused {}))])
    rfl
    (by
      change
        ([_] : List Value) ≠
          [.array #[ExactJSON.RPC.response (.integer 1) (.error (refused alone))]]
      decide)

end Linger.App.Serve
