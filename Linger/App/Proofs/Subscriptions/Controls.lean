module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Screen
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Json
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Subscriptions
import all Linger.App.Proofs.Subscriptions.Watches
import all Linger.App.Proofs.Subscriptions.Tables
import all Linger.App.Proofs.Table
import all Linger.Session.CoreCode.Wire
import all Linger.Session.Proofs.Wire

/-! # Subscriptions are exact: what a connection gets wrong of its controls

The refutations behind the kills of `subscriptions_exact` whose wrong part is linger's connection
with one way it steps an attach's or a table's controls made wrong (`Machine`): their keys and
sizes, the parting of their connection, their host's answers, and the requests that open a watch of
a host's session. Each holds of a state linger's connection reaches from a clean handshake,
`session/attach` or `session/table` and what followed it, which the wrong connection reaches too,
and of the event its kill gives. -/

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
open Terminal

/-! ## The controls a wrong connection picks -/

/-- `session/input` is the occasion of its keys (`.input`) of the watch it names. -/
theorem occasion?_typing (n key : Id) (data : String) :
    (typing n key data).occasion? = some (.input, key) := by
  simp only [typing, Event.occasion?, Watch.Occasion.control?, (typing_line n key data).1]
  simp [Keys.json, member?_tableOf, List.lookup, Id.of_value]

/-- `session/resize` of a subscription is the occasion of its size (`.resize`) of the watch it
names. -/
theorem occasion?_sizing (n key : Id) (cols rows : Nat) :
    (sizing n key cols rows).occasion? = some (.resize, key) := by
  simp only [sizing, Event.occasion?, Watch.Occasion.control?, (sizing_line n key cols rows).1]
  simp [Sized.json, member?_tableOf, List.lookup, Id.of_value]

/-- **A line whose request object's method is no control's is the occasion of no watch.** -/
theorem isOn_request (o : Watch.Occasion) {v : Value} {asked : Option Id} {method : String}
    {params : Value} (h : ExactJSON.RPC.request? v = some (asked, method, params))
    (input : method ≠ "session/input") (resize : method ≠ "session/resize") :
    Event.isOn o (.received (.ok v)) = false := by
  have unread : Watch.Occasion.control? v = none := by
    simp only [Watch.Occasion.control?, h]
    split
    · simp only [input, resize, ↓reduceIte]
    · rfl
  simp only [Event.isOn, Event.occasion?, unread]

/-- A clean handshake is the occasion of no watch. -/
theorem cleanHandshake_avoids (o : Watch.Occasion) :
    cleanHandshake.all (fun ev => !Event.isOn o ev) = true := by
  simp only [cleanHandshake, List.all_cons, List.all_nil,
    isOn_request o (request?_initialize (.integer 1) _) (by simp) (by simp),
    isOn_request o request?_initialized (by simp) (by simp), Bool.not_false, Bool.and_true]

/-- `session/table` is the occasion of no watch. -/
theorem tableLine_isOn (o : Watch.Occasion) : Event.isOn o tableLine = false :=
  isOn_request o (request?_request (.integer 2) "session/table" _) (by simp) (by simp)

/-- `session/attach` of a host's session is the occasion of no watch. -/
theorem farAttachLine_isOn (o : Watch.Occasion) : Event.isOn o farAttachLine = false :=
  isOn_request o (request?_request (.integer 2) "session/attach" _) (by simp) (by simp)

/-- A size of 1 by 1 is one `serve` takes. -/
theorem sizable_one : Sizable 1 1 := by
  unfold Sizable; decide

/-- A size of 0 by 1 is past what `serve` takes. -/
theorem unsizable_zero : ¬Sizable 0 1 := by
  unfold Sizable; decide

/-- Keys of some byte go as some message. -/
theorem inputs_ne_nil {chunks : List (List UInt8)} {b : UInt8} {bytes : List UInt8}
    (flat : chunks.flatten = b :: bytes) : chunks.map Session.Wire.Msg.input ≠ [] := by
  cases chunks with
  | nil => simp at flat
  | cons chunk chunks => simp

/-- `partedEnds` steps every event but a parting as the step it wraps does. -/
theorem partedEnds_off {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event)
    (off : ev.isOn .parting = false) : partedEnds step s ev = step s ev := by
  cases ev <;>
    first
    | rfl
    | simp [Event.isOn, Event.occasion?] at off

/-- The target `a@h` names the session `a`. -/
theorem targetSession_ah : targetSession "a@h" = "a" := by
  unfold targetSession String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

/-- **`hostless` reaches over a clean handshake the state the step it wraps reaches.** -/
theorem hostless_handshake (a : Watch.Opener) :
    reach State.init (hostless a step) cleanHandshake = reach State.init step cleanHandshake := by
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp only [hostless, request?_initialize]
    cases a <;> simp [Watch.Opener.method]
  · simp only [hostless, request?_initialized]

/-- The params that name `a@h`, taken for the session of this host before the `@`, name `a`. -/
theorem hostlessParams_ah :
    hostlessParams (.tableOf [("name", .string "a@h")]) = .tableOf [("name", .string "a")] := by
  rw [tableOf_one "name" (.string "a@h")]
  simp only [hostlessParams, ExactJSON.Members.toList, List.map_cons, List.map_nil,
    targetSession_ah]

/-- **`session/table` of `a@h` taken for a session of this host** asks for the table of `a`, as
`tableLine` does. -/
theorem hostless_tabling (s : State) :
    hostless .table step s
        (.received (.ok (request (.integer 2) "session/table" (Tabling.json ⟨"a@h", none⟩)))) =
      step s tableLine := by
  have params : Tabling.json ⟨"a@h", none⟩ = .tableOf [("name", .string "a@h")] := rfl
  rw [params]
  simp only [hostless, request?_request, Watch.Opener.method, ↓reduceIte, hostlessParams_ah]
  rfl

/-- **`session/attach` of `a@h` taken for a session of this host** attaches to `a`, as
`attachLine` does. -/
theorem hostless_attaching (s : State) :
    hostless .attach step s
        (.received
          (.ok (request (.integer 2) "session/attach" (Attaching.json ⟨none, "a@h", none⟩)))) =
      step s attachLine := by
  have params : Attaching.json ⟨none, "a@h", none⟩ = .tableOf [("name", .string "a@h")] := rfl
  rw [params]
  simp only [hostless, request?_request, Watch.Opener.method, ↓reduceIte, hostlessParams_ah]
  rfl

/-! ## What linger's connection reaches -/

/-- linger's connection after a clean handshake with the table `2` of the session `a` open on
`blankGrid`, its subscriber told no grid, the table's turn queued, and its link awaiting its
daemon's confirmation of the controls `near`. -/
def tableAwaiting (near : Near) : StateRec :=
  { stage := .ready protocolVersion, clientName := "leanvim",
    watches := [(.integer 2, .table false 0 none blankGrid {} {} (.near near))],
    queue := [.watch (.integer 2)] }

/-- **A size of the table `2` that its link has room for goes to its daemon**, the link awaiting
its confirmation (`Near.took`). -/
theorem step_tableAwaiting (near : Near) (room : (near.fenced ++ near.waiting).length < awaitCap) :
    (step (tableAwaiting near) (sizing (.integer 3) (.integer 2) 1 1)).1 =
      tableAwaiting (near.took (.integer 3) false) := by
  have frames : sizeFrames 1 1 = .ok [.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32] :=
    sizeFrames_sizable sizable_one
  have conversed :
    converse (tableAwaiting near) (some (some (.integer 3))) (.integer 2) false (sizeFrames 1 1) =
      (tableAwaiting (near.took (.integer 3) false),
        [.relay (.integer 2) (some (.integer 3))
            ([.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32] ++ near.fence)],
        .stream) := by
    rw [frames,
      converse_local (tableAwaiting near) (some (some (.integer 3))) (.integer 2)
        [.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32]
        (.table false 0 none blankGrid {} {} (.near near)) near
        (by simp [State.watching, tableAwaiting]) rfl rfl]
    dsimp only [fence]
    rw [ite_eq_right (List.cons_ne_nil _ _), ite_eq_left room]
    rfl
  rw [step_sizing_streams _ protocolVersion rfl _ _ 1 1 _ _ conversed]

/-- **Sizes of the table `2` that its link has room for each go to its daemon**: once one is in
flight, each later one waits behind it. -/
theorem reach_tableAwaiting (j k : Nat) (room : j + k < awaitCap) :
    reach
        (tableAwaiting
          { fenced := [{ asker := .integer 3, keys := false }],
            waiting := List.replicate j { asker := .integer 3, keys := false } })
        step (List.replicate k (sizing (.integer 3) (.integer 2) 1 1)) =
      tableAwaiting
        { fenced := [{ asker := .integer 3, keys := false }],
          waiting := List.replicate (j + k) { asker := .integer 3, keys := false } } := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show reach (step (tableAwaiting _) (sizing (.integer 3) (.integer 2) 1 1)).1 step _ = _
    rw [step_tableAwaiting _
        (by
          simp only [List.length_append, List.length_singleton, List.length_replicate]
          omega)]
    have took :
      ({ fenced := [{ asker := .integer 3, keys := false }],
         waiting := List.replicate j { asker := .integer 3, keys := false } } :
              Near).took
          (.integer 3) false =
        { fenced := [{ asker := .integer 3, keys := false }],
          waiting := List.replicate (j + 1) { asker := .integer 3, keys := false } } := by
      simp [Near.took, List.replicate_succ']
    rw [took, ih (j + 1) (by omega), show j + 1 + k = j + (k + 1) by omega]

/-- The controls the table `2`'s link awaits once it took as many as it takes, `awaitCap`, each the
request `3`'s: the first fenced and the rest waiting. -/
def fullNear : Near :=
  { fenced := [{ asker := .integer 3, keys := false }],
    waiting := List.replicate 63 { asker := .integer 3, keys := false } }

/-- **A table's link that awaits as many controls as it takes**: after `awaitCap` sizes of the
table `2`, its daemon has yet to confirm every one (`fullNear`). -/
theorem reach_tableFull :
    reach State.init step
        (cleanHandshake ++
          [tableLine, .tabled (.integer 2) { grid := blankGrid },
            sizing (.integer 3) (.integer 2) 1 1] ++
          List.replicate 63 (sizing (.integer 3) (.integer 2) 1 1)) =
      tableAwaiting fullNear := by
  rw [reach_append, reach_fenced]
  exact reach_tableAwaiting 0 63 (by decide)

/-- linger's connection after a clean handshake with the writable attach `2` of the session `a` of
the host `host` open, having shown nothing, its bridge awaiting its host's answers of the controls
`awaiting`. -/
def streamAwaiting (host : String) (awaiting : List Awaiting) : StateRec :=
  { stage := .ready protocolVersion, clientName := "leanvim",
    watches := [(.integer 2, .stream false {} [] (.far { host, awaiting }))],
    queue := [.watch (.integer 2)] }

/-- **A size of the attach `2` that its bridge has room for is forwarded to its host**, the bridge
awaiting the one request it became. -/
theorem step_streamAwaiting (host : String) (awaiting : List Awaiting)
    (room : (awaiting.map (·.owed)).sum + 1 ≤ awaitCap) :
    (step (streamAwaiting host awaiting) (sizing (.integer 3) (.integer 2) 1 1)).1 =
      streamAwaiting host (awaiting ++ [{ asker := .integer 3, owed := 1 }]) := by
  have frames : sizeFrames 1 1 = .ok [.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32] :=
    sizeFrames_sizable sizable_one
  have conversed :
    converse (streamAwaiting host awaiting) (some (some (.integer 3))) (.integer 2) false
        (sizeFrames 1 1) =
      (streamAwaiting host (awaiting ++ [{ asker := .integer 3, owed := 1 }]),
        [.forward (.integer 2) (some (.integer 3)) [.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32]],
        .stream) := by
    rw [frames,
      converse_far (streamAwaiting host awaiting) (some (some (.integer 3))) (.integer 2)
        [.resize (1 : Nat).toUInt32 (1 : Nat).toUInt32]
        (.stream false {} [] (.far { host, awaiting })) { host, awaiting }
        (by simp [State.watching, streamAwaiting]) rfl rfl]
    dsimp only [forward]
    rw [ite_eq_right (List.cons_ne_nil _ _), ite_eq_left (by simpa using room)]
    rfl
  rw [step_sizing_streams _ protocolVersion rfl _ _ 1 1 _ _ conversed]

/-- **Sizes of the attach `2` that its bridge has room for are each forwarded**, the bridge
awaiting the one request each became. -/
theorem reach_streamAwaiting (host : String) (j k : Nat) (room : j + k ≤ awaitCap) :
    reach (streamAwaiting host (List.replicate j { asker := .integer 3, owed := 1 })) step
        (List.replicate k (sizing (.integer 3) (.integer 2) 1 1)) =
      streamAwaiting host (List.replicate (j + k) { asker := .integer 3, owed := 1 }) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show reach (step (streamAwaiting _ _) (sizing (.integer 3) (.integer 2) 1 1)).1 step _ = _
    rw [step_streamAwaiting _ _ (by simpa using (by omega : j + 1 ≤ awaitCap))]
    rw [← List.replicate_succ', ih (j + 1) (by omega), show j + 1 + k = j + (k + 1) by omega]

/-- The bridge of the attach `2` of the session `a` of the host `host` once it awaits as many
requests as it takes, `awaitCap`, each the one of a size of the request `3`. -/
def fullFar (host : String) : Far :=
  { host, awaiting := List.replicate 64 { asker := .integer 3, owed := 1 } }

/-- **A bridge that awaits as many requests as it takes**: after `awaitCap` sizes of the attach `2`
of a host's session, its host has yet to answer every one (`fullFar`). -/
theorem reach_streamFull (host : String) (named : targetHost "a@h" = some host) :
    reach State.init step
        (cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}] ++
          List.replicate 64 (sizing (.integer 3) (.integer 2) 1 1)) =
      streamAwaiting host (fullFar host).awaiting := by
  rw [reach_append, reach_farStream host named]
  exact reach_streamAwaiting host 0 64 (by decide)

/-! ## A detach that ends nothing -/

/-- `detachKept` steps a request alone of a call that is no `session/detach` of a subscription as
the step it wraps does. -/
theorem detachKept_asked {σ D : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (other : ∀ key, m ≠ .«session/detach» none (some key)) :
    detachKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [detachKept, asked, read]
  cases m with
  | «session/detach» name? subscription? =>
    cases name? with
    | none =>
      cases subscription? with
      | none => rfl
      | some key => exact absurd rfl (other key)
    | some name => rfl
  | _ => rfl

/-- `detachKept` steps a notification as the step it wraps does. -/
theorem detachKept_notified {σ D : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (method : String) (params : Value)
    (asked : ExactJSON.RPC.request? v = some (none, method, params)) :
    detachKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [detachKept, asked]

/-- **`detachKept` reaches over a clean handshake and `session/attach` the state the step it wraps
reaches.** -/
theorem detachKept_attach :
    reach State.init (detachKept (D := Session.wire.D) Method.reader State.watching step)
        (cleanHandshake ++ [attachLine]) =
      reach State.init step (cleanHandshake ++ [attachLine]) := by
  have read :
    Method.reader.fromValue? (.tableOf [("session/attach", .tableOf [("name", .string "a")])]) =
      .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, attachLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact
      congrArg Prod.fst
        (detachKept_asked _ _ _ s _ _ _ _ _ (request?_initialize _ _) (read_initialize _) fun _ e =>
          by cases e)
  · exact congrArg Prod.fst (detachKept_notified _ _ _ s _ _ _ request?_initialized)
  · exact
      congrArg Prod.fst
        (detachKept_asked _ _ _ s _ _ _ _ _ (request?_request _ _ _) read fun _ e => by cases e)

/-- **`detachKept` keeps the state on `session/detach` of the subscription of a watch held.** -/
theorem detachKept_held {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (n key : Id) (held : (watching s key).isSome) :
    (detachKept Method.reader watching step s (detaching n key)).1 = s := by
  simp only [detaching, detachKept, (detaching_line n key).1, (detaching_line n key).2, held,
    ↓reduceIte]

/-! ## An unsubscribe that ends nothing -/

/-- `unsubscribeKept` steps a request alone of a call that is no `sessions/unsubscribe` as the step
it wraps does. -/
theorem unsubscribeKept_asked {σ D : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (id : Id) (method : String) (params : Value) (m : Method)
    (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (other : ∀ key, m ≠ .«sessions/unsubscribe» key) :
    unsubscribeKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [unsubscribeKept, asked, read]
  cases m with
  | «sessions/unsubscribe» key => exact absurd rfl (other key)
  | _ => rfl

/-- `unsubscribeKept` steps a notification as the step it wraps does. -/
theorem unsubscribeKept_notified {σ D : Type} (reader : ExactJSON.FromValue Method)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ) (v : Value)
    (method : String) (params : Value)
    (asked : ExactJSON.RPC.request? v = some (none, method, params)) :
    unsubscribeKept reader watching step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [unsubscribeKept, asked]

/-- **`unsubscribeKept` reaches over a clean handshake and `session/attach` the state the step it
wraps reaches.** -/
theorem unsubscribeKept_attach :
    reach State.init (unsubscribeKept (D := Session.wire.D) Method.reader State.watching step)
        (cleanHandshake ++ [attachLine]) =
      reach State.init step (cleanHandshake ++ [attachLine]) := by
  have read :
    Method.reader.fromValue? (.tableOf [("session/attach", .tableOf [("name", .string "a")])]) =
      .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, attachLine, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact
      congrArg Prod.fst
        (unsubscribeKept_asked _ _ _ s _ _ _ _ _ (request?_initialize _ _) (read_initialize _)
          fun _ e => by cases e)
  · exact congrArg Prod.fst (unsubscribeKept_notified _ _ _ s _ _ _ request?_initialized)
  · exact
      congrArg Prod.fst
        (unsubscribeKept_asked _ _ _ s _ _ _ _ _ (request?_request _ _ _) read fun _ e => by
          cases e)

/-- **`unsubscribeKept` keeps the state on `sessions/unsubscribe` of a watch held.** -/
theorem unsubscribeKept_held {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (n key : Id) (held : (watching s key).isSome) :
    (unsubscribeKept Method.reader watching step s (unsubscribingFrom n key)).1 = s := by
  simp only [unsubscribingFrom, unsubscribeKept, (unsubscribing_line n key).1,
    (unsubscribing_line n key).2, held, ↓reduceIte]

/-! ## Key events typed as bytes -/

/-- A press of the left button that carries its column in pixels and not its row. -/
def halfPixel : Stroke := .mouse "press" none "left" 0 none 0 none (some 0) none

/-- `halfPixel` names no event (`Stroke.events?`): it carries one of its pixels alone. -/
theorem halfPixel_unread : Stroke.events? [halfPixel] = none := by
  simp [Stroke.events?, Stroke.event?, Stroke.pixels?, halfPixel]

/-- `keysTyped` steps a line of a call other than `session/keys` as the step it wraps does. -/
theorem keysTyped_other {σ : Type} (reader : ExactJSON.FromValue Method)
    (step : σ → Event → σ × List Effect) (s : σ) (v : Value) {asked : Option Id} {method : String}
    {params : Value} (got : ExactJSON.RPC.request? v = some (asked, method, params))
    (other : method ≠ "session/keys") :
    keysTyped reader step s (.received (.ok v)) = step s (.received (.ok v)) := by
  simp only [keysTyped, got]
  split
  · simp_all
  · rfl

/-- `keysTyped` steps `session/input` as the step it wraps does. -/
theorem keysTyped_typing {σ : Type} (reader : ExactJSON.FromValue Method)
    (step : σ → Event → σ × List Effect) (s : σ) (n key : Id) (data : String) :
    keysTyped reader step s (typing n key data) = step s (typing n key data) :=
  keysTyped_other reader step s _ (typing_line n key data).1 (by decide)

/-- `keysTyped` takes `session/keys` of key events that name none (`Stroke.events?`) as
`session/input` of no keys. -/
theorem keysTyped_unread {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (n key : Id)
    (strokes : List Stroke) (unread : Stroke.events? strokes = none) :
    keysTyped Method.reader step s (keying n key strokes) = step s (typing n key "") := by
  simp only [keying, keysTyped, (keying_line n key strokes).1, (keying_line n key strokes).2,
    unread, Option.getD_none, List.flatMap_nil]
  rfl

/-- **`keysTyped` reaches over a clean handshake the state the step it wraps reaches.** -/
theorem keysTyped_handshake :
    reach State.init (keysTyped Method.reader step) cleanHandshake =
      reach State.init step cleanHandshake := by
  refine reach_along _ _ fun s ev mem => ?_
  simp only [cleanHandshake, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact congrArg Prod.fst (keysTyped_other _ _ s _ (request?_initialize _ _) (by decide))
  · exact congrArg Prod.fst (keysTyped_other _ _ s _ request?_initialized (by decide))

/-! ## The kills -/

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {C : Cli}
  {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

/-- **An open table's keys that keep the state it had** leave its link awaiting nothing, where it
should await its daemon's confirmation of them. -/
theorem SubscriptionsExact.rejects_keepsOn_input_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .input .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .input .table State.watching step) (g :=
      step) _ (Event.isOn .input) (keepsOn_off .input .table State.watching step) _
      (by
        simp only [List.all_append, cleanHandshake_avoids, List.all_cons, List.all_nil,
          tableLine_isOn, Bool.not_false, Bool.true_and, Bool.and_true]
        rfl),
    reach_tabled] at held
  obtain ⟨chunks, flat, fenced⟩ :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (Base64.encode [97]) [97] 1 1
              (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (Base64.decode_encode [97])).1
      (.table false 0 none blankGrid {} {} (.near {})) {} rfl rfl rfl
  have kept := (fenced.2.1 (inputs_ne_nil flat) (by decide)).2
  simp [keepsOn, occasion?_typing, State.watching, Watch.kind, Watch.withLink, Near.took,
    Session.wire] at kept

/-- **The keys of an attach of a host's session that send nothing** are neither forwarded nor
refused. -/
theorem SubscriptionsExact.rejects_mutesOn_input_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .input .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held := h.2.2.1 (cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .input .stream State.watching step) (g :=
      step) _ (mutesOn_state .input .stream State.watching step) _,
    reach_farStream host named] at held
  obtain ⟨chunks, flat, forwards⟩ :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) (Base64.encode [97]) [97] 1 1
              (.ok .null) ⟨"", none⟩ ⟨none, "", none⟩).1
          (Base64.decode_encode [97])).2.1
      (.stream false {} [] (.far { host })) { host } rfl rfl rfl
  by_cases room :
    (({ host } : Far).awaiting.map (·.owed)).sum + (chunks.map Session.Wire.Msg.input).length ≤
      awaitCap
  · have sent := (forwards.2.1 (inputs_ne_nil flat) room).1
    simp [mutesOn, occasion?_typing, State.watching, Watch.kind, Session.wire] at sent
  · have sent := forwards.2.2 (inputs_ne_nil flat) (Nat.lt_of_not_ge room)
    simp [mutesOn, occasion?_typing, State.watching, Watch.kind, Session.wire] at sent

/-- **Keys of an attach not opened yet that send nothing** are not refused. -/
theorem SubscriptionsExact.rejects_mutesOn_input_attaching :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .input .attaching impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .input .attaching State.watching step) (g :=
      step) _ (mutesOn_state .input .attaching State.watching step) _,
    reach_attach] at held
  have refused :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
              ⟨"", none⟩ ⟨none, "", none⟩).1
          (by simp [Base64.decode])).2.2.2
      rfl
  simp [mutesOn, occasion?_typing, State.watching, Watch.kind, Session.wire] at refused

/-- **An open table's size that keeps the state it had** leaves its link awaiting nothing, where it
should await its daemon's confirmation of it. -/
theorem SubscriptionsExact.rejects_keepsOn_resize_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .resize .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine, .tabled (.integer 2) { grid := blankGrid }])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .resize .table State.watching step) (g :=
      step) _ (Event.isOn .resize) (keepsOn_off .resize .table State.watching step) _
      (by
        simp only [List.all_append, cleanHandshake_avoids, List.all_cons, List.all_nil,
          tableLine_isOn, Bool.not_false, Bool.true_and, Bool.and_true]
        rfl),
    reach_tabled] at held
  have kept :=
    (((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
                    ⟨"", none⟩ ⟨none, "", none⟩).2.1
                sizable_one).1
            (.table false 0 none blankGrid {} {} (.near {})) {} rfl rfl rfl).1
        (List.cons_ne_nil _ _) (by decide)).2
  simp [keepsOn, occasion?_sizing, State.watching, Watch.kind, Watch.withLink, Near.took,
    Session.wire] at kept

/-- **An open table's size past the controls its link takes that sends nothing** is not
refused. -/
theorem SubscriptionsExact.rejects_mutesOn_resize_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1] ++
        List.replicate 63 (sizing (.integer 3) (.integer 2) 1 1))
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .resize .table State.watching step) (g :=
      step) _ (mutesOn_state .resize .table State.watching step) _,
    reach_tableFull] at held
  have refused :=
    ((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
                  ⟨"", none⟩ ⟨none, "", none⟩).2.1
              sizable_one).1
          (.table false 0 none blankGrid {} {} (.near fullNear)) fullNear rfl rfl rfl).2
      (List.cons_ne_nil _ _) (by simp [fullNear, awaitCap])
  simp [mutesOn, occasion?_sizing, State.watching, tableAwaiting, Watch.kind,
    Session.wire] at refused

/-- **The size of an attach of a host's session that keeps the state it had** leaves its bridge
awaiting nothing, where it should await its host's answer. -/
theorem SubscriptionsExact.rejects_keepsOn_resize_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .resize .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held := h.2.2.1 (cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .resize .stream State.watching step) (g :=
      step) _ (Event.isOn .resize) (keepsOn_off .resize .stream State.watching step) _
      (by
        simp only [List.all_append, cleanHandshake_avoids, List.all_cons, List.all_nil,
          farAttachLine_isOn, Bool.not_false, Bool.true_and, Bool.and_true]
        rfl),
    reach_farStream host named] at held
  have kept :=
    (((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
                    ⟨"", none⟩ ⟨none, "", none⟩).2.1
                sizable_one).2.1
            (.stream false {} [] (.far { host })) { host } rfl rfl rfl).1
        (List.cons_ne_nil _ _) (by simp [awaitCap])).2
  simp [keepsOn, occasion?_sizing, State.watching, Watch.kind, Watch.withLink, Session.wire] at kept

/-- **A size of an attach of a host's session past the requests its bridge takes that sends
nothing** is not refused. -/
theorem SubscriptionsExact.rejects_mutesOn_resize_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held :=
    h.2.2.1
      (cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}] ++
        List.replicate 64 (sizing (.integer 3) (.integer 2) 1 1))
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .resize .stream State.watching step) (g :=
      step) _ (mutesOn_state .resize .stream State.watching step) _,
    reach_streamFull host named] at held
  have refused :=
    ((((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
                  ⟨"", none⟩ ⟨none, "", none⟩).2.1
              sizable_one).2.1
          (.stream false {} [] (.far (fullFar host))) (fullFar host) rfl rfl rfl).2
      (List.cons_ne_nil _ _) (by simp [fullFar, awaitCap])
  simp [mutesOn, occasion?_sizing, State.watching, streamAwaiting, Watch.kind,
    Session.wire] at refused

/-- **A read-only attach's size that also answers the attach's request** sends more than its
refusal. -/
theorem SubscriptionsExact.rejects_answersOn_resize_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .resize .stream impl json.result) json C Sc R colCount utf8s trim
        P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) [] {}])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f :=
      answersOn (D := Session.wire.D) .resize .stream State.watching json.result step) (g := step) _
      (answersOn_state .resize .stream State.watching json.result step) _,
    reach_readOnlyStream] at held
  have refused :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
              ⟨"", none⟩ ⟨none, "", none⟩).2.1
          sizable_one).2.2.1
      rfl
  have last := congrArg List.getLast? refused
  simp [answersOn, occasion?_sizing, State.watching, Watch.kind, Session.wire] at last

/-- **A size of an attach not opened yet that sends nothing** is not refused. -/
theorem SubscriptionsExact.rejects_mutesOn_resize_attaching :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .attaching impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .resize .attaching State.watching step) (g :=
      step) _ (mutesOn_state .resize .attaching State.watching step) _,
    reach_attach] at held
  have refused :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
              ⟨"", none⟩ ⟨none, "", none⟩).2.1
          sizable_one).2.2.2
      rfl
  simp [mutesOn, occasion?_sizing, State.watching, Watch.kind, Session.wire] at refused

/-- **A size past what `serve` takes, of a table not answered yet, that sends nothing** is not
refused. -/
theorem SubscriptionsExact.rejects_mutesOn_resize_tabling :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .resize .tabling impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [tableLine])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .resize .tabling State.watching step) (g :=
      step) _ (mutesOn_state .resize .tabling State.watching step) _,
    reach_tabling] at held
  have refused :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 0 1 (.ok .null) ⟨"", none⟩
          ⟨none, "", none⟩).2.2.1
      unsizable_zero
  simp [mutesOn, occasion?_sizing, State.watching, Watch.kind, Session.wire] at refused

/-- **An attach's parting that sends nothing** answers no control its link awaits. -/
theorem SubscriptionsExact.rejects_mutesOn_parting_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.mutesOn .parting .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.mutesOn, impl] at held
  rw [reach_states (f := mutesOn (D := Session.wire.D) .parting .stream State.watching step) (g :=
      step) _ (mutesOn_state .parting .stream State.watching step) _,
    reach_nearSized] at held
  have settled :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
            ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.1
        (.stream false {} [] (.near { fenced := [{ asker := .integer 3, keys := false }] }))
        (.near { fenced := [{ asker := .integer 3, keys := false }] }) rfl rfl).1
  simp [mutesOn, Event.occasion?, State.watching, Watch.kind, Link.settle, Session.wire] at settled

/-- **A parting taken for its watch's end** drops the attach, which should stay, read-only. -/
theorem SubscriptionsExact.rejects_partedEnds :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.partedEnds impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.partedEnds, impl] at held
  rw [reach_avoiding (f := partedEnds step) (g := step) _ (Event.isOn .parting)
      (partedEnds_off step) _ (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_stream] at held
  have readOnly :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
            ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.1
        (.stream false {} [] (.near {})) (.near {}) rfl rfl).2.1
  simp [partedEnds, step, unwatched, State.phase, State.watching, State.dropWatch,
    Session.wire] at readOnly

/-- **An attach's parting that keeps the state it had** keeps its link awaiting the control its
daemon will not confirm. -/
theorem SubscriptionsExact.rejects_keepsOn_parting_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .parting .stream impl) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [attachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .parting .stream State.watching step) (g :=
      step) _ (Event.isOn .parting) (keepsOn_off .parting .stream State.watching step) _
      (avoids_lines (o := .parting) rfl rfl _ rfl),
    reach_nearSized] at held
  have drained :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
            ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.1
        (.stream false {} [] (.near { fenced := [{ asker := .integer 3, keys := false }] }))
        (.near { fenced := [{ asker := .integer 3, keys := false }] }) rfl rfl).2.2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Watch.link?, Link.drained,
    Session.wire] at drained

/-- **A host's answer to an attach's forwarded size that keeps the state it had** keeps its bridge
awaiting what its host answered. -/
theorem SubscriptionsExact.rejects_keepsOn_reply_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keepsOn .reply .stream impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [farAttachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.keepsOn, impl] at held
  rw [reach_avoiding (f := keepsOn (D := Session.wire.D) .reply .stream State.watching step) (g :=
      step) _ (Event.isOn .reply) (keepsOn_off .reply .stream State.watching step) _
      (avoids_lines (o := .reply) rfl rfl _ rfl),
    reach_farSized host named] at held
  have heard :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
            ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (.stream false {} [] (.far { host, awaiting := [{ asker := .integer 3, owed := 1 }] }))
        { host, awaiting := [{ asker := .integer 3, owed := 1 }] } rfl rfl).2
  simp [keepsOn, Event.occasion?, State.watching, Watch.kind, Watch.withLink, Far.hear,
    Session.wire] at heard

/-- **A host's answer for an attach with no bridge that answers the attach's request** writes the
answer, where it should write nothing. -/
theorem SubscriptionsExact.rejects_answersOn_reply_stream :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.answersOn .reply .stream impl json.result) json C Sc R colCount utf8s trim
        P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.answersOn, impl] at held
  rw [reach_states (f :=
      answersOn (D := Session.wire.D) .reply .stream State.watching json.result step) (g := step) _
      (answersOn_state .reply .stream State.watching json.result step) _,
    reach_stream] at held
  have quiet :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null) ⟨"", none⟩
          ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rfl
  simp [answersOn, Event.occasion?, State.watching, Watch.kind, Session.wire] at quiet

/-- **`session/table` of a host's session taken for one of this host** opens a table of no host,
where its target names one. -/
theorem SubscriptionsExact.rejects_hostless_table :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.hostless .table impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.hostless, impl] at held
  rw [hostless_handshake .table, reach_cleanHandshake] at held
  have opened :
    (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) tableLine).1 =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .tabling false none {})] } :
        StateRec) := by
    have tabled := reach_tabling
    rw [reach_append, reach_cleanHandshake] at tabled
    exact tabled
  have hosted :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 2) "" [] 1 1 (.ok .null)
          ⟨"a@h", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (.tabling false none {}) rfl
      (by
        rw [hostless_tabling, opened]
        rfl)
  simp [Watch.host?, named] at hosted

/-- **`session/attach` of a host's session taken for one of this host** attaches to a session of
no host, where its target names one. -/
theorem SubscriptionsExact.rejects_hostless_attach :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.hostless .attach impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  obtain ⟨host, named⟩ := targetHost_ah
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.hostless, impl] at held
  rw [hostless_handshake .attach, reach_cleanHandshake] at held
  have opened :
    (step ({ stage := .ready protocolVersion, clientName := "leanvim" } : StateRec) attachLine).1 =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching false none)] } :
        StateRec) := by
    have attached := reach_attach
    rw [reach_append, reach_cleanHandshake] at attached
    exact attached
  have hosted :=
    ((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 2) "" [] 1 1 (.ok .null) ⟨"", none⟩
          ⟨none, "a@h", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (.attaching false none) rfl
      (by
        rw [hostless_attaching, opened]
        rfl)
  simp [Watch.host?, named] at hosted

/-- **A detach that ends nothing** keeps an attach asked for and not answered yet. -/
theorem SubscriptionsExact.rejects_detachKept :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.detachKept impl json.reader) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.detachKept, impl, json_reader] at held
  rw [detachKept_attach, reach_attach] at held
  have ended :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
            ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.1
        (.attaching false none) rfl (.inl ⟨false, none, rfl⟩)).2
  rw [detachKept_held (D := Session.wire.D) State.watching step] at ended
  · simp [State.watching] at ended
  · rfl

/-- **A connection that relays nothing awaiting no confirmation** hands a size sent as a
notification of a writable attach to no session. -/
theorem SubscriptionsExact.rejects_unnoted :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unnoted impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}])
  simp only [Machine.unnoted, impl] at held
  rw [reach_states (f := unnoted step) (g := step) _ (fun _ ev => by cases ev <;> rfl) _,
    reach_stream] at held
  exact
    controls_reach_rejects_unnoted _ protocolVersion rfl (.integer 2)
      (.stream false {} [] (.near {})) {} (by simp [State.watching]) rfl rfl
      (held protocolVersion rfl).2.2.2.2.1

/-- **An unsubscribe that answers no subscription's request** leaves an attach asked for and not
answered yet unanswered when it ends it. -/
theorem SubscriptionsExact.rejects_unsubscribedUnanswered :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsubscribedUnanswered impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.unsubscribedUnanswered, impl] at held
  rw [reach_states (f := unsubscribedUnanswered step) (g := step) _
      (fun _ ev => by cases ev <;> rfl) _,
    reach_attach] at held
  exact
    controls_reach_rejects_unsubscribedUnanswered _ protocolVersion rfl (.integer 2)
      (.attaching false none) (by simp [State.watching]) (.inr (.inl ⟨false, none, rfl⟩))
      (held protocolVersion rfl).2.2.2.2.1

/-- **An unsubscribe that answers no control a link awaits** leaves a size an open table handed
its daemon unanswered when it ends the table. -/
theorem SubscriptionsExact.rejects_unsubscribedUnsettled :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsubscribedUnsettled impl) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held :=
    h.2.2.1
      (cleanHandshake ++
        [tableLine, .tabled (.integer 2) { grid := blankGrid },
          sizing (.integer 3) (.integer 2) 1 1])
  simp only [Machine.unsubscribedUnsettled, impl] at held
  rw [reach_states (f := unsubscribedUnsettled step) (g := step) _ (fun _ ev => by cases ev <;> rfl)
      _,
    reach_fenced] at held
  exact
    controls_reach_rejects_unsubscribedUnsettled _ protocolVersion rfl (.integer 2)
      (.table false 0 none blankGrid {} {}
        (.near { fenced := [{ asker := .integer 3, keys := false }] }))
      (by simp [State.watching]) rfl (held protocolVersion rfl).2.2.2.2.1

/-- **An unsubscribe that ends nothing** keeps an attach asked for and not answered yet. -/
theorem SubscriptionsExact.rejects_unsubscribeKept :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.unsubscribeKept impl json.reader) json C Sc R colCount utf8s trim P
        fields := by
  intro h
  have held := h.2.2.1 (cleanHandshake ++ [attachLine])
  simp only [Machine.unsubscribeKept, impl, json_reader] at held
  rw [unsubscribeKept_attach, reach_attach] at held
  have ended :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
            ⟨"", none⟩ ⟨none, "", none⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (.attaching false none) rfl (.inr (.inl ⟨false, none, rfl⟩))).2
  rw [unsubscribeKept_held (D := Session.wire.D) State.watching step] at ended
  · simp [State.watching] at ended
  · rfl

/-- **`session/keys` typed as `session/input` of its keys' bytes** refuses key events that name
none as a control of no subscription, where it should refuse them as unread. -/
theorem SubscriptionsExact.rejects_keysTyped :
    ¬SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText (Machine.keysTyped impl json.reader) json C Sc R colCount utf8s trim P fields := by
  intro h
  have held := h.2.2.1 cleanHandshake
  simp only [Machine.keysTyped, impl, json_reader] at held
  rw [keysTyped_handshake, reach_cleanHandshake] at held
  have unread :=
    (((held protocolVersion rfl).2.2.2.2.2.1 (.integer 2) (.integer 3) [halfPixel]).2
        halfPixel_unread).1
  have unsubscribed :=
    (((held protocolVersion rfl).2.2.2.2.1 (.integer 2) (.integer 3) "" [] 1 1 (.ok .null)
              ⟨"", none⟩ ⟨none, "", none⟩).1
          (by simp [Base64.decode])).2.2.2
      rfl
  rw [keysTyped_unread _ _ _ _ _ halfPixel_unread] at unread
  rw [keysTyped_typing, unread] at unsubscribed
  simp [ExactJSON.RPC.response, ExactJSON.RPC.Error.value, noSuchSubscription,
    ExactJSON.RPC.invalidParams, unreadStroke, tableOf_eq_tableOf_iff, List.lookup] at unsubscribed

end

end Linger.App.Serve
