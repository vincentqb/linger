module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Terminal.CoreSpec.Ops

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)

@[expose]
def Log.keepAll {α : Type} (_ : Nat) (log : Log α) (entry : α) : Log α :=
  { log with tail := log.tail ++ [entry] }

@[expose]
def Log.uncounted {α : Type} (cap : Nat) (log : Log α) (entry : α) : Log α :=
  { tail := (log.tail ++ [entry]).drop ((log.tail ++ [entry]).length - cap), dropped := 0 }

@[expose]
def Screen.everyLine (_ latest : Screen) : Screen.Update :=
  { lines := latest.lines.zipIdx.map fun (line, y) => (y, line), removed := [],
    cursor := some latest.cursor, title := some latest.title }

@[expose]
def Screen.firstChange (told latest : Screen) : Screen.Update :=
  {
    lines :=
      ((latest.lines.zipIdx.filter fun (line, y) => told.lines[y]? != some line).map
            fun (line, y) => (y, line)).take
        1,
    removed := [], cursor := if told.cursor = latest.cursor then none else some latest.cursor,
    title := if told.title = latest.title then none else some latest.title }

@[expose]
def Screen.untrimmed {V : Type} (rows : V → List Terminal.Vt.Row) (v : V) : Screen :=
  {
    lines :=
      (rows v).map fun row =>
        { text := row.toList.flatMap fun c => String.utf8EncodeChar c.base, spans := [] },
    cursor := { x := 0, y := 0, visible := true }, title := "" }

@[expose]
def Screen.bottomless {V : Type} (render : V → Screen) (v : V) : Screen :=
  { render v with lines := (render v).lines.dropLast }

@[expose]
def Screen.oneBased {V : Type} (render : V → Screen) (v : V) : Screen :=
  { render v with
    cursor :=
      { (render v).cursor with
        x := (render v).cursor.x + 1, y := (render v).cursor.y + 1 } }

@[expose]
def Screen.untitled {V : Type} (render : V → Screen) (v : V) : Screen :=
  { render v with title := "" }

@[expose]
def Line.newlined (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with text := (line row).text ++ [0x0A] }

@[expose]
def Line.trailingPens (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with
    spans :=
      (line row).spans ++
        if (row.toList.flatMap cellPens).length ≤ (Span.expand (line row).spans).length then []
        else [⟨(row.toList.flatMap cellPens).length - (Span.expand (line row).spans).length, {}⟩] }

@[expose]
def Line.emptyRun (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with spans := ⟨0, {}⟩ :: (line row).spans }

@[expose]
def Line.unmerged (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with spans := (line row).spans.flatMap fun s => List.replicate s.length ⟨1, s.pen⟩ }

@[expose]
def Screen.addedTwice (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update :=
  { changes told latest with lines := (changes told latest).lines ++ (changes told latest).lines }

@[expose]
def Screen.neverRemoves (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update := { changes told latest with removed := [] }

@[expose]
def Screen.removedTwice (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update :=
  { changes told latest with
    removed := (changes told latest).removed ++ (changes told latest).removed }

@[expose]
def Screen.alwaysCursor (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update := { changes told latest with cursor := some latest.cursor }

@[expose]
def Screen.alwaysTitle (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update := { changes told latest with title := some latest.title }

namespace Table

@[expose]
def everyRow (version : Nat) (_ : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed := latest.lines.zipIdx.map fun (line, i) => (i, line), cursor := latest.cursor,
    title := latest.title, modes := latest.modes }

@[expose]
def firstRow (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      ((latest.lines.zipIdx.filter fun (line, i) =>
                decide ((Grid.base told latest.rows latest.cols)[i]? ≠ some line)).map
            fun (line, i) => (i, line)).take
        1,
    cursor := latest.cursor, title := latest.title, modes := latest.modes }

@[expose]
def keepsRows (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      (latest.lines.zipIdx.filter fun (line, i) =>
            decide (((told.map (·.lines)).getD [])[i]? ≠ some line)).map
        fun (line, i) => (i, line),
    cursor := latest.cursor, title := latest.title, modes := latest.modes }

@[expose]
def unmarked (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := if c.width = 0 then [] else [scalar c.base] }] }

@[expose]
def spelledShadow (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := scalar c.base :: c.marks.map scalar }] }

@[expose]
def transposed {V : Type} (grid : V → Grid) (v : V) : Grid :=
  { grid v with
    rows := (grid v).cols, cols := (grid v).rows }

@[expose]
def penless (row : Terminal.Vt.Row) : List Span :=
  [{ pen := Pen.of {}, cells := row.toList.map Cell.of }]

@[expose]
def emptySpan (runs : Terminal.Vt.Row → List Span) (row : Terminal.Vt.Row) : List Span :=
  { pen := Pen.of {}, cells := [] } :: runs row

@[expose]
def blinkless (runs : Terminal.Vt.Row → List Span) (row : Terminal.Vt.Row) : List Span :=
  (runs row).map fun s => { s with pen := { s.pen with attrs := s.pen.attrs % 64 } }

@[expose]
def cellRuns (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c => { pen := Pen.of c.pen, cells := [Cell.of c] }

@[expose]
def Frame.mapSpans (g : Span → Span) (f : Frame) : Frame :=
  { f with changed := f.changed.map fun r => (r.1, r.2.map g) }

@[expose]
def heldSize (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with
    rows := (told.map (·.rows)).getD (frames version told latest).rows,
    cols := (told.map (·.cols)).getD (frames version told latest).cols }

@[expose]
def cursorRoom (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with cols := (frames version told latest).cols + 1 }

@[expose]
def clearsBelow (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with
    changed :=
      (frames version told latest).changed ++
        ((List.range ((told.map (·.rows)).getD 0)).drop (frames version told latest).rows).map
          fun i => (i, []) }

@[expose]
def shiftedBits (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  Frame.mapSpans (fun s => { s with pen := { s.pen with attrs := s.pen.attrs * 2 } })
    (frames version told latest)

@[expose]
def bareBlanks (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  Frame.mapSpans
    (fun s =>
      { s with
        cells := s.cells.map fun c => if c.scalars = [' '] then { c with scalars := [] } else c })
    (frames version told latest)

@[expose]
def zeroBased (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame := { frames version told latest with version := version - 1 }

@[expose]
def untitled (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame := { frames version told latest with title := "" }

@[expose]
def rowsTwice (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with
    changed := (frames version told latest).changed ++ (frames version told latest).changed }

end Table

open ExactJSON (Value ToValue FromValue toValue write)

@[expose, instance_reducible]
def Method.crossed (reader : FromValue Method) : FromValue Method where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«session/detach» (some name) none) => .ok (.«session/kill» name)
    | read => read
  view := reader.view

@[expose]
def Call.crossed : Call → Call
  | .detach params => .kill params
  | call => call

@[expose]
def Json.crossedCalls (J : Json) : Json :=
  { J with request? := fun call => J.request? call.crossed }

@[expose]
def Json.outside (J : Json) : Json :=
  { J with result := fun _ shows => Result.json { toShows := shows, answer := "done", code := 0 } }

@[expose]
def Json.crossedMethods (J : Json) : Json := { J with reader := Method.crossed J.reader }

@[expose]
def Json.strict (J : Json) : Json :=
  { J with
    readLine := fun bytes =>
      match J.readLine bytes with
      | .ok v => if (ExactJSON.write v).toUTF8 = bytes then .ok v else .error ⟨0, "not canonical"⟩
      | .error e => .error e }

@[expose]
def Json.raw (J : Json) : Json :=
  { J with records := fun rows => rows.map Linger.Display.Listing.Record.ofRow }

@[expose, instance_reducible]
def Method.defaulted (reader : FromValue Method) : FromValue Method where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«session/attach» command? name none) =>
      .ok (.«session/attach» command? name (some false))
    | read => read
  view value :=
    match reader.fromValue? value with
    | .ok (.«session/attach» command? name none) =>
      Method.json (.«session/attach» command? name (some false))
    | _ => reader.view value

@[expose, instance_reducible]
def Method.blindToMany (reader : FromValue Method) : FromValue Method where
  fromValue? := reader.fromValue?
  view value :=
    match reader.fromValue? value, value with
    | .error _, .table members =>
      if 2 ≤ members.toList.length then .tableOf [] else reader.view value
    | _, _ => reader.view value

@[expose]
def Json.defaulted (J : Json) : Json := { J with reader := Method.defaulted J.reader }

@[expose]
def Json.blindToMany (J : Json) : Json := { J with reader := Method.blindToMany J.reader }

@[expose, instance_reducible]
def Method.exact (reader : FromValue Method) : FromValue Method where
  fromValue? w :=
    match reader.fromValue? w with
    | .ok a => if Method.json a = w then .ok a else .error "no call's object"
    | .error e => .error e
  view w := w

@[expose, instance_reducible]
def Method.blindToArrays (reader : FromValue Method) : FromValue Method where
  fromValue? := reader.fromValue?
  view
    | .table (.cons _ _ (.array _) .nil) => .tableOf []
    | w => reader.view w

@[expose]
def Method.forgive : Value → Value
  | .table (.cons method _ (.table ms) .nil) =>
    .tableOf
      [(method,
          .tableOf
            (ms.toList.filter fun m =>
              match ((Method.params.lookup method).getD []).find? (·.key == m.1) with
              | some p => !(p.optional && (p.why m.2).isSome)
              | none => true))]
  | w => w

@[expose, instance_reducible]
def Method.forgiving (reader : FromValue Method) : FromValue Method where
  fromValue? w := reader.fromValue? (Method.forgive w)
  view w := reader.view (Method.forgive w)

@[expose, instance_reducible]
def Method.saying (why : String) (reader : FromValue Method) : FromValue Method where
  fromValue? w := (reader.fromValue? w).mapError fun _ => why
  view := reader.view

@[expose]
def Json.exactCalls (J : Json) : Json := { J with reader := Method.exact J.reader }

@[expose]
def Json.blindToArrays (J : Json) : Json := { J with reader := Method.blindToArrays J.reader }

@[expose]
def Json.forgiving (J : Json) : Json := { J with reader := Method.forgiving J.reader }

@[expose]
def Json.saying (why : String) (J : Json) : Json := { J with reader := Method.saying why J.reader }

@[expose]
def Received.cut (as : List UInt8 → Received) : List UInt8 → List UInt8 → List UInt8 × List Received
  | held, [] => (held, [])
  | held, b :: bytes =>
    if b = 10 then ((Received.cut as [] bytes).1, as held :: (Received.cut as [] bytes).2)
    else Received.cut as (held ++ [b]) bytes

@[expose]
def Received.cutStuck : Bool → List UInt8 → List UInt8 → (Bool × List UInt8) × List Received
  | over, held, [] => ((over, held), [])
  | over, held, b :: bytes =>
    if b = 10 then
      ((Received.cutStuck (over || decide (lineCap < held.length)) [] bytes).1,
        (if over || decide (lineCap < held.length) then .overlong else .text held) ::
          (Received.cutStuck (over || decide (lineCap < held.length)) [] bytes).2)
    else Received.cutStuck over (held ++ [b]) bytes

@[expose]
def Json.unlined (J : Json) : Json :=
  { J with
    L := Unit, start := Unit.unit, feed := fun _ _ => (Unit.unit, []) }

@[expose]
def Json.hasty (J : Json) : Json :=
  { J with
    L := List UInt8, start := [],
    feed := fun held bytes => ([], (Received.cut Received.ofLine held (bytes ++ [10])).2) }

@[expose]
def Json.forgetful (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := fun _ bytes => Received.cut Received.ofLine [] bytes }

@[expose]
def Json.withNewline (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := Received.cut fun line => Received.ofLine (line ++ [10]) }

@[expose]
def Json.uncapped (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := Received.cut .text }

@[expose]
def Json.capShort (J : Json) : Json :=
  { J with
    L := List UInt8, start := [],
    feed := Received.cut fun line => if line.length < lineCap then .text line else .overlong }

@[expose]
def Json.stuckOver (J : Json) : Json :=
  { J with
    L := Bool × List UInt8, start := (false, []),
    feed := fun held bytes => Received.cutStuck held.1 held.2 bytes }

@[expose]
def Json.hoarding (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := Received.cut Received.ofLine }

@[expose]
def Json.whyless (J : Json) : Json :=
  { J with
    request? := fun call =>
      match J.request? call with
      | .error _ => .error ""
      | read => read }

@[expose]
def eager {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, _, _) => (s, [.respond (ExactJSON.RPC.response id (.ok .null))])
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def asCli {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.map fun
      | .perform asker method request input _ => .perform asker method request input "cli"
      | e => e)

@[expose]
def linesAsCli {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received read => asCli step s (.received read)
  | ev => step s ev

@[expose]
def frozen {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect := (s, (step s ev).2)

@[expose]
def chatty {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => ((step s .writable).1, [.notify "sessions/changed" (.tableOf [])])
  | ev => step s ev

@[expose]
def queued {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .sampled records =>
    ((step s (.sampled records)).1,
      (step s (.sampled records)).2 ++
        [.notify "sessions/changed"
            (.tableOf [("records", .array (records.map Record.json).toArray)])])
  | ev => step s ev

@[expose]
def dataless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.error e) =>
    (s,
      [.respond
          (ExactJSON.RPC.response .null
            (.error { ExactJSON.RPC.parseError e with data? := none }))])
  | ev => step s ev

@[expose]
def oneByOne {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok (.array items)) =>
    items.toList.foldl
      (fun (acc : σ × List Effect) item =>
        ((step acc.1 (.received (.ok item))).1, acc.2 ++ (step acc.1 (.received (.ok item))).2))
      (s, [])
  | ev => step s ev

@[expose]
def uncounted {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .watched id screen left => step s (.watched id screen { left with dropped := 0 })
  | ev => step s ev

@[expose]
def Table.gridless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id _ => step s (.parted id none)
  | ev => step s ev

@[expose]
def unrelayed {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect := ((step s ev).1,
    (step s ev).2.filter fun
      | .forward .. => false
      | _ => true)

@[expose]
def typesAlways {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (_, "session/input", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of?,
        member? "data" params with
      | some key, some (.string data) =>
        match Base64.decode data.toList with
        | some bytes =>
          ((step s (.received (.ok v))).1,
            .forward key none [.type bytes] :: (step s (.received (.ok v))).2)
        | none => step s (.received (.ok v))
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def hasty {σ : Type} (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect)
    (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.flatMap fun
      | .forward key asker handed =>
        .forward key none handed ::
          (asker.map fun n =>
              Effect.respond (ExactJSON.RPC.response n (.ok (result .done {})))).toList
      | .reply .. => []
      | e => [e])

@[expose]
def early {σ : Type} (watching : σ → Id → Option Watch) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes =>
    ((step s (.read id bytes)).1,
      ((((watching s id).bind Watch.link?).map Link.awaits).getD []).map
          (fun n => .reply n (.ok done)) ++
        (step s (.read id bytes)).2)
  | ev => step s ev

@[expose]
def agreeable {σ : Type} (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .replied key asker _ => step s (.replied key asker (.ok (result .done {})))
  | ev => step s ev

@[expose]
def oldestAnswered {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .replied key asker answer =>
    step s
      (.replied key
        ((((watching s key).bind Watch.link?).bind fun link => link.awaits.head?).getD asker)
        answer)
  | ev => step s ev

@[expose]
def doneAnyway (_ : Api.Found) : Os.Answer := .done

@[expose]
def unpainted {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .read id bytes =>
    match watching s id with
    | some (.attaching _ _) => step s (.read id [])
    | _ => step s (.read id bytes)
  | ev => step s ev

@[expose]
def reinitialized {σ : Type} (init : σ) (phase : σ → Phase) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match phase s, ExactJSON.RPC.request? v with
    | .fresh, _ => step s (.received (.ok v))
    | _, some (some _, "initialize", _) => step init (.received (.ok v))
    | _, _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def miscoded {σ : Type} (reader : FromValue Method) (phase : σ → Phase)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "initialize", params) =>
      match phase s, reader.fromValue? (.tableOf [("initialize", params)]),
        phase (step s (.received (.ok v))).1 with
      | .fresh, .ok (.initialize _ _ version), .fresh =>
        if version ∈ versions then
          (s, [.respond (ExactJSON.RPC.response id (.error (refused unclean)))])
        else step s (.received (.ok v))
      | _, _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def anyVersion {σ : Type} (reader : FromValue Method) (linger : String) (build : Nat)
    (phase : σ → Phase) (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "initialize", params) =>
      match phase s, reader.fromValue? (.tableOf [("initialize", params)]) with
      | .fresh, .ok (.initialize _ _ version) =>
        if version ∈ versions then step s (.received (.ok v))
        else
          ((step s (.received (.ok v))).1,
            [.respond (ExactJSON.RPC.response id (.ok (welcome version linger build)))])
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def ownVersion {σ : Type} (reader : FromValue Method) (phase : σ → Phase)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "initialize", params) =>
      match phase s, reader.fromValue? (.tableOf [("initialize", params)]) with
      | .fresh, .ok (.initialize capabilities? clientInfo version) =>
        if version ∈ versions then step s (.received (.ok v))
        else
          step s
            (.received
              (.ok
                (request id "initialize"
                  ({ capabilities?, clientInfo, protocolVersion := protocolVersion } :
                      Initialize).json)))
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def selfReady {σ : Type} (phase : σ → Phase) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  match phase s, phase (step s ev).1 with
  | .fresh, .negotiated _ =>
    ((step (step s ev).1 (.received (.ok (notification "initialized" (.tableOf []))))).1,
      (step s ev).2 ++
        (step (step s ev).1 (.received (.ok (notification "initialized" (.tableOf []))))).2)
  | _, _ => step s ev

@[expose]
def nullId {σ : Type} (method : String) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (none, called, params) =>
      if called = method then step s (.received (.ok (request .null called params)))
      else step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def listOnce {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "sessions/subscribe", _) =>
      step s (.received (.ok (request id "sessions/list" (.tableOf []))))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def unclosed {σ : Type} (subscription : σ → Option Id) (watching : σ → Id → Option Watch)
    (done : Value) (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some n, "sessions/unsubscribe", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? with
      | some key =>
        if subscription s = some key ∧ (watching s key).isNone then
          (s, [.respond (ExactJSON.RPC.response n (.ok done))])
        else step s (.received (.ok v))
      | none => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def kept {σ : Type} (subscription : σ → Option Id) (watching : σ → Id → Option Watch) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some n, "sessions/unsubscribe", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? with
      | some key =>
        if (watching s key).isSome ∧ subscription s ≠ some key then
          (s, [.respond (ExactJSON.RPC.response n (.ok done))])
        else step s (.received (.ok v))
      | none => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def misasked {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.map fun
      | .forward key (some _) handed => .forward key (some key) handed
      | e => e)

@[expose]
def asksNone {σ : Type} (reader : FromValue Method) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received read =>
    if tickets (step s (.received read)).2 = [] then step s (.received read)
    else
      (s,
        (respondIn reader read
              ((Calls reader read).map fun _ =>
                .error (refused "a line performs at most 64 requests"))).toList.map
          Effect.respond)
  | ev => step s ev

@[expose]
def watchesNone {σ : Type} (result : Api.Found → Shows → Value) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, _, _) =>
      if (watching s id).isNone && (watching (step s (.received (.ok v))).1 id).isSome then
        (s, [.respond (ExactJSON.RPC.response id (.ok (result .refused {})))])
      else step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def neverReady {σ : Type} (phase : σ → Phase) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  match phase s, phase (step s ev).1 with
  | .negotiated _, .ready _ => (s, (step s ev).2)
  | _, _ => step s ev

@[expose]
def detachKept {σ : Type} (reader : FromValue Method) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match reader.fromValue? (.tableOf [(method, params)]) with
      | .ok (.«session/detach» none (some key)) =>
        if (watching s key).isSome then (s, (step s (.received (.ok v))).2)
        else step s (.received (.ok v))
      | _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def unsubscribeKept {σ : Type} (reader : FromValue Method) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match reader.fromValue? (.tableOf [(method, params)]) with
      | .ok (.«sessions/unsubscribe» key) =>
        if (watching s key).isSome then (s, (step s (.received (.ok v))).2)
        else step s (.received (.ok v))
      | _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def detaches : Except ExactJSON.ReadError Value → Bool
  | .ok v => (ExactJSON.RPC.request? v).any fun r => r.2.1 == "session/detach"
  | .error _ => false

@[expose]
def Effect.notAnswer : Effect → Bool
  | .answer .. => false
  | _ => true

@[expose]
def Effect.notReply : Effect → Bool
  | .reply .. => false
  | _ => true

@[expose]
def unsubscribedUnanswered {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received read =>
    ((step s (.received read)).1,
      (step s (.received read)).2.filter fun e => e.notAnswer || detaches read)
  | ev => step s ev

@[expose]
def unsubscribedUnsettled {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received read =>
    ((step s (.received read)).1,
      (step s (.received read)).2.filter fun e => e.notReply || detaches read)
  | ev => step s ev

@[expose]
def unanswered {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .answered (.stream _) _ _ => (s, [])
  | ev => step s ev

@[expose]
def unopened {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .opened _ _ => (s, [])
  | ev => step s ev

@[expose]
def Effect.prompted : Effect → Bool
  | .forward _ none _ => false
  | _ => true

@[expose]
def unnoted {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received read =>
    ((step s (.received read)).1, (step s (.received read)).2.filter Effect.prompted)
  | ev => step s ev

inductive Watch.Kind where
  | asked
  | screen
  | history
  | attaching
  | stream
  | tabling
  | table
  deriving DecidableEq

@[expose]
def Watch.kind : Watch → Watch.Kind
  | .asked _ => .asked
  | .screen .. => .screen
  | .history _ => .history
  | .attaching .. => .attaching
  | .stream .. => .stream
  | .tabling .. => .tabling
  | .table .. => .table

inductive Watch.Occasion where
  | look
  | flush
  | read
  | ending
  | parting
  | reply
  | input
  | resize
  deriving DecidableEq

@[expose]
def Watch.Occasion.control? (v : Value) : Option (Watch.Occasion × Id) :=
  match ExactJSON.RPC.request? v with
  | some (_, method, params) =>
    match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? with
    | some key =>
      if method = "session/input" then some (.input, key)
      else if method = "session/resize" then some (.resize, key) else none
    | none => none
  | none => none

@[expose]
def Event.occasion? : Event → Option (Watch.Occasion × Id)
  | .watched id _ _ | .tabled id _ => some (.look, id)
  | .flush id => some (.flush, id)
  | .read id _ => some (.read, id)
  | .unwatched id _ _ => some (.ending, id)
  | .parted id _ => some (.parting, id)
  | .replied id _ _ => some (.reply, id)
  | .received (.ok v) => Watch.Occasion.control? v
  | _ => none

@[expose]
def keepsOn {σ : Type} (o : Watch.Occasion) (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (o', id) =>
    if o' = o ∧ (watching s id).map Watch.kind = some k then (s, (step s ev).2) else step s ev
  | none => step s ev

@[expose]
def lookSends {σ : Type} (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (.look, id) =>
    if (watching s id).map Watch.kind = some k then
      ((step s ev).1, (step s ev).2 ++ (step (step s ev).1 (.flush id)).2)
    else step s ev
  | _ => step s ev

@[expose]
def lookFlushes {σ : Type} (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (.look, id) =>
    if (watching s id).map Watch.kind = some k then
      ((step (step s ev).1 (.flush id)).1, (step s ev).2)
    else step s ev
  | _ => step s ev

@[expose]
def mutesOn {σ : Type} (o : Watch.Occasion) (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (o', id) =>
    if o' = o ∧ (watching s id).map Watch.kind = some k then ((step s ev).1, []) else step s ev
  | none => step s ev

@[expose]
def answersOn {σ : Type} (o : Watch.Occasion) (k : Watch.Kind) (watching : σ → Id → Option Watch)
    (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect :=
  match ev.occasion? with
  | some (o', id) =>
    if o' = o ∧ (watching s id).map Watch.kind = some k then
      ((step s ev).1, (step s ev).2 ++ [.answer id (result .done {})])
    else step s ev
  | none => step s ev

@[expose]
def historyShown {σ : Type} (watching : σ → Id → Option Watch) (result : Api.Found → Shows → Value)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .watched id screen left =>
    match watching s id with
    | some (.asked true) =>
      ((step s (.watched id screen left)).1, [.answer id (result .done screen.shows)])
    | _ => step s (.watched id screen left)
  | ev => step s ev

@[expose]
def screenUnshown {σ : Type} (watching : σ → Id → Option Watch) (result : Api.Found → Shows → Value)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .watched id screen left =>
    match watching s id with
    | some (.asked false) => ((step s (.watched id screen left)).1, [.answer id (result .done {})])
    | _ => step s (.watched id screen left)
  | ev => step s ev

@[expose]
def dropsUnsent {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.history pending) =>
      if pending.tail.isEmpty then ((step s (.flush id)).1, []) else step s (.flush id)
    | _ => step s (.flush id)
  | ev => step s ev

@[expose]
def unopenedUpdate {σ : Type} (watching : σ → Id → Option Watch)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id found said =>
    match watching s id with
    | some (.attaching ..) =>
      ((step s (.unwatched id found said)).1,
        [.notify "session/output" (Output.json { data := "", subscription := id })])
    | _ => step s (.unwatched id found said)
  | ev => step s ev

@[expose]
def notifiesFirst {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id found said =>
    ((step s (.unwatched id found said)).1,
      (step s (.unwatched id found said)).2.filter
          (fun
            | .notify .. => true
            | _ => false) ++
        (step s (.unwatched id found said)).2.filter fun
          | .notify .. => false
          | _ => true)
  | ev => step s ev

@[expose]
def lossy {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .read id bytes =>
    match watching s id with
    | some (.stream _ (_ :: _) _) => (s, [])
    | _ => step s (.read id bytes)
  | ev => step s ev

@[expose]
def emptyOutput {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.stream _ [] _) =>
      ((step s (.flush id)).1,
        [.notify "session/output" (Output.json { data := "", subscription := id })])
    | _ => step s (.flush id)
  | ev => step s ev

@[expose]
def holdsUpdates {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .flush _ => (s, [])
  | ev => step s ev

@[expose]
def unsaid {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id found _ => step s (.unwatched id found {})
  | ev => step s ev

@[expose]
def unrecorded {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id (.ended ending) said => step s (.unwatched id (.heard ending.answer) said)
  | ev => step s ev

@[expose]
def endsDone {σ : Type} (done : Value) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .unwatched id .done said =>
    ((step s (.unwatched id .done said)).1,
      (step s (.unwatched id .done said)).2.map fun
        | .answer key _ => .answer key done
        | e => e)
  | ev => step s ev

@[expose]
def Remote.withMember (key : String) (f : Value → Value) : Value → Value
  | .table members => .tableOf (members.toList.map fun m => if m.1 = key then (m.1, f m.2) else m)
  | v => v

@[expose]
def endsRefused {σ : Type} (refusal : Value) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .unwatched id found said =>
    ((step s (.unwatched id found said)).1,
      (step s (.unwatched id found said)).2.map fun
        | .notify method params =>
          .notify method
            (if method = "session/output" then Remote.withMember "closed" (fun _ => refusal) params
            else params)
        | e => e)
  | ev => step s ev

@[expose]
def chattyScreen {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.screen told latest) =>
      if told = latest then
        ((step s (.flush id)).1,
          [.notify "session/screen/changed"
              (Screen.update id { lines := [], removed := [], cursor := none, title := none })])
      else step s (.flush id)
    | _ => step s (.flush id)
  | ev => step s ev

@[expose]
def tableAsAttach {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "session/table", params) =>
      step s (.received (.ok (request id "session/attach" params)))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def partedLook {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id (some look) => step s (.tabled id look)
  | ev => step s ev

@[expose]
def partedToTold {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .parted id none =>
    match watching s id with
    | some (.table _ _ (some told) _ _ _) => step s (.parted id (some { grid := told }))
    | _ => step s (.parted id none)
  | ev => step s ev

@[expose]
def partedEnds {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id none => step s (.unwatched id .done {})
  | ev => step s ev

@[expose]
def passless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .tabled id look => step s (.tabled id { look with passed := {} })
  | ev => step s ev

@[expose]
def stillQuiet {σ : Type} (watching : σ → Id → Option Watch) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.table _ _ (some told) latest _ _) =>
      if told = latest then (s, []) else step s (.flush id)
    | _ => step s (.flush id)
  | ev => step s ev

@[expose]
def callLine (asked : Option Id) (method : String) (params : Value) : Value :=
  match asked with
  | some n => request n method params
  | none => notification method params

@[expose]
def keysTyped {σ : Type} (reader : FromValue Method) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (asked, "session/keys", params) =>
      match reader.fromValue? (.tableOf [("session/keys", params)]) with
      | .ok (.«session/keys» strokes key) =>
        step s
          (.received
            (.ok
              (callLine asked "session/input"
                (Keys.json
                  {
                    data :=
                      Base64.encode
                        (((Stroke.events? strokes).getD []).flatMap (Input.Event.bytes {})),
                    subscription := key }))))
      | _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

inductive Watch.Opener where
  | attach
  | table
  deriving DecidableEq

@[expose]
def Watch.Opener.method : Watch.Opener → String
  | .attach => "session/attach"
  | .table => "session/table"

@[expose]
def targetSession (target : String) : String := (target.splitOn "@").headD target

@[expose]
def hostlessParams : Value → Value
  | .table members =>
    .tableOf
      (members.toList.map fun (key, value) =>
        match key, value with
        | "name", .string target => (key, .string (targetSession target))
        | _, _ => (key, value))
  | params => params

@[expose]
def hostless {σ : Type} (a : Watch.Opener) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some n, method, params) =>
      if method = a.method then step s (.received (.ok (request n method (hostlessParams params))))
      else step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def unsubscribeLine (key : Id) : Event :=
  .received (.ok (request key "sessions/unsubscribe" (Subscription.json { subscription := key })))

@[expose]
def tellsOnce {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .writable =>
    match subscription s with
    | some key => ((step (step s .writable).1 (unsubscribeLine key)).1, (step s .writable).2)
    | none => step s .writable
  | ev => step s ev

@[expose]
def retells {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => (s, (step s .writable).2)
  | ev => step s ev

@[expose]
def forgetsLatest {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => ((step (step s .writable).1 (.sampled [])).1, (step s .writable).2)
  | ev => step s ev

@[expose]
def openingNotifies {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .opened id records =>
    ((step s (.opened id records)).1,
      (step s (.opened id records)).2 ++ [.notify "sessions/changed" (update id records [])])
  | ev => step s ev

@[expose]
def opensOnce {σ : Type} (told : σ → Option (List Record)) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .opened id records => if (told s).isSome then (s, []) else step s (.opened id records)
  | ev => step s ev

@[expose]
def openedEmpty {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .opened id records =>
    ((step (step s (.opened id records)).1 (.sampled [])).1, (step s (.opened id records)).2)
  | ev => step s ev

@[expose]
def closesWhenEmpty {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .sampled [] =>
    match subscription s with
    | some key =>
      ((step (step s (.sampled [])).1 (unsubscribeLine key)).1, (step s (.sampled [])).2)
    | none => step s (.sampled [])
  | ev => step s ev

@[expose]
def forgetsOnAnswer {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .answered (.call ticket) found shows =>
    match subscription s with
    | some key =>
      ((step (step s (.answered (.call ticket) found shows)).1 (.opened key [])).1,
        (step s (.answered (.call ticket) found shows)).2)
    | none => step s (.answered (.call ticket) found shows)
  | ev => step s ev

@[expose]
def sampledTold {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .sampled records =>
    ((step (step s (.sampled records)).1 .writable).1, (step s (.sampled records)).2)
  | ev => step s ev

@[expose]
def firstListingOnly {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .sampled _ => (s, [])
  | ev => step s ev

@[expose]
def subscribeRequest (key : Id) : Event :=
  .received (.ok (request key "sessions/subscribe" (.tableOf [])))

@[expose]
def screenRequest (key : Id) : Event :=
  .received (.ok (request key "session/screen" (.tableOf [("name", .string "a")])))

@[expose]
def atReady {σ : Type} (phase : σ → Phase) (extra : Event) (step : σ → Event → σ × List Effect)
    (s : σ) (ev : Event) : σ × List Effect :=
  match phase s, phase (step s ev).1 with
  | .ready _, _ => step s ev
  | _, .ready _ => ((step (step s ev).1 extra).1, (step s ev).2)
  | _, _ => step s ev

@[expose]
def toldOnOpen {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .received read =>
    match subscription s, subscription (step s (.received read)).1 with
    | none, some new =>
      ((step (step s (.received read)).1 (.opened new [])).1, (step s (.received read)).2)
    | _, _ => step s (.received read)
  | ev => step s ev

@[expose]
def dropsOnAnswer {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .answered (.call ticket) found shows =>
    ((step (step s (.answered (.call ticket) found shows)).1 (.unwatched (.integer 2) .done {})).1,
      (step s (.answered (.call ticket) found shows)).2)
  | ev => step s ev

@[expose]
def untold {σ : Type} (phase : σ → Phase) (told : σ → Option (List Record))
    (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect :=
  match phase s, told s with
  | .ready _, none => ((step s ev).1, (step s ev).2 ++ extra s ev)
  | _, _ => step s ev

@[expose]
def addsUntold {σ : Type} (phase : σ → Phase) (told : σ → Option (List Record))
    (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .writable => untold phase told extra step s .writable
  | .sampled rows => untold phase told extra step s (.sampled rows)
  | ev => step s ev

@[expose]
def writesUntold {σ : Type} (subscription : σ → Option Id) (s : σ) : Event → List Effect
  | .writable =>
    match subscription s with
    | some id => [.notify "sessions/changed" (update id [] [])]
    | none => []
  | _ => []

@[expose]
def samplesLoud {σ : Type} (subscription : σ → Option Id) (s : σ) : Event → List Effect
  | .sampled rows =>
    match subscription s with
    | some id => [.notify "sessions/changed" (update id rows [])]
    | none => []
  | _ => []

@[expose]
def answersFree : Event → List Effect
  | .writable => [.answer (.integer 0) .null]
  | _ => []

@[expose]
def performsFree {σ : Type} (client : σ → String) (s : σ) : Event → List Effect
  | .writable => [.perform (.call 0) "session/kill" (.kill "") [] (client s)]
  | _ => []

@[expose]
def Screen.whole (screen : Screen) : Screen.Update :=
  { lines := screen.lines.zipIdx.map fun (line, y) => (y, line), removed := [],
    cursor := some screen.cursor, title := some screen.title }

@[expose]
def screensFree {σ : Type} (watching : σ → Id → Option Watch) (s : σ) : Event → List Effect
  | .writable =>
    match watching s (.integer 2) with
    | some (.screen _ latest) =>
      [.notify "session/screen/changed" (Screen.update (.integer 2) (Screen.whole latest))]
    | _ => []
  | _ => []

@[expose]
def respondsFree : Event → List Effect
  | .writable => [.respond .null]
  | _ => []

@[expose]
def repliesFree {σ : Type} (watching : σ → Id → Option Watch) (s : σ) : Event → List Effect
  | .writable => (((watching s (.integer 2)).bind Watch.link?).map Link.settle).getD []
  | _ => []

@[expose]
def relaysFree {σ : Type} (watching : σ → Id → Option Watch) (s : σ) : Event → List Effect
  | .writable =>
    if (watching s (.integer 2)).bind Watch.converses = some false then
      [.forward (.integer 2) none [.size 80 24]]
    else []
  | _ => []

@[expose]
def addsAt {σ : Type} (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect := ((step s ev).1, (step s ev).2 ++ extra s ev)

@[expose]
def answersEnd {σ : Type} (phase : σ → Phase) (watching : σ → Id → Option Watch) (s : σ) :
    Event → List Effect
  | .unwatched id _ _ =>
    match phase s, watching s id with
    | .ready _, some (.screen ..) => [.answer id .null]
    | _, _ => []
  | _ => []

@[expose]
def answersLook {σ : Type} (phase : σ → Phase) (watching : σ → Id → Option Watch) (s : σ) :
    Event → List Effect
  | .watched id _ _ =>
    match phase s, watching s id with
    | .ready _, some (.attaching ..) => [.answer id .null]
    | _, _ => []
  | _ => []

@[expose]
def notifiesRead {σ : Type} (phase : σ → Phase) (watching : σ → Id → Option Watch) (s : σ) :
    Event → List Effect
  | .read id _ =>
    match phase s, watching s id with
    | .ready _, some (.history pending) =>
      [.notify "session/history/changed" (Log.update id pending)]
    | _, _ => []
  | _ => []

@[expose]
def answersDetach {σ : Type} (reader : FromValue Method) (phase : σ → Phase)
    (watching : σ → Id → Option Watch) (s : σ) : Event → List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match reader.fromValue? (.tableOf [(method, params)]) with
      | .ok (.«session/detach» none (some key)) =>
        match phase s, watching s key with
        | .ready _, some (.asked _) => [.answer key .null]
        | _, _ => []
      | _ => []
    | _ => []
  | _ => []

@[expose]
def twice {σ : Type} (pick : σ → Event → Effect → Bool) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  ((step s ev).1, (step s ev).2 ++ ((step s ev).2.filter (pick s ev)).take 1)

@[expose]
def unsubscribing : Event → Bool
  | .received (.ok v) => (ExactJSON.RPC.request? v).any fun r => r.2.1 == "sessions/unsubscribe"
  | _ => false

@[expose]
def relayedAlone {σ : Type} (_ : σ) : Event → Effect → Bool
  | .received _, .forward _ none _ => true
  | _, _ => false

@[expose]
def answeredUnsubscribing {σ : Type} (_ : σ) (ev : Event) : Effect → Bool
  | .answer .. => unsubscribing ev
  | _ => false

@[expose]
def repliedUnsubscribing {σ : Type} (_ : σ) (ev : Event) : Effect → Bool
  | .reply .. => unsubscribing ev
  | _ => false

@[expose]
def answeredAsked {σ : Type} (watching : σ → Id → Option Watch) (s : σ) : Event → Effect → Bool
  | .unwatched id .., .answer .. =>
    match watching s id with
    | some (.asked _) => true
    | _ => false
  | _, _ => false

@[expose]
def closedOpen {σ : Type} (watching : σ → Id → Option Watch) (s : σ) : Event → Effect → Bool
  | .unwatched id .., .notify .. =>
    match watching s id with
    | some (.screen ..) | some (.history _) => true
    | _ => false
  | _, _ => false

@[expose]
def subscribedAgain {σ : Type} (_ : σ) : Event → Effect → Bool
  | .received _, .perform (.stream _) method .. => method == "sessions/subscribe"
  | _, _ => false

@[expose]
def notifies (items : List Value) : Bool :=
  items.all fun item =>
    match ExactJSON.RPC.request? item with
    | some (none, _, _) => true
    | _ => false

@[expose]
def sentAgain {σ : Type} (reader : FromValue Method) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → Effect → Bool
  | .received (.ok (.array items)), .perform (.call _) method .. =>
    method == "session/send" && notifies items.toList &&
      decide
        ((tickets (step s (.received (.ok (.array items)))).2).length <
          (Calls reader (.ok (.array items))).length)
  | _, _ => false

@[expose]
def retarget (request : Api.Request) : Effect → Effect
  | .perform asker method _ input client => .perform asker method request input client
  | e => e

@[expose]
def performsAs {σ : Type} (request : Api.Request) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok (.array items)) =>
    ((step s (.received (.ok (.array items)))).1,
      (step s (.received (.ok (.array items)))).2.map (retarget request))
  | ev => step s ev

@[expose]
def Method.unsubscribes : Method → Bool
  | .«sessions/unsubscribe» _ => true
  | _ => false

@[expose]
def Method.controls (m : Method) : Bool := m.control?.isSome

@[expose]
def Method.subscribes (m : Method) : Bool := m.call?.any Call.subscribes

@[expose]
def reanswered {σ : Type} (reader : FromValue Method)
    (answers :
      σ → Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value)))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received read =>
    match (step s (.received read)).2, (answers s read).bind (respondIn reader read) with
    | [.respond _], some response => ((step s (.received read)).1, [.respond response])
    | _, _ => step s (.received read)
  | ev => step s ev

@[expose]
def batchAnswered {σ : Type} (reader : FromValue Method) (phase : σ → Phase) (each : Method → Bool)
    (answer : Except ExactJSON.RPC.Error Value) (s : σ) :
    Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value))
  | .ok (.array items) =>
    match phase s, Calls reader (.ok (.array items)) with
    | .ready _, m :: ms => if (m :: ms).all each then some ((m :: ms).map fun _ => answer) else none
    | _, _ => none
  | _ => none

@[expose]
def traded {σ : Type} (J : Json) (phase : σ → Phase) (subscription : σ → Option Id)
    (watching : σ → Id → Option Watch) (s : σ) :
    Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value))
  | .ok (.array items) =>
    match phase s,
      Line.answers J.result (fun _ => (.done, {}))
        (Line.calls J (phase s) none
          { subscription := subscription s, watching := watching s, performed := 0 }
          (Calls J.reader (.ok (.array items))))
        [] with
    | .ready _, first :: second :: rest => some (second :: first :: rest)
    | _, _ => none
  | _ => none

@[expose]
def initializing : Except ExactJSON.ReadError Value → Bool
  | .ok v => (ExactJSON.RPC.request? v).any fun r => r.1.isSome && r.2.1 == "initialize"
  | .error _ => false

@[expose]
def initializedAgain {σ : Type} (reader : FromValue Method) (phase : σ → Phase) (s : σ)
    (read : Except ExactJSON.ReadError Value) : Option (List (Except ExactJSON.RPC.Error Value)) :=
  match phase s with
  | .ready _ =>
    if initializing read then some ((Calls reader read).map fun _ => .error unsupported) else none
  | _ => none

@[expose]
def loneCall? (J : Json) (v : Value) : Option (Id × Call × Api.Request × List UInt8) :=
  match ExactJSON.RPC.request? v with
  | some (some id, method, params) =>
    match J.reader.fromValue? (.tableOf [(method, params)]) with
    | .ok m =>
      match m.call? with
      | some c =>
        match J.request? c with
        | .ok (request, bytes) => some (id, c, request, bytes)
        | .error _ => none
      | none => none
    | .error _ => none
  | _ => none

@[expose]
def rewrites {σ : Type} (alt : σ → Event → Option (List Effect))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1, (alt s ev).getD (step s ev).2)

@[expose]
def unaskedAt (J : Json) {σ : Type} (phase : σ → Phase) (s : σ) : Event → Option (List Effect)
  | .received (.ok v) =>
    match phase s, loneCall? J v with
    | .ready _, some (id, .subscribe _, _, _) =>
      some [.respond (ExactJSON.RPC.response id (.ok (J.result .refused {})))]
    | _, _ => none
  | _ => none

@[expose]
def performedAt (J : Json) {σ : Type} (phase : σ → Phase) (client : σ → String) (asks : Call → Bool)
    (held : σ → Id → Bool) (s : σ) : Event → Option (List Effect)
  | .received (.ok v) =>
    match phase s, loneCall? J v with
    | .ready _, some (id, c, request, bytes) =>
      if asks c && held s id then some [.perform (.stream id) c.method request bytes (client s)]
      else none
    | _, _ => none
  | _ => none

@[expose]
def retold (J : Json) {σ : Type} (alter : Call → Option (String × Value))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match loneCall? J v with
    | some (id, c, _, _) =>
      match alter c with
      | some (method, params) =>
        ((step s (.received (.ok (request id method params)))).1, (step s (.received (.ok v))).2)
      | none => step s (.received (.ok v))
    | none => step s (.received (.ok v))
  | ev => step s ev

@[expose]
def Call.historyOfScreen : Call → Option (String × Value)
  | .screen p => some ("session/history", p.json)
  | _ => none

@[expose]
def Call.writableOfReadOnly : Call → Option (String × Value)
  | .attach p =>
    if p.readOnly?.getD false then
      some ("session/attach", Attaching.json { p with readOnly? := none })
    else none
  | _ => none

@[expose]
def Call.readOnlyOfWritable : Call → Option (String × Value)
  | .attach p =>
    if p.readOnly?.getD false then none
    else some ("session/attach", Attaching.json { p with readOnly? := some true })
  | _ => none

@[expose]
def Watch.overdue (w : Watch) : Watch :=
  w.withLink { awaiting := [{ asker := .integer 0, owed := awaitCap + 1 }] }

@[expose]
def Machine.eager (M : Machine) : Machine := { M with step := Serve.eager M.step }

@[expose]
def Machine.asCli (M : Machine) : Machine := { M with step := Serve.asCli M.step }

@[expose]
def Machine.cliNamed (M : Machine) : Machine :=
  { M with
    client := fun _ => "cli", step := Serve.linesAsCli M.step }

@[expose]
def Machine.frozen (M : Machine) : Machine := { M with step := Serve.frozen M.step }

@[expose]
def Machine.chatty (M : Machine) : Machine := { M with step := Serve.chatty M.step }

@[expose]
def Machine.queued (M : Machine) : Machine := { M with step := Serve.queued M.step }

@[expose]
def Machine.dataless (M : Machine) : Machine := { M with step := Serve.dataless M.step }

@[expose]
def Machine.oneByOne (M : Machine) : Machine := { M with step := Serve.oneByOne M.step }

@[expose]
def Machine.uncounted (M : Machine) : Machine := { M with step := Serve.uncounted M.step }

@[expose]
def Machine.gridless (M : Machine) : Machine := { M with step := Table.gridless M.step }

@[expose]
def Machine.unrelayed (M : Machine) : Machine := { M with step := Serve.unrelayed M.step }

@[expose]
def Machine.typesAlways (M : Machine) : Machine := { M with step := Serve.typesAlways M.step }

@[expose]
def Machine.unpainted (M : Machine) : Machine :=
  { M with step := Serve.unpainted M.watching M.step }

@[expose]
def Machine.hasty (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.hasty result M.step }

@[expose]
def Machine.agreeable (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.agreeable result M.step }

@[expose]
def Machine.oldestAnswered (M : Machine) : Machine :=
  { M with step := Serve.oldestAnswered M.watching M.step }

@[expose]
def Machine.early (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.early M.watching (result .done {}) M.step }

@[expose]
def Machine.reinitialized (M : Machine) : Machine :=
  { M with step := Serve.reinitialized M.init M.phase M.step }

@[expose]
def Machine.miscoded (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.miscoded reader M.phase M.step }

@[expose]
def Machine.handshakeless (M : Machine) : Machine :=
  { M with
    init :=
      reach M.init M.step
        [.received
            (.ok
              (request (.integer 1) "initialize"
                ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                   protocolVersion := protocolVersion } :
                    Initialize).json)),
          .received (.ok (notification "initialized" (.tableOf [])))] }

@[expose]
def Machine.anyVersion (M : Machine) (reader : FromValue Method) (linger : String)
    (build : Nat) : Machine :=
  { M with step := Serve.anyVersion reader linger build M.phase M.step }

@[expose]
def Machine.ownVersion (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.ownVersion reader M.phase M.step }

@[expose]
def Machine.selfReady (M : Machine) : Machine :=
  { M with step := Serve.selfReady M.phase M.step }

@[expose]
def Machine.nullId (M : Machine) (method : String) : Machine :=
  { M with step := Serve.nullId method M.step }

@[expose]
def Machine.listOnce (M : Machine) : Machine := { M with step := Serve.listOnce M.step }

@[expose]
def Machine.unclosed (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.unclosed M.subscription M.watching (result .done {}) M.step }

@[expose]
def Machine.kept (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.kept M.subscription M.watching (result .done {}) M.step }

@[expose]
def Machine.misasked (M : Machine) : Machine := { M with step := Serve.misasked M.step }

@[expose]
def Machine.asksNone (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.asksNone reader M.step }

@[expose]
def Machine.watchesNone (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.watchesNone result M.watching M.step }

@[expose]
def Machine.unbounded (M : Machine) : Machine :=
  { M with watching := fun _ _ => some (.asked false) }

@[expose]
def Machine.overdue (M : Machine) : Machine :=
  { M with watching := fun s id => (M.watching s id).map Watch.overdue }

@[expose]
def Machine.unasked (M : Machine) (J : Json) : Machine :=
  { M with step := rewrites (unaskedAt J M.phase) M.step }

@[expose]
def Machine.overflowing (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client Call.watches fun s id =>
          decide (M.subscription s ≠ some id) && (M.watching s id).isNone)
        M.step }

@[expose]
def Machine.rewatching (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client Call.watches fun s id => (M.watching s id).isSome)
        M.step }

@[expose]
def Machine.shadowing (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client Call.watches fun s id =>
          decide (M.subscription s = some id))
        M.step }

@[expose]
def Machine.subscribingOverWatch (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client (· == .subscribe {}) fun s id => (M.watching s id).isSome)
        M.step }

@[expose]
def Machine.resubscribing (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client (· == .subscribe {}) fun s _ => (M.subscription s).isSome)
        M.step }

@[expose]
def Machine.screenAsHistory (M : Machine) (J : Json) : Machine :=
  { M with step := retold J Call.historyOfScreen M.step }

@[expose]
def Machine.escalating (M : Machine) (J : Json) : Machine :=
  { M with step := retold J Call.writableOfReadOnly M.step }

@[expose]
def Machine.deescalating (M : Machine) (J : Json) : Machine :=
  { M with step := retold J Call.readOnlyOfWritable M.step }

@[expose]
def Machine.neverReady (M : Machine) : Machine :=
  { M with step := Serve.neverReady M.phase M.step }

@[expose]
def Machine.detachKept (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.detachKept reader M.watching M.step }

@[expose]
def Machine.unsubscribeKept (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.unsubscribeKept reader M.watching M.step }

@[expose]
def Machine.unsubscribedUnanswered (M : Machine) : Machine :=
  { M with step := Serve.unsubscribedUnanswered M.step }

@[expose]
def Machine.unsubscribedUnsettled (M : Machine) : Machine :=
  { M with step := Serve.unsubscribedUnsettled M.step }

@[expose]
def Machine.unanswered (M : Machine) : Machine := { M with step := Serve.unanswered M.step }

@[expose]
def Machine.unopened (M : Machine) : Machine := { M with step := Serve.unopened M.step }

@[expose]
def Machine.unnoted (M : Machine) : Machine := { M with step := Serve.unnoted M.step }

@[expose]
def Machine.toldless (M : Machine) : Machine := { M with told := fun _ => none }

@[expose]
def Machine.latestless (M : Machine) : Machine := { M with latest := fun _ => none }

@[expose]
def Machine.keepsOn (o : Watch.Occasion) (k : Watch.Kind) (M : Machine) : Machine :=
  { M with step := Serve.keepsOn o k M.watching M.step }

@[expose]
def Machine.lookSends (k : Watch.Kind) (M : Machine) : Machine :=
  { M with step := Serve.lookSends k M.watching M.step }

@[expose]
def Machine.lookFlushes (k : Watch.Kind) (M : Machine) : Machine :=
  { M with step := Serve.lookFlushes k M.watching M.step }

@[expose]
def Machine.mutesOn (o : Watch.Occasion) (k : Watch.Kind) (M : Machine) : Machine :=
  { M with step := Serve.mutesOn o k M.watching M.step }

@[expose]
def Machine.answersOn (o : Watch.Occasion) (k : Watch.Kind) (M : Machine)
    (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.answersOn o k M.watching result M.step }

@[expose]
def Machine.historyShown (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.historyShown M.watching result M.step }

@[expose]
def Machine.screenUnshown (M : Machine) (result : Api.Found → Shows → Value) : Machine :=
  { M with step := Serve.screenUnshown M.watching result M.step }

@[expose]
def Machine.dropsUnsent (M : Machine) : Machine :=
  { M with step := Serve.dropsUnsent M.watching M.step }

@[expose]
def Machine.unopenedUpdate (M : Machine) : Machine :=
  { M with step := Serve.unopenedUpdate M.watching M.step }

@[expose]
def Machine.notifiesFirst (M : Machine) : Machine :=
  { M with step := Serve.notifiesFirst M.step }

@[expose]
def Machine.lossy (M : Machine) : Machine := { M with step := Serve.lossy M.watching M.step }

@[expose]
def Machine.emptyOutput (M : Machine) : Machine :=
  { M with step := Serve.emptyOutput M.watching M.step }

@[expose]
def Machine.holdsUpdates (M : Machine) : Machine :=
  { M with step := Serve.holdsUpdates M.step }

@[expose]
def Machine.unsaid (M : Machine) : Machine := { M with step := Serve.unsaid M.step }

@[expose]
def Machine.unrecorded (M : Machine) : Machine := { M with step := Serve.unrecorded M.step }

@[expose]
def Machine.endsDone (done : Value) (M : Machine) : Machine :=
  { M with step := Serve.endsDone done M.step }

@[expose]
def Machine.endsRefused (refusal : Value) (M : Machine) : Machine :=
  { M with step := Serve.endsRefused refusal M.step }

@[expose]
def Machine.chattyScreen (M : Machine) : Machine :=
  { M with step := Serve.chattyScreen M.watching M.step }

@[expose]
def Machine.tableAsAttach (M : Machine) : Machine :=
  { M with step := Serve.tableAsAttach M.step }

@[expose]
def Machine.partedLook (M : Machine) : Machine := { M with step := Serve.partedLook M.step }

@[expose]
def Machine.partedToTold (M : Machine) : Machine :=
  { M with step := Serve.partedToTold M.watching M.step }

@[expose]
def Machine.partedEnds (M : Machine) : Machine := { M with step := Serve.partedEnds M.step }

@[expose]
def Machine.passless (M : Machine) : Machine := { M with step := Serve.passless M.step }

@[expose]
def Machine.stillQuiet (M : Machine) : Machine :=
  { M with step := Serve.stillQuiet M.watching M.step }

@[expose]
def Machine.keysTyped (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.keysTyped reader M.step }

@[expose]
def Machine.hostless (a : Watch.Opener) (M : Machine) : Machine :=
  { M with step := Serve.hostless a M.step }

@[expose]
def Machine.tellsOnce (M : Machine) : Machine :=
  { M with step := Serve.tellsOnce M.subscription M.step }

@[expose]
def Machine.retells (M : Machine) : Machine := { M with step := Serve.retells M.step }

@[expose]
def Machine.forgetsLatest (M : Machine) : Machine :=
  { M with step := Serve.forgetsLatest M.step }

@[expose]
def Machine.openingNotifies (M : Machine) : Machine :=
  { M with step := Serve.openingNotifies M.step }

@[expose]
def Machine.opensOnce (M : Machine) : Machine :=
  { M with step := Serve.opensOnce M.told M.step }

@[expose]
def Machine.openedEmpty (M : Machine) : Machine := { M with step := Serve.openedEmpty M.step }

@[expose]
def Machine.closesWhenEmpty (M : Machine) : Machine :=
  { M with step := Serve.closesWhenEmpty M.subscription M.step }

@[expose]
def Machine.forgetsOnAnswer (M : Machine) : Machine :=
  { M with step := Serve.forgetsOnAnswer M.subscription M.step }

@[expose]
def Machine.sampledTold (M : Machine) : Machine := { M with step := Serve.sampledTold M.step }

@[expose]
def Machine.firstListingOnly (M : Machine) : Machine :=
  { M with step := Serve.firstListingOnly M.step }

@[expose]
def Machine.subscribedAtStart (M : Machine) : Machine :=
  { M with
    subscription := fun s =>
      match M.phase s with
      | .ready _ => M.subscription s
      | _ => some (.integer 0)
    step := atReady M.phase (subscribeRequest (.integer 0)) M.step }

@[expose]
def Machine.watchedAtStart (M : Machine) : Machine :=
  { M with
    watching := fun s id =>
      match M.phase s with
      | .ready _ => M.watching s id
      | _ => if id = .integer 0 then some (.asked false) else M.watching s id
    step := atReady M.phase (screenRequest (.integer 0)) M.step }

@[expose]
def Machine.flagged (M : Machine) (emptyTold emptyLatest : Bool) : Machine where
  State := M.State × Bool
  init := (M.init, true)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := if emptyTold && s.2 then some [] else M.told s.1
  latest s := if emptyLatest && s.2 then some [] else M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  noticeMs := M.noticeMs
  step s ev :=
    (((M.step s.1 ev).1, s.2 && decide (M.subscription (M.step s.1 ev).1 = M.subscription s.1)),
      (M.step s.1 ev).2)

@[expose]
def Machine.toldAtStart (M : Machine) : Machine := M.flagged true false

@[expose]
def Machine.latestAtStart (M : Machine) : Machine := M.flagged false true

@[expose]
def Machine.toldOnOpen (M : Machine) : Machine :=
  { M with step := Serve.toldOnOpen M.subscription M.step }

@[expose]
def Machine.dropsWatchOnAnswer (M : Machine) : Machine :=
  { M with step := dropsOnAnswer M.step }

@[expose]
def Machine.withUntold (M : Machine) (extra : M.State → Event → List Effect) : Machine :=
  { M with step := addsUntold M.phase M.told extra M.step }

@[expose]
def Machine.writesUntold (M : Machine) : Machine :=
  M.withUntold (Serve.writesUntold M.subscription)

@[expose]
def Machine.samplesLoud (M : Machine) : Machine :=
  M.withUntold (Serve.samplesLoud M.subscription)

@[expose]
def Machine.answersFree (M : Machine) : Machine := M.withUntold fun _ => Serve.answersFree

@[expose]
def Machine.performsFree (M : Machine) : Machine := M.withUntold (Serve.performsFree M.client)

@[expose]
def Machine.screensFree (M : Machine) : Machine := M.withUntold (Serve.screensFree M.watching)

@[expose]
def Machine.respondsFree (M : Machine) : Machine := M.withUntold fun _ => Serve.respondsFree

@[expose]
def Machine.repliesFree (M : Machine) : Machine := M.withUntold (Serve.repliesFree M.watching)

@[expose]
def Machine.relaysFree (M : Machine) : Machine := M.withUntold (Serve.relaysFree M.watching)

@[expose]
def Machine.addsAt (M : Machine) (extra : M.State → Event → List Effect) : Machine :=
  { M with step := Serve.addsAt extra M.step }

@[expose]
def Machine.answersEnd (M : Machine) : Machine :=
  M.addsAt (Serve.answersEnd M.phase M.watching)

@[expose]
def Machine.answersLook (M : Machine) : Machine :=
  M.addsAt (Serve.answersLook M.phase M.watching)

@[expose]
def Machine.notifiesRead (M : Machine) : Machine :=
  M.addsAt (Serve.notifiesRead M.phase M.watching)

@[expose]
def Machine.answersDetach (M : Machine) (reader : FromValue Method) : Machine :=
  M.addsAt (Serve.answersDetach reader M.phase M.watching)

@[expose]
def Machine.relaysTwice (M : Machine) : Machine :=
  { M with step := Serve.twice Serve.relayedAlone M.step }

@[expose]
def Machine.answersUnsubscribeTwice (M : Machine) : Machine :=
  { M with step := Serve.twice Serve.answeredUnsubscribing M.step }

@[expose]
def Machine.settlesTwice (M : Machine) : Machine :=
  { M with step := Serve.twice Serve.repliedUnsubscribing M.step }

@[expose]
def Machine.endsAskedTwice (M : Machine) : Machine :=
  { M with step := Serve.twice (Serve.answeredAsked M.watching) M.step }

@[expose]
def Machine.closesTwice (M : Machine) : Machine :=
  { M with step := Serve.twice (Serve.closedOpen M.watching) M.step }

@[expose]
def Machine.subscribesTwice (M : Machine) : Machine :=
  { M with step := Serve.twice Serve.subscribedAgain M.step }

@[expose]
def Machine.sendsTwice (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.twice (Serve.sentAgain reader M.step) M.step }

@[expose]
def Machine.performsAs (M : Machine) (request : Api.Request) : Machine :=
  { M with step := Serve.performsAs request M.step }

@[expose]
def Machine.traded (M : Machine) (J : Json) : Machine :=
  { M with
    step := Serve.reanswered J.reader (Serve.traded J M.phase M.subscription M.watching) M.step }

@[expose]
def Machine.unsubscribedDone (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      Serve.reanswered J.reader
        (Serve.batchAnswered J.reader M.phase Method.unsubscribes (.ok (J.result .done {})))
        M.step }

@[expose]
def Machine.controlsDone (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      Serve.reanswered J.reader
        (Serve.batchAnswered J.reader M.phase Method.controls (.ok (J.result .done {}))) M.step }

@[expose]
def Machine.unsupportedAgain (M : Machine) (reader : FromValue Method) : Machine :=
  { M with step := Serve.reanswered reader (Serve.initializedAgain reader M.phase) M.step }

@[expose]
def Machine.asAlone (M : Machine) (J : Json) : Machine :=
  { M with
    step :=
      Serve.reanswered J.reader
        (Serve.batchAnswered J.reader M.phase Method.subscribes (.ok (J.result .refused {})))
        M.step }

@[expose]
def foremost (t : Turn) (ts : List Turn) : List Turn := if t ∈ ts then t :: ts.erase t else ts

@[expose]
def Machine.unqueued (M : Machine) : Machine := { M with turns := fun _ => [] }

@[expose]
def Machine.favouring (a : Id) (M : Machine) : Machine :=
  { M with turns := fun s => foremost (.watch a) (M.turns s) }

@[expose]
def Machine.tableFirst (M : Machine) : Machine :=
  { M with turns := fun s => foremost .table (M.turns s) }

@[expose]
def Machine.newestFirst (M : Machine) : Machine :=
  { M with turns := fun s => (M.turns s).reverse }

@[expose]
def Machine.repeated (M : Machine) : Machine :=
  { M with turns := fun s => M.turns s ++ M.turns s }

@[expose]
def Machine.alwaysTable (M : Machine) : Machine :=
  { M with
    turns := fun s =>
      if (M.subscription s).isSome ∧ Turn.table ∉ M.turns s then M.turns s ++ [.table]
      else M.turns s }

@[expose]
def Machine.ghost (id : Id) (M : Machine) : Machine :=
  { M with turns := fun s => M.turns s ++ [.watch id] }

@[expose]
def Machine.unlined (M : Machine) : Machine := { M with lines := fun _ => [] }

@[expose]
def Machine.doubled (M : Machine) : Machine :=
  { M with lines := fun s => (M.lines s).map fun line => line ++ line }

@[expose]
def Machine.unerased (M : Machine) : Machine :=
  { M with
    step := fun s ev =>
      match ev with
      | .answered (.call _) .. => (s, (M.step s ev).2)
      | _ => M.step s ev }

@[expose]
def reanswerAt {σ : Type} (lines : σ → List (List Nat)) (s : σ) : Event → Option (List Effect)
  | .answered (.call ticket) .. =>
    if ticket ∈ (lines s).flatten then none else some [.respond .null]
  | _ => none

@[expose]
def Machine.reanswering (M : Machine) : Machine :=
  { M with step := rewrites (reanswerAt M.lines) M.step }

@[expose]
def Machine.forgetful (M : Machine) : Machine where
  State := M.State × Bool
  init := (M.init, false)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := if s.2 then [] else M.lines s.1
  listings s := M.listings s.1
  noticeMs := M.noticeMs
  step s ev :=
    (((M.step s.1 ev).1,
        s.2 ||
          match ev with
          | .writable => true
          | _ => false),
      (M.step s.1 ev).2)

@[expose]
def Machine.forgetfulAtEnd (M : Machine) : Machine where
  State := M.State × Bool
  init := (M.init, false)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := if s.2 then [] else M.lines s.1
  listings s := M.listings s.1
  noticeMs := M.noticeMs
  step s ev :=
    (((M.step s.1 ev).1,
        s.2 ||
          match ev with
          | .ended => true
          | _ => false),
      (M.step s.1 ev).2)

@[expose]
def Machine.exitsAtEnd (M : Machine) : Machine where
  State := M.State × Bool
  init := (M.init, false)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  noticeMs := M.noticeMs
  step s ev :=
    (((M.step s.1 ev).1,
        s.2 ||
          match ev with
          | .ended => true
          | _ => false),
      if s.2 then [] else (M.step s.1 ev).2)

@[expose]
def Machine.relisting (M : Machine) : Machine :=
  { M with
    step := fun s ev =>
      match ev with
      | .answered (.stream _) .. => (s, (M.step s ev).2)
      | _ => M.step s ev }

@[expose]
def unlistedAt {σ : Type} (listings : σ → List Id) (s : σ) : Event → Option (List Effect)
  | .answered (.stream id) .. => if id ∈ listings s then none else some [.answer id .null]
  | _ => none

@[expose]
def Machine.unlisted (M : Machine) : Machine :=
  { M with step := rewrites (unlistedAt M.listings) M.step }

@[expose]
def Machine.forgetsAmid (M : Machine) : Machine where
  State := M.State × List Nat
  init := (M.init, [])
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  noticeMs := M.noticeMs
  step s ev :=
    (((M.step s.1 ev).1,
        match ev with
        | .received _ => s.2 ++ tickets (M.step s.1 ev).2
        | .answered .. => s.2
        | _ => []),
      match ev with
      | .answered (.call ticket) .. => if ticket ∈ s.2 then (M.step s.1 ev).2 else []
      | _ => (M.step s.1 ev).2)

@[expose]
def Machine.unpipelined (M : Machine) : Machine where
  State := M.State × List Nat
  init := (M.init, [])
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  noticeMs := M.noticeMs
  step s ev :=
    (((M.step s.1 ev).1,
        match ev with
        | .received _ =>
          if tickets (M.step s.1 ev).2 = [] then s.2 else tickets (M.step s.1 ev).2
        | _ => s.2),
      match ev with
      | .answered (.call ticket) .. => if ticket ∈ s.2 then (M.step s.1 ev).2 else []
      | _ => (M.step s.1 ev).2)

@[expose]
def Machine.unnoticing (M : Machine) : Machine :=
  { M with
    step := fun s ev =>
      match ev with
      | .ticked => (s, [])
      | _ => M.step s ev }

@[expose]
def Machine.noticingIdle (M : Machine) : Machine :=
  { M with
    step := fun s ev =>
      match ev, M.phase s with
      | .ticked, .ready _ => (s, [Effect.pending])
      | _, _ => M.step s ev }

@[expose]
def Machine.noticingEarly (M : Machine) : Machine :=
  { M with
    step := fun s ev =>
      match ev, M.phase s with
      | .ticked, .ready _ => M.step s ev
      | .ticked, _ => (s, [Effect.pending])
      | _, _ => M.step s ev }

@[expose]
def Machine.tickForgets (M : Machine) : Machine :=
  { M with
    step := fun s ev =>
      match ev with
      | .ticked => (M.init, (M.step s ev).2)
      | _ => M.step s ev }

@[expose]
def Machine.sparse (M : Machine) : Machine := { M with noticeMs := Patience.remoteWaitMs }

@[expose]
def Here.mute (H : Here) : Here :=
  { H with
    becomes := fun modes size handed =>
      match handed with
      | .type _ => []
      | handed => H.becomes modes size handed }

@[expose]
def Here.freshKeys (H : Here) : Here :=
  { H with
    becomes := fun modes size handed =>
      match handed with
      | .keys events => H.becomes {} size (.keys events)
      | handed => H.becomes modes size handed }

@[expose]
def Here.unasked (H : Here) : Here :=
  { H with
    becomes := fun modes size handed =>
      (H.becomes modes size handed).filter fun
        | .asked => false
        | _ => true }

@[expose]
def Here.agrees (H : Here) : Here :=
  { H with
    answers := fun name total heard =>
      match heard with
      | .typed count => H.answers name count (.typed count)
      | heard => H.answers name total heard }

@[expose]
def Here.wordless (H : Here) : Here :=
  { H with
    answers := fun name total heard =>
      (H.answers name total heard).mapError fun e => { e with message := "" } }

@[expose]
def Remote.unshaken (messages : List Value) (_ : UInt32) : Remote.Heard :=
  match (Remote.answerOf messages 2 "result").bind (member? "answer") with
  | some (.string "done") => .answered .done { records? := some [] }
  | _ => .silent

@[expose]
def RemoteClient.unshaken (R : RemoteClient) : RemoteClient := { R with heard := Remote.unshaken }

@[expose]
def Remote.methodless : Value → Value
  | .table members => .tableOf (members.toList.filter fun member => member.1 != "method")
  | message => message

@[expose]
def RemoteClient.methodless (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (messages.map Remote.methodless) }

@[expose]
def Remote.stamped : Value → Value
  | .table members =>
    .tableOf
      ((members.toList.filter fun member => member.1 != "jsonrpc") ++ [("jsonrpc", .string "2.0")])
  | message => message

@[expose]
def RemoteClient.stamped (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (messages.map Remote.stamped) }

@[expose]
def Remote.errorless : Value → Value
  | .table members =>
    if (members.toList.lookup "result").isSome then
      .tableOf (members.toList.filter fun member => member.1 != "error")
    else .table members
  | message => message

@[expose]
def RemoteClient.errorless (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (messages.map Remote.errorless) }

@[expose]
def Remote.takesLater : List Value → List Value
  | [] => []
  | message :: rest =>
    match ExactJSON.RPC.response? message with
    | some (id, .error _) =>
      if rest.any fun later => (ExactJSON.RPC.response? later).any fun read => read.1 == id then
        Remote.takesLater rest
      else message :: Remote.takesLater rest
    | _ => message :: Remote.takesLater rest

@[expose]
def RemoteClient.takesLater (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (Remote.takesLater messages) }

@[expose]
def Remote.anyBuild (messages : List Value) : List Value :=
  messages.map
    (Remote.withMember "result"
      (Remote.withMember "serverInfo"
        (Remote.withMember "build" fun _ => .integer Remote.floor)))

@[expose]
def RemoteClient.anyBuild (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (Remote.anyBuild messages) }

@[expose]
def Remote.dropsFloor (messages : List Value) : List Value :=
  messages.filter fun message =>
    ((member? "result" message).bind (member? "serverInfo")).bind (member? "build") !=
      some (.integer Remote.floor)

@[expose]
def RemoteClient.dropsFloor (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (Remote.dropsFloor messages) }

@[expose]
def RemoteClient.crossed (R : RemoteClient) : RemoteClient :=
  { R with
    call := fun request name input =>
      R.call (if request.op = .detach then .kill name else request) name input }

@[expose]
def Remote.undecoded (_ : Id) (message : Value) : List Session.Wire.Msg :=
  match (member? "params" message).bind (member? "data") with
  | some (.string text) =>
    [.output (text.toList.map fun c => c.toNat.toUInt8)] ++
      (if ((member? "params" message).bind (member? "closed")).isSome then [.err []] else [])
  | _ => []

@[expose]
def RemoteClient.undecoded (R : RemoteClient) : RemoteClient := { R with relay := Remote.undecoded }

@[expose]
def Remote.outputRequest : Value → Value
  | .table members =>
    match members.toList.lookup "method" with
    | some (.string "session/output") =>
      .tableOf (members.toList.filter fun member => member.1 != "id")
    | _ => .table members
  | message => message

@[expose]
def RemoteClient.outputRequest (R : RemoteClient) : RemoteClient :=
  { R with relay := fun id message => R.relay id (Remote.outputRequest message) }

@[expose]
def RemoteClient.mute (R : RemoteClient) : RemoteClient :=
  { R with
    heard := fun messages status =>
      match R.heard messages status with
      | .refused => .silent
      | heard => heard }

@[expose]
def RemoteClient.byStatus (R : RemoteClient) : RemoteClient :=
  { R with
    found := fun answer _ => .ended (.program (.exited (Os.Answer.standard answer).toUInt8)) }

@[expose]
def RemoteClient.unscrubbed (R : RemoteClient) : RemoteClient :=
  { R with said := fun host shows => (shows.said?.getD []).map fun text => host ++ ": " ++ text }

@[expose]
def RemoteClient.unqualified (R : RemoteClient) : RemoteClient :=
  { R with rows := fun _ records => records }

@[expose]
def RemoteClient.nameOnly (R : RemoteClient) : RemoteClient :=
  { R with
    rows := fun host records =>
      (R.rows host records).map fun row => Linger.Display.Listing.Record.ofRow [("name", row.key)] }

@[expose]
def Remote.unsplit (relay : Id → Value → List Session.Wire.Msg) (id : Id) (message : Value) :
    List Session.Wire.Msg :=
  if Session.Wire.shown (relay id message) = [] then relay id message
  else .output (Session.Wire.shown (relay id message)) :: (relay id message).filter (·.ends)

@[expose]
def RemoteClient.unsplit (R : RemoteClient) : RemoteClient :=
  { R with relay := Remote.unsplit R.relay }

@[expose]
def Remote.endless (relay : Id → Value → List Session.Wire.Msg) (id : Id) (message : Value) :
    List Session.Wire.Msg :=
  (relay id message).filter fun m => !m.ends

@[expose]
def RemoteClient.endless (R : RemoteClient) : RemoteClient :=
  { R with relay := Remote.endless R.relay }

@[expose]
def Remote.unnamed (keys : Id → List UInt8 → Value) (_ : Id) (bytes : List UInt8) : Value :=
  keys .null bytes

@[expose]
def RemoteClient.unnamed (R : RemoteClient) : RemoteClient :=
  { R with keys := Remote.unnamed R.keys }

@[expose]
def Remote.textKeys (id : Id) (bytes : List UInt8) : Value :=
  Keys.json { data := String.ofList (bytes.map fun b => Char.ofNat b.toNat), subscription := id }

@[expose]
def RemoteClient.textKeys (R : RemoteClient) : RemoteClient := { R with keys := Remote.textKeys }

@[expose]
def RemoteClient.silent (R : RemoteClient) : RemoteClient := { R with handshake := fun _ => "" }

@[expose]
def Remote.reordered (render : Value → String) (client : String) : String :=
  Remote.notification render "initialized" (NoParams.json {}) ++
    Remote.request render 1 "initialize"
      (Initialize.json
        { capabilities? := some {}, clientInfo := { name := client, version? := none },
          protocolVersion := protocolVersion })

@[expose]
def RemoteClient.reordered (R : RemoteClient) : RemoteClient :=
  { R with handshake := Remote.reordered write }

@[expose]
def Remote.unversioned (render : Value → String) (client : String) : String :=
  Remote.request render 1 "initialize"
      (.tableOf
        [("capabilities", NoParams.json {}),
          ("clientInfo", Info.json { name := client, version? := none })]) ++
    Remote.notification render "initialized" (NoParams.json {})

@[expose]
def RemoteClient.unversioned (R : RemoteClient) : RemoteClient :=
  { R with handshake := Remote.unversioned write }

@[expose]
def RemoteClient.callless (R : RemoteClient) : RemoteClient :=
  { R with lines := fun client _ _ => R.handshake client }

@[expose]
def RemoteClient.renumbered (R : RemoteClient) : RemoteClient :=
  { R with request := fun id => R.request (id + 1) }

@[expose]
def RemoteClient.sizeless (R : RemoteClient) : RemoteClient :=
  { R with
    up := fun id name command message => (R.up id name command message).take 1 }

@[expose]
def RemoteClient.deaf (R : RemoteClient) : RemoteClient := { R with noted := fun _ _ => [] }

@[expose]
def RemoteClient.dropping (R : RemoteClient) : RemoteClient :=
  { R with forwarded := fun _ _ _ _ => "" }

@[expose]
def RemoteClient.staying (R : RemoteClient) : RemoteClient := { R with leave := fun _ _ => "" }

@[expose]
def RemoteClient.writableTable (R : RemoteClient) : RemoteClient :=
  { R with tabling := fun name _ => R.tabling name false }

@[expose]
def RemoteClient.padded (R : RemoteClient) : RemoteClient :=
  { R with
    call := fun request name input =>
      match request with
      | .attach false _ command =>
        some
          ("session/attach",
            Attaching.json
              { command? := if command.isEmpty then none else some command, name,
                readOnly? := some false })
      | _ => R.call request name input }

@[expose]
def RemoteClient.deafHost (R : RemoteClient) : RemoteClient :=
  { R with hostFeed := fun held _ => (held, #[]) }

@[expose]
def HostLine.capped : HostLine → HostLine
  | .text bytes => if bytes.size ≤ lineCap then .text bytes else .overlong
  | .overlong => .overlong

@[expose]
def RemoteClient.serveCapped (R : RemoteClient) : RemoteClient :=
  { R with
    hostFeed := fun held bytes =>
      ((R.hostFeed held bytes).1, (R.hostFeed held bytes).2.map HostLine.capped) }

@[expose]
def RemoteClient.hoarding (R : RemoteClient) : RemoteClient :=
  { R with
    H := R.H × List UInt8
    hostStart := (R.hostStart, [])
    hostFeed := fun held bytes =>
      (((R.hostFeed held.1 bytes).1, held.2 ++ bytes.data.toList), (R.hostFeed held.1 bytes).2) }

namespace Table

@[expose]
def Peer.framesFirst {σ : Type} (start : String → Bool → σ × List Peer.Effect) (name : String)
    (ro : Bool) : σ × List Peer.Effect :=
  ((start name ro).1,
    .write
        (notification "screen/changed"
          (Frame.json
            { version := 1, rows := 0, cols := 0, changed := [],
              cursor := { x := 0, y := 0, visible := true }, title := "" })) ::
      (start name ro).2)

@[expose]
def Peer.typist {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (_, "ui/input", params) =>
      ((step s (.pane (.ok v))).1,
        .ask (request (.integer 0) "session/input" params) :: (step s (.pane (.ok v))).2)
    | _ => step s (.pane (.ok v))
  | ev => step s ev

inductive Peer.Kind where
  | input
  | resize
  deriving DecidableEq

@[expose]
def Peer.Kind.method : Peer.Kind → String
  | .input => "ui/input"
  | .resize => "ui/resize"

@[expose]
def Peer.eagerOn {σ : Type} (k : Peer.Kind) (step : σ → Peer.Event → σ × List Peer.Effect)
    (s : σ) : Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, method, _) =>
      if method = k.method then
        ((step s (.pane (.ok v))).1,
          .write (ExactJSON.RPC.response id (.ok (Peer.answer 0))) :: (step s (.pane (.ok v))).2)
      else step s (.pane (.ok v))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.lateParser {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.error why) =>
    ((step s (.pane (.error why))).1,
      [.write (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError why)))])
  | ev => step s ev

inductive Peer.Start where
  | state
  | table

@[expose]
def Peer.startsWritable {σ : Type} (p : Peer.Start) (start : String → Bool → σ × List Peer.Effect)
    (name : String) (ro : Bool) : σ × List Peer.Effect :=
  match p with
  | .state => ((start name false).1, (start name ro).2)
  | .table => ((start name ro).1, (start name false).2)

@[expose, instance_reducible]
def Peer.Control.crossed (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«ui/resize» cols rows) => .ok (.«ui/resize» rows cols)
    | read => read
  view := reader.view

@[expose]
def Peer.Control.squared (w : Value) : Value :=
  match (member? "ui/resize" w).bind (member? "cols"), (member? "ui/resize" w).bind (member? "rows")
  with
  | some cols, none => .tableOf [("ui/resize", .tableOf [("cols", cols), ("rows", cols)])]
  | _, _ => w

@[expose, instance_reducible]
def Peer.Control.square (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? w := reader.fromValue? (Peer.Control.squared w)
  view w := reader.view (Peer.Control.squared w)

@[expose, instance_reducible]
def Peer.Control.blindToMany (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? := reader.fromValue?
  view
    | .table members =>
      if members.toList.length ≤ 1 then reader.view (.table members) else .tableOf []
    | w => reader.view w

@[expose, instance_reducible]
def Peer.Control.strict (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? w :=
    match reader.fromValue? w with
    | .ok a => if Peer.Control.json a = w then .ok a else .error "no control's object"
    | .error e => .error e
  view w := w

@[expose]
def Peer.Control.positional : Value → Bool
  | .table (.cons _ _ (.array _) .nil) => true
  | _ => false

@[expose, instance_reducible]
def Peer.Control.blindToArrays (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? := reader.fromValue?
  view w := if Peer.Control.positional w then .tableOf [] else reader.view w

@[expose, instance_reducible]
def Peer.Control.saying (why : String) (reader : FromValue Peer.Control) :
    FromValue Peer.Control where
  fromValue? w := (reader.fromValue? w).mapError fun _ => why
  view := reader.view

@[expose]
def Peer.refusingBy {σ : Type} (reader : FromValue Peer.Control) (ended : σ → Bool)
    (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) : Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, method, params) =>
      match Peer.refusal reader method params with
      | some e => (s, if ended s then [] else [.write (ExactJSON.RPC.response id (.error e))])
      | none => step s (.pane (.ok v))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.restarts {σ : Type} (start : String → Bool → σ × List Peer.Effect)
    (readOnly ended : σ → Bool) (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (ev : Peer.Event) : σ × List Peer.Effect :=
  if ended s then ((start "" (readOnly s)).1, []) else step s ev

@[expose]
def Peer.unclosed (message : Value) : Value :=
  match member? "method" message, member? "params" message with
  | some (.string "session/table/changed"), some (.table members) =>
    notification "session/table/changed" (.tableOf (members.toList.filter fun m => m.1 != "closed"))
  | _, _ => message

@[expose]
def Peer.unclosing {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message => step s (.serve (Peer.unclosed message))
  | ev => step s ev

inductive Peer.Occasion where
  | update
  | answer
  | refusal
  deriving DecidableEq

@[expose]
def Peer.Event.occasion? : Peer.Event → Option Peer.Occasion
  | .serve message =>
    if member? "method" message = some (.string "session/table/changed") then some .update
    else if member? "id" message = some Peer.table.value then
      if (member? "result" message).isSome then some .answer
      else if (member? "error" message).isSome then some .refusal else none
    else none
  | .pane _ => none

@[expose]
def Peer.keepsOn {σ : Type} (o : Peer.Occasion) (step : σ → Peer.Event → σ × List Peer.Effect)
    (s : σ) (ev : Peer.Event) : σ × List Peer.Effect :=
  if ev.occasion? = some o then (s, (step s ev).2) else step s ev

@[expose]
def Peer.dataless {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.error why) =>
    ((step s (.pane (.error why))).1,
      (step s (.pane (.error why))).2.map fun
        | .write _ =>
          .write
            (ExactJSON.RPC.response .null
              (.error { ExactJSON.RPC.parseError why with data? := none }))
        | effect => effect)
  | ev => step s ev

@[expose]
def Peer.ignoresInvalid {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | none => ((step s (.pane (.ok v))).1, [])
    | some _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.nullId {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (none, method, params) => step s (.pane (.ok (request .null method params)))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.nullRefusal {σ : Type} (reader : FromValue Peer.Control)
    (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) : Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match Peer.refusal reader method params with
      | some e => ((step s (.pane (.ok v))).1, [.write (ExactJSON.RPC.response .null (.error e))])
      | none => step s (.pane (.ok v))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.takesRefusals {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match (member? "id" message).bind ExactJSON.RPC.RequestId.of?, member? "error" message with
    | some key, some _ =>
      if key = Peer.table then step s (.serve message)
      else step s (.serve (ExactJSON.RPC.response key (.ok .null)))
    | _, _ => step s (.serve message)
  | ev => step s ev

@[expose]
def Peer.sizesTwice {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, "ui/resize", _) =>
      ((step s (.pane (.ok v))).1,
        (step s (.pane (.ok v))).2 ++ (Peer.asks (step s (.pane (.ok v))).2).map .ask)
    | _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.passesThrough {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match member? "method" message with
    | some (.string "session/table/changed") => step s (.serve message)
    | some _ => ((step s (.serve message)).1, (step s (.serve message)).2 ++ [.write message])
    | none => step s (.serve message)
  | ev => step s ev

@[expose]
def Peer.wholeParams {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match member? "method" message, member? "params" message with
    | some (.string "session/table/changed"), some params =>
      ((step s (.serve message)).1,
        (step s (.serve message)).2.map fun
          | .write _ => .write (notification "screen/changed" params)
          | effect => effect)
    | _, _ => step s (.serve message)
  | ev => step s ev

@[expose]
def Peer.asksAtUpdate {σ : Type} (ended : σ → Bool) (step : σ → Peer.Event → σ × List Peer.Effect)
    (s : σ) (ev : Peer.Event) : σ × List Peer.Effect :=
  if ev.occasion? = some .update ∧ ended s = false then
    ((step s ev).1,
      (step s ev).2 ++
        [.ask
            (request (.string "extra") "session/input"
              (Keys.json { data := "Aw==", subscription := Peer.table }))])
  else step s ev

@[expose]
def Peer.writesAtIgnored {σ : Type} (ended : σ → Bool) (version : σ → Nat)
    (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) : Peer.Event → σ × List Peer.Effect
  | .serve message =>
    if (step s (.serve message)).2.isEmpty = true ∧ ended s = false then
      ((step s (.serve message)).1,
        [.write (notification "screen/changed" (.tableOf [("version", .integer (version s))]))])
    else step s (.serve message)
  | ev => step s ev

@[expose]
def Peer.framesRequests {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match ExactJSON.RPC.request? message with
    | some (some _, method, params) => step s (.serve (notification method params))
    | _ => step s (.serve message)
  | ev => step s ev

@[expose]
def Peer.keyless {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, "ui/keys", _) => (s, [])
    | _ => step s (.pane (.ok v))
  | ev => step s ev

@[expose]
def Peer.Machine.keyless (P : Peer.Machine) : Peer.Machine := { P with step := Peer.keyless P.step }

@[expose]
def Peer.Machine.framesFirst (P : Peer.Machine) : Peer.Machine :=
  { P with start := Peer.framesFirst P.start }

@[expose]
def helloOne : Value :=
  notification "serve/hello"
    (.tableOf [("protocol", .string "serve-table"), ("version", .integer 1)])

@[expose]
def Peer.oldHello {σ : Type} (start : String → Bool → σ × List Peer.Effect) (name : String)
    (ro : Bool) : σ × List Peer.Effect :=
  ((start name ro).1, .write helloOne :: (start name ro).2.drop 1)

@[expose]
def Peer.Machine.oldHello (P : Peer.Machine) : Peer.Machine :=
  { P with start := Peer.oldHello P.start }

@[expose]
def Peer.Machine.typist (P : Peer.Machine) : Peer.Machine := { P with step := Peer.typist P.step }

@[expose]
def Peer.Machine.eagerOn (k : Peer.Kind) (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.eagerOn k P.step }

@[expose]
def Peer.Machine.eager (P : Peer.Machine) : Peer.Machine := Peer.Machine.eagerOn .input P

@[expose]
def Peer.Machine.lateParser (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.lateParser P.step }

@[expose]
def Peer.Machine.startsWritable (p : Peer.Start) (P : Peer.Machine) : Peer.Machine :=
  { P with start := Peer.startsWritable p P.start }

@[expose]
def Peer.Machine.countsFrames (P : Peer.Machine) : Peer.Machine :=
  { P with version := fun s => P.version s + 1 }

@[expose]
def Peer.Machine.endedAlways (P : Peer.Machine) : Peer.Machine := { P with ended := fun _ => true }

@[expose]
def Peer.Machine.endedReadOnly (P : Peer.Machine) : Peer.Machine :=
  { P with readOnly := fun s => P.readOnly s || P.ended s }

@[expose]
def Peer.Machine.crossed (P : Peer.Machine) : Peer.Machine :=
  { P with reader := Peer.Control.crossed P.reader }

@[expose]
def Peer.Machine.square (P : Peer.Machine) : Peer.Machine :=
  { P with reader := Peer.Control.square P.reader }

@[expose]
def Peer.Machine.blindToMany (P : Peer.Machine) : Peer.Machine :=
  { P with reader := Peer.Control.blindToMany P.reader }

@[expose]
def Peer.Machine.strict (P : Peer.Machine) : Peer.Machine :=
  { P with
    reader := Peer.Control.strict P.reader
    step := Peer.refusingBy (Peer.Control.strict P.reader) P.ended P.step }

@[expose]
def Peer.Machine.blindToArrays (P : Peer.Machine) : Peer.Machine :=
  { P with
    reader := Peer.Control.blindToArrays P.reader
    step := Peer.refusingBy (Peer.Control.blindToArrays P.reader) P.ended P.step }

@[expose]
def Peer.Machine.saying (why : String) (P : Peer.Machine) : Peer.Machine :=
  { P with
    reader := Peer.Control.saying why P.reader
    step := Peer.refusingBy (Peer.Control.saying why P.reader) P.ended P.step }

@[expose]
def Peer.Machine.restarts (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.restarts P.start P.readOnly P.ended P.step }

@[expose]
def Peer.Machine.unclosing (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.unclosing P.step }

@[expose]
def Peer.Machine.keepsOn (o : Peer.Occasion) (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.keepsOn o P.step }

@[expose]
def Peer.Machine.dataless (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.dataless P.step }

@[expose]
def Peer.Machine.ignoresInvalid (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.ignoresInvalid P.step }

@[expose]
def Peer.Machine.nullId (P : Peer.Machine) : Peer.Machine := { P with step := Peer.nullId P.step }

@[expose]
def Peer.Machine.nullRefusal (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.nullRefusal P.reader P.step }

@[expose]
def Peer.Machine.takesRefusals (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.takesRefusals P.step }

@[expose]
def Peer.Machine.sizesTwice (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.sizesTwice P.step }

@[expose]
def Peer.Machine.passesThrough (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.passesThrough P.step }

@[expose]
def Peer.Machine.wholeParams (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.wholeParams P.step }

@[expose]
def Peer.Machine.asksAtUpdate (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.asksAtUpdate P.ended P.step }

@[expose]
def Peer.Machine.endsAtUpdate (P : Peer.Machine) : Peer.Machine where
  State := P.State × Bool
  start name ro := (((P.start name ro).1, false), (P.start name ro).2)
  readOnly s := P.readOnly s.1
  version s := P.version s.1
  ended s := P.ended s.1 || s.2
  reader := P.reader
  step s ev :=
    if s.2 then (s, [])
    else (((P.step s.1 ev).1, decide (ev.occasion? = some .update)), (P.step s.1 ev).2)

@[expose]
def Peer.Machine.forgetsAtUpdate (P : Peer.Machine) : Peer.Machine where
  State := P.State × Bool
  start name ro := (((P.start name ro).1, false), (P.start name ro).2)
  readOnly s := P.readOnly s.1
  version s := P.version s.1
  ended s := P.ended s.1
  reader := P.reader
  step s
    | .pane read => (((P.step s.1 (.pane read)).1, false), (P.step s.1 (.pane read)).2)
    | .serve message =>
      if s.2 = true ∧ (Peer.Event.serve message).occasion? = none then (s, [])
      else
        (((P.step s.1 (.serve message)).1,
            s.2 || decide ((Peer.Event.serve message).occasion? = some .update)),
          (P.step s.1 (.serve message)).2)

@[expose]
def Peer.Machine.writesAtIgnored (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.writesAtIgnored P.ended P.version P.step }

@[expose]
def Peer.Machine.endsAtMalformed (P : Peer.Machine) : Peer.Machine where
  State := P.State × Bool
  start name ro := (((P.start name ro).1, false), (P.start name ro).2)
  readOnly s := P.readOnly s.1
  version s := P.version s.1
  ended s := P.ended s.1 || s.2
  reader := P.reader
  step s ev :=
    if s.2 then (s, [])
    else
      (((P.step s.1 ev).1,
          match ev with
          | .serve message =>
            decide (member? "id" message = some Peer.table.value) &&
              (ExactJSON.RPC.response? message).isNone
          | .pane _ => false),
        (P.step s.1 ev).2)

@[expose]
def Peer.Machine.framesRequests (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.framesRequests P.step }

end Table

@[expose]
def Remote.cappedSize : Value → Value
  | .array #[.integer rows, .integer cols] =>
    .array #[.integer (min rows 1000), .integer (min cols 1000)]
  | v => v

@[expose]
def RemoteClient.tableless (R : RemoteClient) : RemoteClient :=
  { R with tableRelay := fun _ _ _ => (none, []) }

@[expose]
def RemoteClient.freshGrids (R : RemoteClient) : RemoteClient :=
  { R with tableRelay := fun id _ message => R.tableRelay id none message }

@[expose]
def RemoteClient.uncappedFrames (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      R.tableRelay id grid
        (Remote.withMember "params" (Remote.withMember "size" Remote.cappedSize) message) }

@[expose]
def RemoteClient.quietFrames (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      if member? "method" message = some (.string "session/table/changed") then
        match R.tableRelay id grid message with
        | (none, [.err _]) => (none, [])
        | taken => taken
      else R.tableRelay id grid message }

@[expose]
def RemoteClient.anyTable (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      R.tableRelay id grid
        (Remote.withMember "params" (Remote.withMember "subscription" fun _ => id.value)
          message) }

@[expose]
def RemoteClient.endlessTable (R : RemoteClient) : RemoteClient :=
  { R with tableRelay := fun id grid message => R.tableRelay id grid (Table.Peer.unclosed message) }

@[expose]
def RemoteClient.tableOnly (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      if member? "method" message = some (.string "session/table/changed") then
        R.tableRelay id grid message
      else (none, []) }

@[expose]
def RemoteClient.mutes (R : RemoteClient) : RemoteClient :=
  { R with unheard := fun host _ => R.unheard host [] }

@[expose]
def RemoteClient.rowsSilent (R : RemoteClient) : RemoteClient :=
  { R with
    listing := fun hosts =>
      (hosts.flatMap fun host =>
          (host.2.map (R.rows host.1)).getD [Linger.Display.Listing.Record.ofRow [("host", host.1)]],
        (R.listing hosts).2) }

@[expose]
def RemoteClient.listsDone (R : RemoteClient) : RemoteClient :=
  { R with listing := fun hosts => ((R.listing hosts).1, .done) }

@[expose]
def RemoteClient.hurried (R : RemoteClient) : RemoteClient :=
  { R with answerMs := fun method => (R.answerMs method).map fun _ => Os.hangMs }

@[expose]
def RemoteClient.waitsAnHour (R : RemoteClient) : RemoteClient :=
  { R with answerMs := fun method => (R.answerMs method).map fun _ => 3600000 }

@[expose]
def RemoteClient.waitsForever (R : RemoteClient) : RemoteClient :=
  { R with answerMs := fun _ => none }

@[expose]
def RemoteClient.boundsWait (R : RemoteClient) : RemoteClient :=
  { R with answerMs := fun _ => some Patience.remoteWaitMs }

@[expose]
def RemoteClient.overdueRefused (R : RemoteClient) : RemoteClient :=
  { R with overdue := fun method written => if written then .refused else R.overdue method written }

@[expose]
def RemoteClient.overdueLate (R : RemoteClient) : RemoteClient :=
  { R with overdue := fun _ _ => .late }

@[expose]
def RemoteClient.overdueDoubting (R : RemoteClient) : RemoteClient :=
  { R with overdue := fun _ _ => .untold }

@[expose]
def RemoteClient.readsDoubting (R : RemoteClient) : RemoteClient :=
  { R with overdue := fun method written => if written then .untold else R.overdue method written }

@[expose]
def RemoteClient.overdueMutes (R : RemoteClient) : RemoteClient :=
  { R with overdueSays := fun host untold _ => R.overdueSays host untold [] }

@[expose]
def RemoteClient.waitsDead (R : RemoteClient) : RemoteClient :=
  { R with deadMs := fun _ => none }

@[expose]
def RemoteClient.impatient (R : RemoteClient) : RemoteClient :=
  { R with deadMs := fun method => (R.deadMs method).map fun _ => Patience.noticeMs }

@[expose]
def RemoteClient.unscoped (R : RemoteClient) : RemoteClient :=
  { R with deadMs := fun _ => R.deadMs "session/wait" }

@[expose]
def RemoteClient.deadMutes (R : RemoteClient) : RemoteClient :=
  { R with deadSays := fun host untold _ => R.deadSays host untold [] }

@[expose]
def RemoteClient.deadCertain (R : RemoteClient) : RemoteClient :=
  { R with deadSays := fun host _ errors => R.deadSays host false errors }

@[expose]
def RemoteClient.passless (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      ((R.tableRelay id grid message).1.map fun look => { look with passed := {} },
        (R.tableRelay id grid message).2) }

@[expose]
def RemoteClient.keysUnforwarded (R : RemoteClient) : RemoteClient :=
  { R with
    forwarded := fun id asks next handed =>
      match handed with
      | .keys _ => ""
      | handed => R.forwarded id asks next handed }

@[expose]
def Screener.untrimmed {V : Type} (Sc : Screener V) (rows : V → List Terminal.Vt.Row) :
    Screener V := { Sc with render := Screen.untrimmed rows }

@[expose]
def Screener.everyLine {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.everyLine }

@[expose]
def Screener.firstChange {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.firstChange }

@[expose]
def Screener.keepAll {V : Type} (Sc : Screener V) : Screener V := { Sc with push := Log.keepAll }

@[expose]
def Screener.skipsMissed {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with resumed := fun _ _ _ _ left => left }

@[expose]
def Screener.rereports {V : Type} (T : Terminal.Ops V) (Sc : Screener V) : Screener V :=
  { Sc with
    resumed := fun m paint _ _ left =>
      ((T.scrollback (T.feed m paint)).map Sc.line).foldl (Sc.push historyCap) left }

@[expose]
def Screener.unmarked {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.unmarked }

@[expose]
def Screener.spelledShadow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.spelledShadow }

@[expose]
def Screener.everyRow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.everyRow }

@[expose]
def Screener.firstRow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.firstRow }

@[expose]
def Screener.keepsRows {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.keepsRows }

@[expose]
def Screener.bottomless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with render := Screen.bottomless Sc.render }

@[expose]
def Screener.newlined {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.newlined Sc.line }

@[expose]
def Screener.trailingPens {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.trailingPens Sc.line }

@[expose]
def Screener.emptyRun {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.emptyRun Sc.line }

@[expose]
def Screener.unmerged {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.unmerged Sc.line }

@[expose]
def Screener.oneBased {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with render := Screen.oneBased Sc.render }

@[expose]
def Screener.untitled {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with render := Screen.untitled Sc.render }

@[expose]
def Screener.transposed {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with grid := Table.transposed Sc.grid }

@[expose]
def Screener.penless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.penless }

@[expose]
def Screener.emptySpan {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.emptySpan Sc.runs }

@[expose]
def Screener.cellRuns {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.cellRuns }

@[expose]
def Screener.heldSize {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.heldSize Sc.frames }

@[expose]
def Screener.cursorRoom {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.cursorRoom Sc.frames }

@[expose]
def Screener.clearsBelow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.clearsBelow Sc.frames }

@[expose]
def Screener.shiftedBits {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.shiftedBits Sc.frames }

@[expose]
def Screener.bareBlanks {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.bareBlanks Sc.frames }

@[expose]
def Screener.addedTwice {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.addedTwice Sc.changes }

@[expose]
def Screener.neverRemoves {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.neverRemoves Sc.changes }

@[expose]
def Screener.removedTwice {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.removedTwice Sc.changes }

@[expose]
def Screener.alwaysCursor {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.alwaysCursor Sc.changes }

@[expose]
def Screener.alwaysTitle {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.alwaysTitle Sc.changes }

@[expose]
def Screener.zeroBased {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.zeroBased Sc.frames }

@[expose]
def Screener.untitledFrames {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.untitled Sc.frames }

@[expose]
def Screener.rowsTwice {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.rowsTwice Sc.frames }

@[expose]
def Screener.uncountedLog {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with push := Log.uncounted }

@[expose]
def Screener.blinkless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.blinkless Sc.runs }

@[expose]
def Screener.modeless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with grid := fun v => { Sc.grid v with modes := {} } }

@[expose]
def Screener.backless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with history := fun prev v => { Sc.history prev v with back := 0 } }

@[expose]
def Screener.reference {V : Type} (T : Terminal.Ops V) : Screener V where
  render _ := { lines := [], cursor := { x := 0, y := 0, visible := false }, title := "" }
  line _ := { text := [], spans := [] }
  changes _ _ := { lines := [], removed := [], cursor := none, title := none }
  push _ log _ := log
  runs := Table.cellRuns
  grid v :=
    { rows := T.rowCount v, cols := T.colCount v,
      lines := (List.range (T.rowCount v)).map fun y => Table.cellRuns (T.getRow v y),
      cursor := { x := (T.cursorPos v).1, y := (T.cursorPos v).2, visible := true },
      title := T.windowTitle v, modes := Table.Modes.of (T.getModes v) }
  frames version _ g :=
    { version, rows := g.rows, cols := g.cols, changed := [], cursor := g.cursor,
      title := g.title, modes := g.modes }
  history := Table.Edit.of Table.cellRuns T.scrollback T.pushes T.takes T.erases
  clips := Table.clipLog
  resumed _ _ _ _ left := left

@[expose]
def Screener.eraseless {V : Type} (T : Terminal.Ops V) : Screener V :=
  { Screener.reference T with
    history := fun prev v =>
      { (Screener.reference T).history prev v with
        erase := prev.isSome && ((Screener.reference T).history prev v).erase } }

@[expose]
def Screener.eraseOnce {V : Type} (T : Terminal.Ops V) : Screener V :=
  { Screener.reference T with
    history := fun prev v =>
      { (Screener.reference T).history prev v with erase := prev.isNone } }

@[expose]
def Screener.dropless {V : Type} (T : Terminal.Ops V) : Screener V :=
  { Screener.reference T with
    history := fun prev v =>
      { (Screener.reference T).history prev v with
        rows := { ((Screener.reference T).history prev v).rows with dropped := 0 } } }

@[expose]
def Screener.clipless {V : Type} (Sc : Screener V) : Screener V := { Sc with clips := fun _ => {} }

end Linger.App.Serve
