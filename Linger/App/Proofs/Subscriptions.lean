module

public import Linger.App.CoreSpec
import Linger.App.CoreSpec.Wrong.Serve
import Linger.App.CoreCode.Peer
import Linger.App.CoreCode.Serve
import Linger.Os.CoreCode.Answer
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Count
import all Linger.App.Proofs.Frame
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Table
import all Terminal.Proofs.Vt.Renderable
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json
import Linger.App.CoreCode.RemoteClient
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.RemoteTable
import Linger.App.CoreCode.Screener
import all Linger.App.Proofs.Screener
import all Init.Data.String.Legacy

/-! # Subscriptions are exact

`subscriptions_exact` states how a live terminal's screen reads as lines and one renderer draws
its table's grids, and, at every state a connection holds (`Serve.Reached`) once its handshake made
it ready, how a history's log, an attach's stream, a screen's table, a table's frames and the
sessions table follow what they watch, and what a control's answer means; what every event keeps of
the sessions table (`TableKept`); the connection's first state, and the watches every event keeps,
the effects it owns and their counts (`WatchesKept`, `EffectsNamed`, proved in
Linger/App/Proofs/Frame.lean, and `EffectsCounted`, in Linger/App/Proofs/Count.lean); how a remote
attach is relayed, how a table's projection is serve-table 2's peer, how a log keeps its last
entries and how linger takes each frame a host's table sends as it is (`Remote.Tables`, proved in
Linger/App/Proofs/RemoteTable.lean), as `Linger.App.Serve.SubscriptionsExact`. The headlines it
took the place of are derived here of any parts that meet it, at every state a connection holds
where they were stated of every ready state, and it is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
variable {V : Type} {W : Session.Wire.Codec} {live : V → Prop} {screenText : V → List UInt8}
  {rowCount : V → Nat} {getRow : V → Nat → Terminal.Vt.Row} {cursorPos : V → Nat × Nat}
  {getModes : V → Terminal.Vt.Modes} {windowTitle : V → String} {textChar : Char → Char}
  {rowText : Terminal.Vt.Row → List UInt8} {M : Machine W} {J : Json} {C : Cli} {Sc : Screener V}
  {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

/-- **`one_renderer`, which `subscriptions_exact` replaced**: of any parts whose subscriptions are
exact, a live terminal's screen is a line per row, each with the row's text as `capture` prints it
and compact spans that expand to its pens, then its cursor and its clean title, so that its lines'
text is what `capture` prints. -/
theorem SubscriptionsExact.one_renderer
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (v : V) (row : Terminal.Vt.Row) (hv : live v) :
    ((Sc.render v).lines.map fun line => line.text ++ [0x0A]).flatten = screenText v ∧
      (Sc.render v).lines = (List.range (rowCount v)).map (fun y => Sc.line (getRow v y)) ∧
      (Sc.line row).text = rowText row ∧
      Span.expand (Sc.line row).spans = Line.pens row ∧
      Span.Compact (Sc.line row).spans ∧
      (Sc.render v).cursor =
        { x := (cursorPos v).1, y := (cursorPos v).2, visible := (getModes v).cursorVisible } ∧
      (Sc.render v).title = (windowTitle v).map textChar := h.1 v row hv

/-- **`history_log_exact`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready, a history's log counts what it drops. -/
theorem SubscriptionsExact.history_log_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String) (id : Id) (pending left : Log Line) (screen : Screen)
    (found : Api.Found) (said : Log String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    HistoryLog M.watching M.step J.result C.answer C.code textChar J.records fields
      (reach M.init M.step evs) id pending screen left found
      said := (h.2.2.1 evs version ready).1 id pending screen left found said

/-- **`serve_attach_exact`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, at every state a connection holds once ready, an attach's stream is
exact. -/
theorem SubscriptionsExact.serve_attach_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String) (id : Id) (dec : W.D) (pending bytes screen : List UInt8)
    (found : Api.Found) (said : Log String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    AttachStream M.watching M.step J.result C.answer C.code textChar J.records fields Sc.paint
      W.feed W.start W.failed (reach M.init M.step evs) id dec pending bytes screen found said :=
  (h.2.2.1 evs version ready).2.1 id dec pending bytes screen found said

/-- **`screen_table_exact`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, at every state a connection holds once ready, a screen's table is
exact. -/
theorem SubscriptionsExact.screen_table_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String) (id : Id) (was now screen : Screen) (left : Log Line)
    (found : Api.Found) (said : Log String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    ScreenTable M.watching M.step J.result C.answer C.code textChar J.records fields Sc.changes
      (reach M.init M.step evs) id was now screen left found said :=
  (h.2.2.1 evs version ready).2.2.1 id was now screen left found said

/-- **`changed_exactly`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready with its subscription open, a free writer
sends exactly the records that changed and the keys that went, when any did, and then has told the
latest records. -/
theorem SubscriptionsExact.changed_exactly
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String) (id : Id) (was now : List Record)
    (ready : M.phase (reach M.init M.step evs) = .ready version)
    (subscribed : M.subscription (reach M.init M.step evs) = some id)
    (toldWas : M.told (reach M.init M.step evs) = some was)
    (latestNow : M.latest (reach M.init M.step evs) = some now) :
    (M.step (reach M.init M.step evs) .writable).2 =
        (if changes was now = [] ∧ removed was now = [] then []
        else [.notify "sessions/changed" (update id (changes was now) (removed was now))]) ∧
      M.subscription (M.step (reach M.init M.step evs) .writable).1 = some id ∧
      M.told (M.step (reach M.init M.step evs) .writable).1 = some now ∧
      M.latest (M.step (reach M.init M.step evs) .writable).1 = some now :=
  let held := (h.2.2.1 evs version ready).2.2.2.2.2.2.2 id was now subscribed toldWas latestNow
  ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1⟩

/-- **`remote_attach_exact`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, a remote attach shows exactly the bytes the host's `session/attach` sends,
and sends it exactly the keys typed. -/
theorem SubscriptionsExact.remote_attach_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8) :
    Remote.Relays R.relay R.keys id stream typed := h.2.2.2.2.2.1 id stream typed

/-- **`table_one_renderer`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, one renderer draws a table's grids: a row's runs are its cells in maximal
runs of one pen, and its scalars, trimmed and in UTF-8, are the row as `capture` prints it, and
every frame of a live terminal's grid is one serve-table 2 admits. -/
theorem SubscriptionsExact.table_one_renderer
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields) :
    Table.OneRenderer live rowCount colCount getRow getModes utf8s trim rowText Sc.render Sc.runs
      Sc.grid Sc.frames := h.2.1

/-- **`table_follows`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready, a table follows its screen exactly, in
numbered frames. -/
theorem SubscriptionsExact.table_follows
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    TableFollows M.watching M.step J.result C.answer C.code textChar J.records fields Sc.frames
      W.feed W.start W.failed (reach M.init M.step evs) := (h.2.2.1 evs version ready).2.2.2.1

/-- **`controls_reach`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready, a control's answer means what
happened. -/
theorem SubscriptionsExact.controls_reach
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    ControlsReach M.watching M.step J.result (reach M.init M.step evs) :=
  (h.2.2.1 evs version ready).2.2.2.2.1

/-- **`table_controls`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, a table's projection is serve-table 2's peer. -/
theorem SubscriptionsExact.table_controls
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields) :
    Table.Peer.Projects P.start P.readOnly P.version P.ended P.reader P.step := h.2.2.2.2.2.2.1

end Linger.App.Serve

end

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)

/-! ## linger's subscriptions -/

/-- **A watch asked for and not answered yet that ends answers its request** with what it found
and what it said, as a call's result shows them, and is held no more. -/
theorem unwatched_asked (s : State) (version : String) (id : Id) (history : Bool)
    (found : Api.Found) (said : Log String) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked history)) :
    (step s (.unwatched id found said)).2 =
        [.answer id
            (result found
              (callShows Terminal.Render.textChar records Linger.Session.endingFields found
                said))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;> simp [step, unwatched, ready, asked, dropWatch_watching, foundShows_eq]

/-- **An open screen that ends sends its last update**, the changes from what its subscriber was
told to the latest screen with `closed`, how the watch ended, and is held no more. -/
theorem unwatched_screen (s : State) (version : String) (id : Id) (told latest : Screen)
    (found : Api.Found) (said : Log String) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.screen told latest)) :
    (step s (.unwatched id found said)).2 =
        [.notify "session/screen/changed"
            (Screen.update id (Screen.changes told latest)
              (some
                (endResult Api.answer Os.Answer.code Terminal.Render.textChar records
                  Linger.Session.endingFields found said)))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;>
    simp [step, unwatched, ready, holds, dropWatch_watching, Screen.changed_eq, closedResult_eq]

/-- **An open history that ends sends its last update**, the log it holds with `closed`, how the
watch ended, and is held no more. -/
theorem unwatched_history (s : State) (version : String) (id : Id) (pending : Log Line)
    (found : Api.Found) (said : Log String) (ready : s.phase = .ready version)
    (holds : s.watching id = some (.history pending)) :
    (step s (.unwatched id found said)).2 =
        [.notify "session/history/changed"
            (Log.update id pending
              (some
                (endResult Api.answer Os.Answer.code Terminal.Render.textChar records
                  Linger.Session.endingFields found said)))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;>
    simp [step, unwatched, ready, holds, dropWatch_watching, Log.changed_eq, closedResult_eq]

/-- **A history's log counts what it drops**, at every ready state. -/
theorem history_log (s : State) (version : String) (id : Id) (pending left : Log Line)
    (screen : Screen) (found : Api.Found) (said : Log String) (ready : s.phase = .ready version) :
    HistoryLog State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar records
      Linger.Session.endingFields s id pending screen left found said :=
  ⟨fun asked =>
    ⟨(watched_history_opens s version id screen left ready asked).1,
      ⟨_, (watched_history_opens s version id screen left ready asked).2, by
        simpa [Log.reads] using Log.append_masks historyCap {} left⟩,
      (unwatched_asked s version id true found said ready asked).1,
      (unwatched_asked s version id true found said ready asked).2⟩,
    fun holds =>
    ⟨(watched_history s version id pending screen left ready holds).1,
      ⟨_, (watched_history s version id pending screen left ready holds).2,
        Log.append_masks _ pending left⟩,
      (flush_history s version id pending ready holds).1,
      (flush_history s version id pending ready holds).2,
      (unwatched_history s version id pending found said ready holds).1,
      (unwatched_history s version id pending found said ready holds).2⟩⟩

/-- **A screen's table is exact**, at every ready state. -/
theorem screen_table (s : State) (version : String) (id : Id) (was now screen : Screen)
    (left : Log Line) (found : Api.Found) (said : Log String) (ready : s.phase = .ready version) :
    ScreenTable State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
      records Linger.Session.endingFields Screen.changes s id was now screen left found said :=
  ⟨fun asked =>
    ⟨(watched_screen_opens s version id screen left ready asked).1,
      (watched_screen_opens s version id screen left ready asked).2,
      (unwatched_asked s version id false found said ready asked).1,
      (unwatched_asked s version id false found said ready asked).2⟩,
    fun holds =>
    ⟨(watched_screen s version id was now screen left ready holds).1,
      (watched_screen s version id was now screen left ready holds).2,
      (flush_screen s version id was now ready holds).1,
      (flush_screen s version id was now ready holds).2,
      (unwatched_screen s version id was now found said ready holds).1,
      (unwatched_screen s version id was now found said ready holds).2⟩,
    changes_exact was now⟩

/-- **A subscription's sessions table brings its subscriber to the latest records**, at every
ready state with the subscription open: an opening and a listing send nothing, and what a free
writer sends brings what the subscriber reads to the latest records, their keys distinct. -/
theorem table_converges (s : State) (version : String) (id : Id) (was now : List Record)
    (ready : s.phase = .ready version) (subscribed : s.subscription = some id)
    (toldWas : s.told = some was) (latestNow : s.latest = some now) :
    ((now.map Record.key).Nodup →
        ∀ params,
          Effect.notify "sessions/changed" params ∈ (step s .writable).2 →
            ∃ records gone,
              params = update id records gone ∧
                ∀ key,
                  (View.apply (View.of was) records gone key).map Record.reading =
                    (View.of now key).map Record.reading) ∧
      ∀ rows,
        (step s (.opened id rows)).2 = [] ∧
          (step s (.opened id rows)).1.told = some rows ∧
          (step s (.opened id rows)).1.latest = some rows ∧
          (step s (.sampled rows)).2 = [] ∧
          (step s (.sampled rows)).1.subscription = some id ∧
          (step s (.sampled rows)).1.told = some was ∧
          (step s (.sampled rows)).1.latest = some rows := by
  refine ⟨fun keyed params sent => ?_, fun rows => ?_⟩
  · obtain ⟨effects, -, -, -⟩ :=
      step_writable s version id was now ready subscribed toldWas latestNow
    rw [effects] at sent
    split at sent
    · simp at sent
    · simp only [List.mem_singleton, Effect.notify.injEq, true_and] at sent
      exact ⟨_, _, sent, View.converges was now keyed⟩
  · obtain ⟨opened, -, toldFirst, latestFirst⟩ := step_opened s version id rows ready subscribed
    obtain ⟨sampled, stillOpen, stillTold, nowLatest⟩ :=
      step_sampled s version id was rows ready subscribed toldWas
    exact ⟨opened, toldFirst, latestFirst, sampled, stillOpen, stillTold, nowLatest⟩

/-- **A log keeps the last entries, at most its cap, and counts the ones before them.** -/
theorem log_bounded {α : Type} (cap : Nat) (entries : List α) :
    (entries.foldl (Log.push cap) {}).tail = entries.drop (entries.length - cap) ∧
      (entries.foldl (Log.push cap) {}).dropped = entries.length - cap ∧
      (entries.foldl (Log.push cap) {}).tail.length + (entries.foldl (Log.push cap) {}).dropped =
        entries.length := by
  obtain ⟨tail, dropped⟩ := Log.fold_push cap entries {} (by simp)
  simp only [List.nil_append] at tail dropped
  refine ⟨tail, by simpa using dropped, ?_⟩
  rw [tail, dropped, List.length_drop]
  simp only [Nat.zero_add]
  omega

/-- linger's subscriptions are exact. -/
theorem subscriptions_exact_holds :
    SubscriptionsExact
      (Terminal.Vt.Live Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
        Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable)
      Terminal.Render.screenText Terminal.Vt.Vt.rowCount Terminal.Vt.Vt.getRow
      Terminal.Vt.Vt.cursorPos Terminal.Vt.Vt.getModes Terminal.Vt.Vt.windowTitle
      Terminal.Render.textChar Terminal.Render.rowText impl json cli screen remote
      Terminal.Vt.Vt.colCount Terminal.Render.utf8s Terminal.Render.dropTrailingBlanks peer
      Linger.Session.endingFields := by
  rw [SubscriptionsExact, cli_answer, cli_code, json_result, json_records, screen_render,
    screen_line, screen_paint, screen_changes, screen_runs, screen_grid, screen_frames,
    remote_relay, remote_keys, remote_tableRelay]
  exact
    ⟨fun v row hv =>
      ⟨Screen.render_capture v hv, Screen.render_lines v, Line.of_text row, Line.of_spans row,
        Line.of_compact row, Screen.render_cursor v, Screen.render_title v⟩,
      Table.one_renderer, fun _ version ready =>
      ⟨fun id pending screen left found said =>
        history_log _ version id pending left screen found said ready,
        fun id dec pending bytes screen found said =>
        attach_stream _ version id dec pending bytes screen found said ready,
        fun id was now screen left found said =>
        screen_table _ version id was now screen left found said ready,
        table_follows_spec _ version ready, controls_reach_spec _ version ready,
        keys_reach_spec _ version ready, fun id rows subscribed =>
        step_opened _ version id rows ready subscribed,
        fun id was now subscribed toldWas latestNow =>
        let written := step_writable _ version id was now ready subscribed toldWas latestNow
        let quiet := table_converges _ version id was now ready subscribed toldWas latestNow
        ⟨written.1, written.2.1, written.2.2.1, written.2.2.2, quiet.1, quiet.2⟩⟩,
      table_kept,
      ⟨rfl, rfl, rfl, fun _ => rfl, fun evs ev =>
        ⟨(frame_reached evs ev).1, (frame_reached evs ev).2, count_reached evs ev⟩⟩,
      Remote.relays, Table.Peer.projects, log_bounded, rfl, Remote.tables⟩

/-! ## States a connection reaches, for the kills -/

/-- The state a connection reaches after two runs of events is the one the second reaches from
the first's. -/
theorem reach_append {σ : Type} (init : σ) (step : σ → Event → σ × List Effect)
    (evs more : List Event) : reach init step (evs ++ more) = reach (reach init step evs) step more :=
  List.foldl_append

/-- **A request of a subscription's, a call of its own in a ready connection, leaves the state
its call leaves**: its slot streams, so the line waits for nothing. -/
theorem stream_line (s : State) (v : Value) (id : Id) (method : String) (params : Value)
    (m : Method) (asked : ExactJSON.RPC.request? v = some (some id, method, params))
    (read : Method.reader.fromValue? (.tableOf [(method, params)]) = .ok m)
    (notGreet : m.greets = false) (version : String) (ready : s.phase = .ready version)
    (streams : (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).2.2 = .stream) :
    (step s (.received (.ok v))).1 = (readyCall (some (some id)) (s.nextTicket + maxAsks) s m).1 := by
  have hs := single_request asked
  have hc : Calls Method.reader (.ok v) = [m] := by
    rw [Calls_request Method.reader asked, read]
  show (received s (.ok v)).1 = _
  simp only [received, hs, hc, notGreet, Bool.false_eq_true, ↓reduceIte, handleLine, handleCalls,
    handleCall_ready notGreet ready, streams, List.any_cons, List.any_nil, Slot.streams,
    Bool.or_false]

/-- The session `a` names no host. -/
theorem targetHost_a : targetHost "a" = none := by
  unfold targetHost String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

/-- The target `a@h` names a host. -/
theorem targetHost_ah : ∃ host, targetHost "a@h" = some host := by
  unfold targetHost String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])
  exact ⟨_, rfl⟩

/-- `session/history` of the session `a`, as the request 2. -/
def historyLine : Event :=
  .received (.ok (request (.integer 2) "session/history" (.tableOf [("name", .string "a")])))

/-- **A connection that heard a clean handshake and `session/history` watches the history**, its
first look not yet come. -/
theorem reach_history :
    reach State.init step (cleanHandshake ++ [historyLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .asked true)] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ historyLine).1 = _
  unfold historyLine
  have read :
      Method.reader.fromValue? (.tableOf [("session/history", .tableOf [("name", .string "a")])]) =
        .ok (.«session/history» "a") :=
    Method.reader_json (.«session/history» "a")
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

/-- `session/attach` of the session `a`, writable, as the request 2. -/
def attachLine : Event :=
  .received (.ok (request (.integer 2) "session/attach" (.tableOf [("name", .string "a")])))

/-- **A connection that heard a clean handshake and `session/attach` attaches writable**, its
first read not yet come. -/
theorem reach_attach :
    reach State.init step (cleanHandshake ++ [attachLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching false none)] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ attachLine).1 = _
  unfold attachLine
  have read :
      Method.reader.fromValue? (.tableOf [("session/attach", .tableOf [("name", .string "a")])]) =
        .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl),
    ← targetHost_a]
  rfl

/-- **An attach's first read, of nothing, opens its stream**, with nothing waiting. -/
theorem reach_stream :
    reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream false {} [] (.near {}))],
         queue := [.watch (.integer 2)] } : StateRec) := by
  rw [show cleanHandshake ++ [attachLine, .read (.integer 2) [] {}] =
      (cleanHandshake ++ [attachLine]) ++ [.read (.integer 2) [] {}] from rfl,
    reach_append, reach_attach]
  have quiet : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Session.Wire.decode] using Session.Wire.decode_encode_stream [] (by simp)
  simp [reach, step, readAttach, State.phase, State.watching, streamed, quiet, State.setWatch,
    Session.Wire.shown, Link.fresh, Link.heard, State.queueTurn, enqueue]

/-- **A size a writable attach of this host's session hands its daemon awaits its daemon's
confirmation**: an `info` follows it, which confirms it once answered. -/
theorem reach_nearSized :
    reach State.init step
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
             .stream false {} []
               (.near { fenced := [{ asker := .integer 3, keys := false }] }))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [attachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1] =
        (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) ++
          [sizing (.integer 3) (.integer 2) 1 1] from rfl,
    reach_append, reach_stream]
  show (step _ (sizing (.integer 3) (.integer 2) 1 1)).1 = _
  rw [step_sizing_streams _ protocolVersion rfl (.integer 3) (.integer 2) 1 1 _ _ rfl]
  rfl

/-- **Keys a writable attach of this host's session hands its daemon await its daemon's
confirmation**, as keys: an `info` follows them, which confirms them once answered. -/
theorem reach_nearTyped :
    reach State.init step
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            typing (.integer 3) (.integer 2) (Base64.encode [97])]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
             .stream false {} [] (.near { fenced := [{ asker := .integer 3, keys := true }] }))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [attachLine, .read (.integer 2) [] {},
            typing (.integer 3) (.integer 2) (Base64.encode [97])] =
        (cleanHandshake ++ [attachLine, .read (.integer 2) [] {}]) ++
          [typing (.integer 3) (.integer 2) (Base64.encode [97])] from rfl,
    reach_append, reach_stream]
  show (step _ (typing (.integer 3) (.integer 2) (Base64.encode [97]))).1 = _
  have conversed :
      converse
          ({ stage := .ready protocolVersion, clientName := "leanvim",
             watches := [(.integer 2, .stream false {} [] (.near {}))],
             queue := [.watch (.integer 2)] } : StateRec)
          (some (some (.integer 3))) (.integer 2) false (keyFrames (Base64.encode [97])) =
        (({ stage := .ready protocolVersion, clientName := "leanvim",
            watches :=
              [(.integer 2,
                .stream false {} []
                  (.near { fenced := [{ asker := .integer 3, keys := true }] }))],
            queue := [.watch (.integer 2)] } :
            StateRec),
          [.relay (.integer 2) (some (.integer 3)) [.input [97], .info]], .stream) := by
    rw [keyFrames_decoded (Base64.decode_encode [97]), inputFrames_single]
    rfl
  rw [step_typing_streams _ protocolVersion rfl _ _ _ _ _ conversed]

/-- `session/attach` read-only, as the request 2. -/
def readOnlyAttachLine : Event :=
  .received
    (.ok
      (request (.integer 2) "session/attach"
        (.tableOf [("name", .string "a"), ("readOnly", .boolean true)])))

/-- **A connection that heard a clean handshake and a read-only `session/attach` attaches
read-only**, its first read not yet come. -/
theorem reach_readOnlyAttach :
    reach State.init step (cleanHandshake ++ [readOnlyAttachLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching true none)] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ readOnlyAttachLine).1 = _
  unfold readOnlyAttachLine
  have read :
      Method.reader.fromValue?
          (.tableOf
            [("session/attach", .tableOf [("name", .string "a"), ("readOnly", .boolean true)])]) =
        .ok (.«session/attach» none "a" (some true)) :=
    Method.reader_json (.«session/attach» none "a" (some true))
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl),
    ← targetHost_a]
  rfl

/-- **A read-only attach's first read, of nothing, leaves it streaming read-only**, having shown
nothing. -/
theorem reach_readOnlyStream :
    reach State.init step (cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) [] {}]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream true {} [] (.near {}))],
         queue := [.watch (.integer 2)] } : StateRec) := by
  rw [show cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) [] {}] =
      (cleanHandshake ++ [readOnlyAttachLine]) ++ [.read (.integer 2) [] {}] from rfl,
    reach_append, reach_readOnlyAttach]
  have quiet : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Session.Wire.decode] using Session.Wire.decode_encode_stream [] (by simp)
  simp [reach, step, readAttach, State.phase, State.watching, streamed, quiet, State.setWatch,
    Session.Wire.shown, Link.fresh, Link.heard, State.queueTurn, enqueue]

/-- `session/attach` of the session `a` of the host `h`, writable, as the request 2. -/
def farAttachLine : Event :=
  .received (.ok (request (.integer 2) "session/attach" (.tableOf [("name", .string "a@h")])))

/-- **A connection that heard a clean handshake and `session/attach` of a host's session attaches
writable to it**, its first read not yet come. -/
theorem reach_farAttach (host : String) (named : targetHost "a@h" = some host) :
    reach State.init step (cleanHandshake ++ [farAttachLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching false (some host))] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ farAttachLine).1 = _
  unfold farAttachLine
  have read :
      Method.reader.fromValue? (.tableOf [("session/attach", .tableOf [("name", .string "a@h")])]) =
        .ok (.«session/attach» none "a@h" none) :=
    Method.reader_json (.«session/attach» none "a@h" none)
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl),
    ← named]
  rfl

/-- **The first read of an attach of a host's session, of nothing, opens its stream and its
bridge**, which awaits nothing. -/
theorem reach_farStream (host : String) (named : targetHost "a@h" = some host) :
    reach State.init step (cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream false {} [] (.far { host }))],
         queue := [.watch (.integer 2)] } : StateRec) := by
  rw [show cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}] =
      (cleanHandshake ++ [farAttachLine]) ++ [.read (.integer 2) [] {}] from rfl,
    reach_append, reach_farAttach host named]
  have quiet : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Session.Wire.decode] using Session.Wire.decode_encode_stream [] (by simp)
  simp [reach, step, readAttach, State.phase, State.watching, streamed, quiet, State.setWatch,
    Session.Wire.shown, Far.fresh, Link.fresh, Link.heard, State.queueTurn, enqueue]

/-- **A size the attach of a host's session forwards awaits its host's answer**: its bridge
awaits the one request it became. -/
theorem reach_farSized (host : String) (named : targetHost "a@h" = some host) :
    reach State.init step
        (cleanHandshake ++
          [farAttachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
          [(.integer 2,
            .stream false {} []
              (.far { host, awaiting := [{ asker := .integer 3, owed := 1 }] }))],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [farAttachLine, .read (.integer 2) [] {}, sizing (.integer 3) (.integer 2) 1 1] =
        (cleanHandshake ++ [farAttachLine, .read (.integer 2) [] {}]) ++
          [sizing (.integer 3) (.integer 2) 1 1] from rfl,
    reach_append, reach_farStream host named]
  show (step _ (sizing (.integer 3) (.integer 2) 1 1)).1 = _
  rw [step_sizing_streams _ protocolVersion rfl (.integer 3) (.integer 2) 1 1 _ _ rfl]
  rfl

/-- `session/table`, as the request 2. -/
def tableLine : Event :=
  .received (.ok (request (.integer 2) "session/table" (.tableOf [("name", .string "a")])))

/-- **A connection that heard a clean handshake and `session/table` waits for its table's first
look**, writable. -/
theorem reach_tabling :
    reach State.init step (cleanHandshake ++ [tableLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .tabling false none {})] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ tableLine).1 = _
  unfold tableLine
  have read :
      Method.reader.fromValue? (.tableOf [("session/table", .tableOf [("name", .string "a")])]) =
        .ok (.«session/table» "a" none) :=
    Method.reader_json (.«session/table» "a" none)
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl),
    ← targetHost_a]
  rfl

/-- `sessions/subscribe`, as the request 2. -/
def subscribeLine : Event :=
  .received (.ok (request (.integer 2) "sessions/subscribe" (.tableOf [])))

/-- **A connection that heard a clean handshake, `sessions/subscribe` and its listing holds the
sessions table**, having told its subscriber the records it found, none. -/
theorem reach_opened :
    reach State.init step (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2), listing := [.integer 2],
         toldRecords := some [], latestRecords := some [] } : StateRec) := by
  rw [show cleanHandshake ++ [subscribeLine, .opened (.integer 2) []] =
      (cleanHandshake ++ [subscribeLine]) ++ [.opened (.integer 2) []] from rfl,
    reach_append, reach_append, reach_cleanHandshake]
  have read :
      Method.reader.fromValue? (.tableOf [("sessions/subscribe", .tableOf [])]) =
        .ok .«sessions/subscribe» :=
    Method.reader_json .«sessions/subscribe»
  show (step (step _ subscribeLine).1 (.opened (.integer 2) [])).1 = _
  unfold subscribeLine
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

/-- Whether an event is a line or a listing's opening, the events the kills' runs hear. -/
def Event.heard : Event → Bool
  | .received _ | .opened _ _ => true
  | _ => false

/-- **A transition that steps lines and openings as `step` does reaches the states `step`
reaches** over them. -/
theorem reach_heard {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect}
    (lines : ∀ s r, f s (.received r) = g s (.received r))
    (opened : ∀ s id rows, f s (.opened id rows) = g s (.opened id rows)) (evs : List Event)
    (heard : evs.all Event.heard = true) : reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at heard
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    have same : f init ev = g init ev := by
      cases ev <;> simp only [Event.heard, Bool.false_eq_true, false_and] at heard <;>
        first
        | exact lines _ _
        | exact opened _ _ _
    rw [same]
    exact ih _ heard.2

/-- **A transition that steps every state as `step` does reaches the states `step` reaches**,
whatever it hands its connection. -/
theorem reach_states {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect}
    (same : ∀ s ev, (f s ev).1 = (g s ev).1) (evs : List Event) :
    reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [same]
    exact ih _

/-- Whether an event is a host's answer, the one event `agreeable` steps otherwise than the step
it wraps. -/
def Event.reply : Event → Bool
  | .replied .. => true
  | _ => false

/-- **`agreeable` reaches the states the step it wraps reaches** over a run that holds no host's
answer. -/
theorem reach_agreeable {σ : Type} (r : Api.Found → Shows → Value)
    (step : σ → Event → σ × List Effect) (init : σ) (evs : List Event)
    (unanswered : evs.all (!·.reply) = true) :
    reach init (agreeable r step) evs = reach init step evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at unanswered
    show reach (agreeable r step init ev).1 (agreeable r step) evs = reach (step init ev).1 step evs
    have same : agreeable r step init ev = step init ev := by
      cases ev <;> first | rfl | simp [Event.reply] at unanswered
    rw [same]
    exact ih _ unanswered.2

/-- `early` steps every state as the step it wraps does. -/
theorem early_state {σ D : Type} (watching : σ → Id → Option (Watch D)) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (early watching done step s ev).1 = (step s ev).1 := by
  unfold early
  repeat' split
  all_goals rfl

/-- `dropsConfirmed` steps every state as the step it wraps does. -/
theorem dropsConfirmed_state {σ D : Type} (watching : σ → Id → Option (Watch D)) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (dropsConfirmed watching done step s ev).1 = (step s ev).1 := by
  unfold dropsConfirmed
  repeat' split
  all_goals rfl

/-- `keylessDropped` steps every state as the step it wraps does. -/
theorem keylessDropped_state {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (keylessDropped watching step s ev).1 = (step s ev).1 := by
  unfold keylessDropped
  repeat' split
  all_goals rfl

/-- `typesAlways` steps every state as the step it wraps does. -/
theorem typesAlways_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (typesAlways step s ev).1 = (step s ev).1 := by
  unfold typesAlways
  repeat' split
  all_goals rfl

end Linger.App.Serve
