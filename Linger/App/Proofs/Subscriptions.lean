module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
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

public section

namespace Linger.App.Serve

open ExactJSON.RPC (request notification)
open ExactJSON (Value)
variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Terminal.Vt.Row} {cursorPos : V → Nat × Nat}
  {getModes : V → Terminal.Vt.Modes} {windowTitle : V → String} {textChar : Char → Char}
  {rowText : Terminal.Vt.Row → List UInt8} {M : Machine} {J : Json} {C : Cli} {Sc : Screener V}
  {R : RemoteClient} {colCount : V → Nat} {utf8s : List Char → List UInt8}
  {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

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

theorem SubscriptionsExact.serve_attach_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String) (id : Id) (pending bytes : List UInt8) (found : Api.Found)
    (said : Log String) (ready : M.phase (reach M.init M.step evs) = .ready version) :
    AttachStream M.watching M.step J.result C.answer C.code textChar J.records fields
      (reach M.init M.step evs) id pending bytes found said :=
  (h.2.2.1 evs version ready).2.1 id pending bytes found said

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

theorem SubscriptionsExact.remote_attach_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8) :
    Remote.Relays R.relay R.keys id stream typed := h.2.2.2.2.2.1 id stream typed

theorem SubscriptionsExact.table_one_renderer
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields) :
    Table.OneRenderer live rowCount colCount getRow getModes utf8s trim rowText Sc.render Sc.runs
      Sc.grid Sc.frames := h.2.1

theorem SubscriptionsExact.table_follows
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    TableFollows M.watching M.step J.result C.answer C.code textChar J.records fields Sc.frames
      (reach M.init M.step evs) := (h.2.2.1 evs version ready).2.2.2.1

theorem SubscriptionsExact.controls_reach
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText M J C Sc R colCount utf8s trim P fields)
    (evs : List Event) (version : String)
    (ready : M.phase (reach M.init M.step evs) = .ready version) :
    ControlsReach M.watching M.step J.result (reach M.init M.step evs) :=
  (h.2.2.1 evs version ready).2.2.2.2.1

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

theorem unwatched_asked (s : State) (version : String) (id : Id) (history : Bool)
    (found : Api.Found) (said : Log String) (ready : s.phase = .ready version)
    (asked : s.watching id = some (.asked history)) :
    (step s (.unwatched id found said)).2 =
        [.answer id
            (result (neverOpened found)
              (callShows Terminal.Render.textChar records Linger.Session.endingFields found
                said))] ∧
      (step s (.unwatched id found said)).1.watching id = none := by
  refine ⟨?_, ?_⟩ <;> simp [step, unwatched, ready, asked, dropWatch_watching, foundShows_eq]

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
    screen_line, screen_changes, screen_runs, screen_grid, screen_frames, remote_relay, remote_keys,
    remote_tableRelay]
  exact
    ⟨fun v row hv =>
      ⟨Screen.render_capture v hv, Screen.render_lines v, Line.of_text row, Line.of_spans row,
        Line.of_compact row, Screen.render_cursor v, Screen.render_title v⟩,
      Table.one_renderer, fun _ version ready =>
      ⟨fun id pending screen left found said =>
        history_log _ version id pending left screen found said ready,
        fun id pending bytes found said =>
        attach_stream _ version id pending bytes found said ready,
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

theorem reach_append {σ : Type} (init : σ) (step : σ → Event → σ × List Effect)
    (evs more : List Event) : reach init step (evs ++ more) = reach (reach init step evs) step more :=
  List.foldl_append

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

theorem targetHost_a : targetHost "a" = none := by
  unfold targetHost String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

theorem targetHost_ah : ∃ host, targetHost "a@h" = some host := by
  unfold targetHost String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])
  exact ⟨_, rfl⟩

def historyLine : Event :=
  .received (.ok (request (.integer 2) "session/history" (.tableOf [("name", .string "a")])))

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

def attachLine : Event :=
  .received (.ok (request (.integer 2) "session/attach" (.tableOf [("name", .string "a")])))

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

theorem reach_stream :
    reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream false [] {})],
         queue := [.watch (.integer 2)] } : StateRec) := by
  rw [show cleanHandshake ++ [attachLine, .read (.integer 2) []] =
      (cleanHandshake ++ [attachLine]) ++ [.read (.integer 2) []] from rfl,
    reach_append, reach_attach]
  rfl

theorem reach_sized :
    reach State.init step
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2, .stream false [] { awaiting := [{ asker := .integer 3, owed := 1 }] })],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++ [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1] =
        (cleanHandshake ++ [attachLine, .read (.integer 2) []]) ++
          [sizing (.integer 3) (.integer 2) 1 1] from rfl,
    reach_append, reach_stream]
  show (step _ (sizing (.integer 3) (.integer 2) 1 1)).1 = _
  rw [(sizing_asks _ protocolVersion rfl (.integer 3) (.integer 2) 1 1).2 _ _ rfl]
  rfl

theorem reach_sizedTwice :
    reach State.init step
        (cleanHandshake ++
          [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1,
            sizing (.integer 4) (.integer 2) 1 1]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches :=
           [(.integer 2,
               .stream false []
                 { awaiting :=
                     [{ asker := .integer 3, owed := 1 }, { asker := .integer 4, owed := 1 }] })],
         queue := [.watch (.integer 2)] } :
        StateRec) := by
  rw [show
      cleanHandshake ++
          [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1,
            sizing (.integer 4) (.integer 2) 1 1] =
        (cleanHandshake ++
            [attachLine, .read (.integer 2) [], sizing (.integer 3) (.integer 2) 1 1]) ++
          [sizing (.integer 4) (.integer 2) 1 1] from rfl,
    reach_append, reach_sized]
  show (step _ (sizing (.integer 4) (.integer 2) 1 1)).1 = _
  rw [(sizing_asks _ protocolVersion rfl (.integer 4) (.integer 2) 1 1).2 _ _ rfl]
  rfl

def readOnlyAttachLine : Event :=
  .received
    (.ok
      (request (.integer 2) "session/attach"
        (.tableOf [("name", .string "a"), ("readOnly", .boolean true)])))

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

theorem reach_readOnlyStream :
    reach State.init step (cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream true [] {})],
         queue := [.watch (.integer 2)] } : StateRec) := by
  rw [show cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) []] =
      (cleanHandshake ++ [readOnlyAttachLine]) ++ [.read (.integer 2) []] from rfl,
    reach_append, reach_readOnlyAttach]
  rfl

def tableLine : Event :=
  .received (.ok (request (.integer 2) "session/table" (.tableOf [("name", .string "a")])))

theorem reach_tabling :
    reach State.init step (cleanHandshake ++ [tableLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .tabling false none)] } : StateRec) := by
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

def subscribeLine : Event :=
  .received (.ok (request (.integer 2) "sessions/subscribe" (.tableOf [])))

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

def Event.heard : Event → Bool
  | .received _ | .opened _ _ => true
  | _ => false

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

theorem reach_states {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect}
    (same : ∀ s ev, (f s ev).1 = (g s ev).1) (evs : List Event) :
    reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [same]
    exact ih _

def Event.reply : Event → Bool
  | .replied .. => true
  | _ => false

theorem reach_unanswered {σ : Type} (init : σ) {f g : σ → Event → σ × List Effect}
    (same : ∀ s ev, ev.reply = false → f s ev = g s ev) (evs : List Event)
    (unanswered : evs.all (!·.reply) = true) : reach init f evs = reach init g evs := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev evs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at unanswered
    show reach (f init ev).1 f evs = reach (g init ev).1 g evs
    rw [same init ev unanswered.1]
    exact ih _ (by simpa only [Bool.not_eq_true'] using unanswered.2)

theorem early_state {σ : Type} (watching : σ → Id → Option Watch) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (early watching done step s ev).1 = (step s ev).1 := by
  unfold early
  split <;> rfl

theorem typesAlways_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (typesAlways step s ev).1 = (step s ev).1 := by
  unfold typesAlways
  repeat' split
  all_goals rfl

end Linger.App.Serve
