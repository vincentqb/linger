module

public import Linger.App.CoreSpec
import Linger.App.CoreCode.Peer
import Linger.App.CoreCode.Serve
import Linger.Os.CoreCode.Answer
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Table
import all Terminal.Proofs.Vt.Renderable

/-! # Subscriptions are exact

`subscriptions_exact` states how a live terminal's screen reads as lines and one renderer draws
its table's grids, and, at every state a connection holds (`Serve.Reached`) once its handshake made
it ready, how a history's log, an attach's stream, a screen's table, a table's frames and the
sessions table follow what they watch, and what a control's answer means; how a remote attach is
relayed, how a table's projection is serve-table 1's peer and how a log keeps its last entries, as
`Linger.App.Serve.SubscriptionsExact`. The headlines it took the place of are derived here of any
parts that meet it, at every state a connection holds where they were stated of every ready state,
and it is proved of linger's own. -/

public section

namespace Linger.App.Serve

open ExactJSON (Value)
variable {V σ π : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Terminal.Vt.Row} {cursorPos : V → Nat × Nat}
  {getModes : V → Terminal.Vt.Modes} {windowTitle : V → String} {textChar : Char → Char}
  {rowText : Terminal.Vt.Row → List UInt8} {render : V → Screen} {lineOf : Terminal.Vt.Row → Line}
  {init : σ} {phase : σ → Phase} {subscription : σ → Option Id}
  {told latest : σ → Option (List Record)} {watching : σ → Id → Option Watch}
  {step : σ → Event → σ × List Effect} {result : Api.Found → Shows → Value}
  {answerOf : Api.Found → Os.Answer} {code : Os.Answer → UInt32} {paint : List UInt8 → List UInt8}
  {feed : Session.Wire.Decoder → List UInt8 → Session.Wire.Decoder × List Session.Wire.Msg}
  {screenChanges : Screen → Screen → Screen.Update} {push : {α : Type} → Nat → Log α → α → Log α}
  {relay : Id → Value → List Session.Wire.Msg} {keys : Id → List UInt8 → Value} {colCount : V → Nat}
  {utf8s : List Char → List UInt8} {trim : List Char → List Char}
  {runs : Terminal.Vt.Row → List Table.Span} {grid : V → Table.Grid}
  {frames : Nat → Option Table.Grid → Table.Grid → Table.Frame}
  {peerStart : String → Bool → π × List Table.Peer.Effect} {peerReadOnly : π → Bool}
  {peerVersion : π → Nat} {peerEnded : π → Bool} {reader : ExactJSON.FromValue Table.Peer.Control}
  {peerStep : π → Table.Peer.Event → π × List Table.Peer.Effect}

/-- **`one_renderer`, which `subscriptions_exact` replaced**: of any parts whose subscriptions are
exact, a live terminal's screen is a line per row, each with the row's text as `capture` prints it
and compact spans that expand to its pens, then its cursor and its clean title, so that its lines'
text is what `capture` prints. -/
theorem SubscriptionsExact.one_renderer
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (v : V) (row : Terminal.Vt.Row) (hv : live v) :
    ((render v).lines.map fun line => line.text ++ [0x0A]).flatten = screenText v ∧
      (render v).lines = (List.range (rowCount v)).map (fun y => lineOf (getRow v y)) ∧
      (lineOf row).text = rowText row ∧
      Span.expand (lineOf row).spans = Line.pens row ∧
      Span.Compact (lineOf row).spans ∧
      (render v).cursor =
        { x := (cursorPos v).1, y := (cursorPos v).2, visible := (getModes v).cursorVisible } ∧
      (render v).title = (windowTitle v).map textChar := h.1 v row hv

/-- **`history_log_exact`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready, a history's log counts what it drops. -/
theorem SubscriptionsExact.history_log_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (evs : List Event) (version : String) (id : Id) (pending left : Log Line) (screen : Screen)
    (ready : phase (reach init step evs) = .ready version) :
    HistoryLog watching step result (reach init step evs) id pending screen left :=
  (h.2.2.1 evs version ready).1 id pending screen left

/-- **`serve_attach_exact`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, at every state a connection holds once ready, an attach's stream is
exact. -/
theorem SubscriptionsExact.serve_attach_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (evs : List Event) (version : String) (id : Id) (dec : Session.Wire.Decoder)
    (pending bytes screen : List UInt8) (found : Api.Found) (said : Log String)
    (ready : phase (reach init step evs) = .ready version) :
    AttachStream watching step result answerOf code paint feed (reach init step evs) id dec pending
      bytes screen found said :=
  (h.2.2.1 evs version ready).2.1 id dec pending bytes screen found said

/-- **`screen_table_exact`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, at every state a connection holds once ready, a screen's table is
exact. -/
theorem SubscriptionsExact.screen_table_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (evs : List Event) (version : String) (id : Id) (was now screen : Screen) (left : Log Line)
    (ready : phase (reach init step evs) = .ready version) :
    ScreenTable watching step result screenChanges (reach init step evs) id was now screen left :=
  (h.2.2.1 evs version ready).2.2.1 id was now screen left

/-- **`changed_exactly`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready with its subscription open, a free writer
sends exactly the records that changed and the keys that went, when any did, and then has told the
latest records. -/
theorem SubscriptionsExact.changed_exactly
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (evs : List Event) (version : String) (id : Id) (was now : List Record)
    (ready : phase (reach init step evs) = .ready version)
    (subscribed : subscription (reach init step evs) = some id)
    (toldWas : told (reach init step evs) = some was)
    (latestNow : latest (reach init step evs) = some now) :
    (step (reach init step evs) .writable).2 =
        (if changes was now = [] ∧ removed was now = [] then []
        else [.notify "sessions/changed" (update id (changes was now) (removed was now))]) ∧
      subscription (step (reach init step evs) .writable).1 = some id ∧
      told (step (reach init step evs) .writable).1 = some now ∧
      latest (step (reach init step evs) .writable).1 = some now :=
  let held := (h.2.2.1 evs version ready).2.2.2.2.2 id was now subscribed toldWas latestNow
  ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1⟩

/-- **`remote_attach_exact`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, a remote attach shows exactly the bytes the host's `session/attach` sends,
and sends it exactly the keys typed. -/
theorem SubscriptionsExact.remote_attach_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8) :
    Remote.Relays relay keys id stream typed := h.2.2.2.1 id stream typed

/-- **`table_one_renderer`, which `subscriptions_exact` replaced**: of any parts whose
subscriptions are exact, one renderer draws a table's grids: a row's runs are its cells in maximal
runs of one pen, and its scalars, trimmed and in UTF-8, are the row as `capture` prints it, and
every frame of a live terminal's grid is one serve-table 1 admits. -/
theorem SubscriptionsExact.table_one_renderer
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep) :
    Table.OneRenderer live rowCount colCount getRow utf8s trim rowText render runs grid frames :=
  h.2.1

/-- **`table_follows`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready, a table follows its screen exactly, in
numbered frames. -/
theorem SubscriptionsExact.table_follows
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (evs : List Event) (version : String) (ready : phase (reach init step evs) = .ready version) :
    TableFollows watching step result answerOf code frames (reach init step evs) :=
  (h.2.2.1 evs version ready).2.2.2.1

/-- **`controls_reach`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, at every state a connection holds once ready, a control's answer means what
happened. -/
theorem SubscriptionsExact.controls_reach
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep)
    (evs : List Event) (version : String) (ready : phase (reach init step evs) = .ready version) :
    ControlsReach watching step result (reach init step evs) :=
  (h.2.2.1 evs version ready).2.2.2.2.1

/-- **`table_controls`, which `subscriptions_exact` replaced**: of any parts whose subscriptions
are exact, a table's projection is serve-table 1's peer. -/
theorem SubscriptionsExact.table_controls
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText render lineOf init phase subscription told latest watching step result answerOf code
        paint feed screenChanges push relay keys colCount utf8s trim runs grid frames peerStart
        peerReadOnly peerVersion peerEnded reader peerStep) :
    Table.Peer.Projects peerStart peerReadOnly peerVersion peerEnded reader peerStep := h.2.2.2.2.1

end Linger.App.Serve

end

namespace Linger.App.Serve

open ExactJSON (Value)

/-! ## linger's subscriptions -/

/-- **A history's log counts what it drops**, at every ready state. -/
theorem history_log (s : State) (version : String) (id : Id) (pending left : Log Line)
    (screen : Screen) (ready : s.phase = .ready version) :
    HistoryLog State.watching step result s id pending screen left :=
  ⟨fun asked =>
    ⟨(watched_history_opens s version id screen left ready asked).1, _,
      (watched_history_opens s version id screen left ready asked).2, by
      simpa [Log.reads] using Log.append_masks historyCap {} left⟩,
    fun holds =>
    ⟨(watched_history s version id pending screen left ready holds).1,
      ⟨_, (watched_history s version id pending screen left ready holds).2,
        Log.append_masks _ pending left⟩,
      (flush_history s version id pending ready holds).1,
      (flush_history s version id pending ready holds).2⟩⟩

/-- **A screen's table is exact**, at every ready state. -/
theorem screen_table (s : State) (version : String) (id : Id) (was now screen : Screen)
    (left : Log Line) (ready : s.phase = .ready version) :
    ScreenTable State.watching step result Screen.changes s id was now screen left :=
  ⟨fun asked => watched_screen_opens s version id screen left ready asked, fun holds =>
    ⟨(watched_screen s version id was now screen left ready holds).1,
      (watched_screen s version id was now screen left ready holds).2,
      (flush_screen s version id was now ready holds).1,
      (flush_screen s version id was now ready holds).2⟩,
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
  · obtain ⟨opened, toldFirst, latestFirst⟩ := step_opened s version id rows ready subscribed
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
      Terminal.Render.textChar Terminal.Render.rowText Screen.render Line.of State.init State.phase
      State.subscription State.told State.latest State.watching step result Api.answer
      Os.Answer.code paint Session.Wire.Decoder.feed Screen.changes Log.push Remote.relay
      Remote.keys Terminal.Vt.Vt.colCount Terminal.Render.utf8s Terminal.Render.dropTrailingBlanks
      Table.row Table.render Table.changes Table.Peer.start Table.Peer.State.readOnly
      Table.Peer.State.version Table.Peer.State.ended Table.Peer.Control.reader Table.Peer.step :=
  ⟨fun v row hv =>
    ⟨Screen.render_capture v hv, Screen.render_lines v, Line.of_text row, Line.of_spans row,
      Line.of_compact row, Screen.render_cursor v, Screen.render_title v⟩,
    Table.one_renderer, fun _ version ready =>
    ⟨fun id pending screen left => history_log _ version id pending left screen ready,
      fun id dec pending bytes screen found said =>
      attach_stream _ version id dec pending bytes screen found said ready,
      fun id was now screen left => screen_table _ version id was now screen left ready,
      table_follows_spec _ version ready, controls_reach_spec _ version ready,
      fun id was now subscribed toldWas latestNow =>
        let written := step_writable _ version id was now ready subscribed toldWas latestNow
        let quiet := table_converges _ version id was now ready subscribed toldWas latestNow
        ⟨written.1, written.2.1, written.2.2.1, written.2.2.2, quiet.1, quiet.2⟩⟩,
    Remote.relays, Table.Peer.projects, log_bounded⟩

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
    (read : Method.reader.fromValue? (.table #[(method, params)]) = .ok m)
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

/-- `session/history` of the session `a`, as the request 2. -/
def historyLine : Event :=
  .received (.ok (request (.integer 2) "session/history" (.table #[("name", .string "a")])))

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
      Method.reader.fromValue? (.table #[("session/history", .table #[("name", .string "a")])]) =
        .ok (.«session/history» "a") :=
    Method.reader_json (.«session/history» "a")
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

/-- `session/attach` of the session `a`, writable, as the request 2. -/
def attachLine : Event :=
  .received (.ok (request (.integer 2) "session/attach" (.table #[("name", .string "a")])))

/-- **A connection that heard a clean handshake and `session/attach` attaches writable**, its
first read not yet come. -/
theorem reach_attach :
    reach State.init step (cleanHandshake ++ [attachLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching false)] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ attachLine).1 = _
  unfold attachLine
  have read :
      Method.reader.fromValue? (.table #[("session/attach", .table #[("name", .string "a")])]) =
        .ok (.«session/attach» none "a" none) :=
    Method.reader_json (.«session/attach» none "a" none)
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

/-- **An attach's first read, of nothing, opens its stream**, with nothing waiting. -/
theorem reach_stream :
    reach State.init step (cleanHandshake ++ [attachLine, .read (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream false {} [])] } : StateRec) := by
  rw [show cleanHandshake ++ [attachLine, .read (.integer 2) []] =
      (cleanHandshake ++ [attachLine]) ++ [.read (.integer 2) []] from rfl,
    reach_append, reach_attach]
  have quiet : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Session.Wire.decode] using Session.Wire.decode_encode_stream [] (by simp)
  simp [reach, step, readAttach, State.phase, State.watching, streamed, quiet, State.setWatch,
    Session.Wire.shown]

/-- `session/attach` read-only, as the request 2. -/
def readOnlyAttachLine : Event :=
  .received
    (.ok
      (request (.integer 2) "session/attach"
        (.table #[("name", .string "a"), ("readOnly", .boolean true)])))

/-- **A connection that heard a clean handshake and a read-only `session/attach` attaches
read-only**, its first read not yet come. -/
theorem reach_readOnlyAttach :
    reach State.init step (cleanHandshake ++ [readOnlyAttachLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .attaching true)] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ readOnlyAttachLine).1 = _
  unfold readOnlyAttachLine
  have read :
      Method.reader.fromValue?
          (.table
            #[("session/attach", .table #[("name", .string "a"), ("readOnly", .boolean true)])]) =
        .ok (.«session/attach» none "a" (some true)) :=
    Method.reader_json (.«session/attach» none "a" (some true))
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

/-- **A read-only attach's first read, of nothing, leaves it streaming read-only**, having shown
nothing. -/
theorem reach_readOnlyStream :
    reach State.init step (cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .stream true {} [])] } : StateRec) := by
  rw [show cleanHandshake ++ [readOnlyAttachLine, .read (.integer 2) []] =
      (cleanHandshake ++ [readOnlyAttachLine]) ++ [.read (.integer 2) []] from rfl,
    reach_append, reach_readOnlyAttach]
  have quiet : Session.Wire.Decoder.feed {} [] = ({ buf := [], errored := false }, []) := by
    simpa [Session.Wire.decode] using Session.Wire.decode_encode_stream [] (by simp)
  simp [reach, step, readAttach, State.phase, State.watching, streamed, quiet, State.setWatch,
    Session.Wire.shown]

/-- `session/table`, as the request 2. -/
def tableLine : Event :=
  .received (.ok (request (.integer 2) "session/table" (.table #[("name", .string "a")])))

/-- **A connection that heard a clean handshake and `session/table` waits for its table's first
look**, writable. -/
theorem reach_tabling :
    reach State.init step (cleanHandshake ++ [tableLine]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim",
         watches := [(.integer 2, .tabling false)] } : StateRec) := by
  rw [reach_append, reach_cleanHandshake]
  show (step _ tableLine).1 = _
  unfold tableLine
  have read :
      Method.reader.fromValue? (.table #[("session/table", .table #[("name", .string "a")])]) =
        .ok (.«session/table» "a" none) :=
    Method.reader_json (.«session/table» "a" none)
  rw [stream_line _ _ _ _ _ _ (request?_request _ _ _) read rfl protocolVersion rfl (by rfl)]
  rfl

/-- `sessions/subscribe`, as the request 2. -/
def subscribeLine : Event :=
  .received (.ok (request (.integer 2) "sessions/subscribe" (.table #[])))

/-- **A connection that heard a clean handshake, `sessions/subscribe` and its listing holds the
sessions table**, having told its subscriber the records it found, none. -/
theorem reach_opened :
    reach State.init step (cleanHandshake ++ [subscribeLine, .opened (.integer 2) []]) =
      ({ stage := .ready protocolVersion, clientName := "leanvim", open? := some (.integer 2),
         toldRecords := some [], latestRecords := some [] } : StateRec) := by
  rw [show cleanHandshake ++ [subscribeLine, .opened (.integer 2) []] =
      (cleanHandshake ++ [subscribeLine]) ++ [.opened (.integer 2) []] from rfl,
    reach_append, reach_append, reach_cleanHandshake]
  have read :
      Method.reader.fromValue? (.table #[("sessions/subscribe", .table #[])]) =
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

/-- `typesAlways` steps every state as the step it wraps does. -/
theorem typesAlways_state {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    (typesAlways step s ev).1 = (step s ev).1 := by
  unfold typesAlways
  repeat' split
  all_goals rfl

end Linger.App.Serve
