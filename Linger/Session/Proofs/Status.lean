module

import all Linger.Session.CoreCode
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Mediation
import all Linger.Session.CoreCode.Wire
import all Terminal.CoreCode.Render
import all Terminal.Proofs.Mediation
import all Terminal.Proofs.Render
import all Linger.Session.Proofs.Wire
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Session
import Std.Data.String.ToNat
public import Linger.Session.CoreSpec

/-! # What a session's status says

A session's status says only what its program's signals prove, and a program says through
`sd_notify` that it is ready and what its status text is. The daemon state machine's theorems
(`Linger.Session.Proofs.Session`) reach these through `import all`, as they reach the session's
code, and these statements are module-private for the same reasons as theirs. -/

namespace Linger.Session

open Terminal
open Linger.Session.Wire (Msg)
open Terminal.Replay (Plan)
open Terminal.Vt (Live LiveReachableVt Renderable)

/-! ## A status says only what a signal proves

A session's `⣷` is what its program declared, its progress under way or a command its shell's
marks say runs; its `∙` is lines that entered its history while nobody looked; and no tick, the
one event that tells a session the time, changes either, nor its ask. -/

/-- The progress a session sees is what its program declared. -/
theorem seen_progress (s : State) : s.seen.progress = s.owned.progress := rfl

/-- A session sees a command run exactly while its shell's marks say one runs. -/
theorem seen_running (s : State) : s.seen.running = s.owned.commands.running.isSome := rfl

/-- Output's progress is the last report the mediator heard, else the one before. -/
theorem step_ptyOut_progress (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.seen.progress =
      ((Terminal.Mediation.feed s.terminal s.scanner chunk).progress).getD s.seen.progress := rfl

/-- No event but output changes the progress a session sees. -/
theorem step_progress_kept (s : State) (ev : Event) (out : ∀ chunk, ev ≠ .ptyOut chunk) :
    (step s ev).1.seen.progress = s.seen.progress := by
  simp only [State.seen]
  cases ev with
  | msg id m =>
    rw [step_msg]
    exact
      feedMsgs_preserves id [m] _ (P := fun t => t.progress = s.progress)
        (fun t c' m _ ht => (onMsg_progress t c' m).trans ht) rfl
  | malformed id =>
    cases hc : s.client? id with
    | none => rw [step_malformed_none s id hc]
    | some c =>
      rw [step_malformed s id c hc]
      unfold closeClient
      dsimp only
      split <;> rfl
  | ptyOut chunk => exact absurd rfl (out chunk)
  | bytes id chunk =>
    unfold step
    dsimp only
    split
    · rfl
    · rename_i c hc
      split
      · unfold closeClient; dsimp only; split <;> rfl
      · exact
          feedMsgs_preserves id (c.decoder.feed chunk).2 _ (P := fun t => t.progress = s.progress)
            (fun t c' m _ ht => (onMsg_progress t c' m).trans ht) rfl
  | connected id =>
    unfold step; dsimp only; split <;> (try split) <;> rfl
  | closed id =>
    unfold step closeClient; dsimp only; split <;> rfl
  | childExited o => simp only [step, conclude]
  | stopped o => simp only [step, conclude]
  | signal n => simp only [step, conclude]
  | tick now =>
    unfold step; dsimp only; split <;> rfl
  | observed o => rfl
  | checkpointFailed => rfl
  | notified d => rfl

/-- A tick changes nothing a session's status reads. -/
theorem step_tick_seen (s : State) (now : Nat) : (step s (.tick now)).1.seen = s.seen := by
  unfold step
  dsimp only
  split <;> rfl

/-- **Time alone changes no status**: any run of ticks leaves what the session sees as it was. -/
theorem trace_ticks_seen (s : State) (times : List Nat) :
    (trace step s (times.map Event.tick)).1.seen = s.seen := by
  induction times generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, trace]
    rw [ih, step_tick_seen]

/-- No message raises the unseen lines: a look clears them, and every other message keeps
them. -/
theorem onMsg_unseen (s : State) (c : Client) (m : Msg) (h : (onMsg s c m).1.unseenLines = true) :
    s.unseenLines = true := by
  revert h
  cases m
  all_goals
    unfold onMsg controlResize resizeOwned resize focusEffects infoMsgs outputMsgs
    dsimp only
    repeat' split
  all_goals simp_all [State.setClient]

/-- No event but output raises the unseen lines. -/
theorem step_unseen_raised (s : State) (ev : Event) (out : ∀ chunk, ev ≠ .ptyOut chunk)
    (h : (step s ev).1.seen.unseen = true) : s.seen.unseen = true := by
  simp only [State.seen, unseen] at h ⊢
  cases ev with
  | msg id m =>
    rw [step_msg] at h
    exact
      feedMsgs_preserves id [m] _ (P := fun t => t.unseenLines = true → s.unseenLines = true)
        (fun t c' m _ ht hm => ht (onMsg_unseen t c' m hm)) (fun hx => hx) h
  | malformed id =>
    cases hc : s.client? id with
    | none => rwa [step_malformed_none s id hc] at h
    | some c =>
      rw [step_malformed s id c hc] at h
      revert h
      unfold closeClient
      dsimp only
      split <;> exact fun x => x
  | ptyOut chunk => exact absurd rfl (out chunk)
  | bytes id chunk =>
    revert h
    unfold step
    dsimp only
    split
    · exact fun x => x
    · rename_i c hc
      split
      · unfold closeClient; dsimp only; split <;> exact fun x => x
      · intro h
        exact
          feedMsgs_preserves id (c.decoder.feed chunk).2 _ (P := fun t =>
            t.unseenLines = true → s.unseenLines = true)
            (fun t c' m _ ht hm => ht (onMsg_unseen t c' m hm)) (fun hx => hx) h
  | connected id =>
    revert h; unfold step; dsimp only; split <;> (try split) <;> exact fun x => x
  | closed id =>
    revert h; unfold step closeClient; dsimp only; split <;> exact fun x => x
  | childExited o =>
    revert h; simp only [step, conclude]; exact fun x => x
  | stopped o =>
    revert h; simp only [step, conclude]; exact fun x => x
  | signal n =>
    revert h; simp only [step, conclude]; exact fun x => x
  | tick now =>
    revert h; unfold step; dsimp only; split <;> exact fun x => x
  | observed o => exact h
  | checkpointFailed => exact h
  | notified d => exact h

/-- Output's unseen lines are what the mediator read: lines that entered the history with
nobody attached, kept until a look. -/
theorem step_ptyOut_unseen (s : State) (chunk : List UInt8) :
    (step s (.ptyOut chunk)).1.seen.unseen =
      (!seenBy s.roster &&
        (s.seen.unseen || (Terminal.Mediation.feed s.terminal s.scanner chunk).lines)) :=
  unseen_ptyOut s chunk

/-- A read that holds one look alone, from a connection not yet attached and a healthy decoder,
leaves no line unseen. -/
theorem step_look_unseen (s : State) (id : Nat) (chunk : List UInt8) {c : Client}
    {dec : Wire.Decoder} {m : Msg} (hc : s.client? id = some c) (fresh : c.attached = false)
    (read : c.decoder.feed chunk = (dec, [m])) (healthy : dec.errored = false) (looks : m.Looks) :
    (step s (.bytes id chunk)).1.seen.unseen = false := by
  rw [step_bytes_single hc read healthy]
  simp only [State.seen, unseen]
  cases m <;> simp only [Msg.Looks] at looks
  · unfold onMsg resizeOwned resize
    simp only [fresh, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl
  · rw [onMsg_screen _ _ rfl]

/-- A look, from a connection not yet attached whose record answered no request, leaves no line
unseen. -/
theorem step_msg_look_unseen (s : State) (id : Nat) {m : Msg} {c : Client}
    (hc : s.client? id = some c) (fresh : c.attached = false) (unanswered : c.answered = false)
    (looks : m.Looks) : (step s (.msg id m)).1.seen.unseen = false := by
  simp only [step, hc]
  simp only [State.seen, unseen]
  cases m <;> simp only [Msg.Looks] at looks
  · unfold onMsg resizeOwned resize
    simp only [fresh, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl
  · rw [onMsg_screen _ _ unanswered]

/-- What a session sees of its program's asks is what the program owns. -/
theorem seen_asks (s : State) : s.seen.asks = s.owned.asks := rfl

/-- A reading of the world at time 0, the clock the window rule's witnesses read. -/
def atZero : Observation := { nowMs := 0, wallS := 0, login := false, foreground := none }

/-- A session whose program wrote, read at time 0 before its daemon's poll round ended. -/
def wroteUnticked : State :=
  (trace step (State.boot (Vt.Vt.init 2 1) [] []) [.ptyOut [], .observed atZero]).1

/-- The age `info` reports of a session with no metadata, no record fields, no ending, no title,
notification or ending to tell, once its daemon read the world: the seconds since the program
last wrote, and none before any output. -/
theorem lookup_idle (s : State) (o : Observation) (hm : s.metaKv = []) (hfs : s.fields = [])
    (he : s.ended = none) (ho : s.observed = some o) (ht : s.vt.windowTitle = "")
    (hn : s.notice = none) (hf : s.finished = none) :
    (infoFields s).lookup "idle" = s.lastOutMs.map fun t => toString ((o.nowMs - t) / 1000) := by
  cases hl : s.lastOutMs <;> cases hs : s.status <;> cases hfg : o.foreground <;>
    cases hec : o.echo <;>
    simp [infoFields, hm, hfs, he, ho, ht, hn, hf, hl, hs, hfg, hec, titleFields, noticeFields,
      finishedFields, presentFields, notifiedFields, State.owned, State.commands, State.roster,
      List.lookup] <;>
    grind

/-- The count `info` reports of the output since the last look, for a session with no
metadata. -/
theorem lookup_behind (s : State) (hm : s.metaKv = []) :
    (infoFields s).lookup "behind" = some (toString (behind s)) := by
  simp [infoFields, hm, List.lookup]

/-- Before the tick, the window rule finds no output time, so it reads the session quiet… -/
theorem windowed_unticked :
    (Seen.windowed infoFields State.seen wroteUnticked).running = false := by decide +kernel

/-- …and once the tick records the output's time, within three seconds, it reads it working… -/
theorem windowed_ticked :
    (Seen.windowed infoFields State.seen (step wroteUnticked (.tick 0)).1).running = true := by
  simp only [Seen.windowed]
  rw [lookup_idle _ atZero rfl rfl rfl rfl rfl rfl rfl,
    show (step wroteUnticked (.tick 0)).1.lastOutMs = some 0 by decide +kernel]
  simp [atZero, Nat.toNat?_repr]

/-- …though the program declared nothing. -/
theorem ticked_declares_nothing :
    (step wroteUnticked (.tick 0)).1.owned.commands.running.isSome = false := by decide +kernel

/-- Any output since the last look counts as unseen for the rule that reads `behind`… -/
theorem anyOutput_output :
    (Seen.anyOutput infoFields State.seen
          (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [])).1).unseen =
      true := by
  simp only [Seen.anyOutput]
  rw [lookup_behind _ rfl,
    show behind (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut [])).1 = 1 from rfl]
  simp [Nat.toNat?_repr]

/-- …which reads nothing unseen before any output. -/
theorem anyOutput_boot :
    (Seen.anyOutput infoFields State.seen (State.boot (Vt.Vt.init 2 1) [] [])).unseen = false := by
  simp only [Seen.anyOutput]
  rw [lookup_behind _ rfl, show behind (State.boot (Vt.Vt.init 2 1) [] []) = 0 from rfl]
  simp [Nat.toNat?_repr]

/-- ConEmu's progress report of state `state`, a digit, ended by BEL. -/
def report (state : UInt8) : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B, 0x34, 0x3B, state, 0x07]

/-- A report reads as the state its digit names, from ground, on any terminal. -/
theorem feed_report (v : Vt.Vt) (state : UInt8) (plain : state ≠ 0x07 ∧ state ≠ 0x1B) :
    (Terminal.Mediation.feed v .ground (report state)).progress =
      Terminal.Mediation.progressOf [0x39, 0x3B, 0x34, 0x3B, state] := by
  have h :=
    Terminal.Mediation.feed_osc_progress v [0x39, 0x3B, 0x34, 0x3B, state]
      (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact plain
          | decide)
      (by simp [Terminal.Mediation.oscCap]) [0x07] (Or.inl rfl)
  exact h

/-- A session that declared an error, on a two-column terminal. -/
def declaredError : State := (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x32))).1

/-- It sees the error it declared… -/
theorem declaredError_progress : declaredError.seen.progress = some .error := by
  rw [declaredError, step_ptyOut_progress,
    show State.terminal (State.boot (Vt.Vt.init 2 1) [] []) = Vt.Vt.init 2 1 from rfl,
    show State.scanner (State.boot (Vt.Vt.init 2 1) [] []) = .ground from rfl,
    feed_report _ _ (by decide)]
  rfl

/-- …and its scanner is back between sequences. -/
theorem declaredError_scanner : declaredError.scanner = .ground := by decide +kernel

/-- A fresh session's report of state `state` is what it sees. -/
theorem boot_report_progress (state : UInt8) (plain : state ≠ 0x07 ∧ state ≠ 0x1B) :
    (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report state))).1.seen.progress =
      (Terminal.Mediation.progressOf [0x39, 0x3B, 0x34, 0x3B, state]).getD none := by
  rw [step_ptyOut_progress,
    show State.terminal (State.boot (Vt.Vt.init 2 1) [] []) = Vt.Vt.init 2 1 from rfl,
    show State.scanner (State.boot (Vt.Vt.init 2 1) [] []) = .ground from rfl,
    feed_report _ _ plain]
  rfl

/-- Losing the declaration at the next output, as `forgetsProgress` does, leaves none. -/
theorem forgets_declaredError :
    (forgetsProgress step declaredError (.ptyOut [])).1.seen.progress = none := by
  show (step declaredError (.ptyOut (clearProgress ++ []))).1.seen.progress = none
  rw [step_ptyOut_progress, declaredError_scanner, List.append_nil,
    show clearProgress = report 0x30 from rfl, feed_report _ _ (by decide)]
  rfl

/-- The report of a fresh two-column session is heard from ground on its own terminal. -/
theorem boot_report_feed (state : UInt8) (plain : state ≠ 0x07 ∧ state ≠ 0x1B) :
    (Terminal.Mediation.feed (State.boot (Vt.Vt.init 2 1) [] []).terminal
          (State.boot (Vt.Vt.init 2 1) [] []).scanner (report state)).progress =
      Terminal.Mediation.progressOf [0x39, 0x3B, 0x34, 0x3B, state] := feed_report _ _ plain

/-- Read as progress under way, a declared error is no longer the error the report declared. -/
theorem errorWorks_report :
    (Seen.errorWorks State.seen
            (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x32))).1).progress =
        some .normal ∧
      ((Terminal.Mediation.feed (State.boot (Vt.Vt.init 2 1) [] []).terminal
                (State.boot (Vt.Vt.init 2 1) [] []).scanner (report 0x32)).progress).getD
          (Seen.errorWorks State.seen (State.boot (Vt.Vt.init 2 1) [] [])).progress =
        some .error := by
  refine ⟨?_, ?_⟩
  · simp only [Seen.errorWorks]
    rw [boot_report_progress _ (by decide)]
    rfl
  · rw [boot_report_feed _ (by decide)]
    rfl

/-- Read as progress under way, a declared pause is no longer the pause the report declared. -/
theorem pauseWorks_report :
    (Seen.pauseWorks State.seen
            (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x34))).1).progress =
        some .normal ∧
      ((Terminal.Mediation.feed (State.boot (Vt.Vt.init 2 1) [] []).terminal
                (State.boot (Vt.Vt.init 2 1) [] []).scanner (report 0x34)).progress).getD
          (Seen.pauseWorks State.seen (State.boot (Vt.Vt.init 2 1) [] [])).progress =
        some .paused := by
  refine ⟨?_, ?_⟩
  · simp only [Seen.pauseWorks]
    rw [boot_report_progress _ (by decide)]
    rfl
  · rw [boot_report_feed _ (by decide)]
    rfl

/-- Output with no report keeps the error a session declared. -/
theorem declaredError_kept :
    ((Terminal.Mediation.feed declaredError.terminal declaredError.scanner []).progress).getD
        declaredError.seen.progress =
      some .error := declaredError_progress

/-- Read as progress under way, the error a session declared is not the progress it owns. -/
theorem errorWorks_declaredError :
    (Seen.errorWorks State.seen declaredError).progress ≠ declaredError.owned.progress := by
  rw [show (Seen.errorWorks State.seen declaredError).progress = some .normal from
      errorWorks_report.1,
    ← seen_progress, declaredError_progress]
  decide

/-- A session that declared a pause, on a two-column terminal. -/
def declaredPause : State := (step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x34))).1

/-- Read as progress under way, the pause a session declared is not the progress it owns. -/
theorem pauseWorks_declaredPause :
    (Seen.pauseWorks State.seen declaredPause).progress ≠ declaredPause.owned.progress := by
  rw [show (Seen.pauseWorks State.seen declaredPause).progress = some .normal from
      pauseWorks_report.1,
    ← seen_progress, declaredPause, boot_report_progress _ (by decide)]
  decide

/-- A session that declared an error under a transition that loses a declared state at the next
output, as `forgetsProgress` does. -/
def forgotError : State :=
  (forgetsProgress step (State.boot (Vt.Vt.init 2 1) [] []) (.ptyOut (report 0x32))).1

/-- It owns the error it declared… -/
theorem forgotError_progress : forgotError.owned.progress = some .error := by decide +kernel

/-- …and its scanner is back between sequences… -/
theorem forgotError_scanner : forgotError.scanner = .ground := by decide +kernel

/-- …and its next output, which declares nothing, loses the error, which output that declares
nothing keeps. -/
theorem forgets_forgotError :
    (forgetsProgress step forgotError (.ptyOut [])).1.owned.progress ≠
      ((Terminal.Mediation.feed forgotError.terminal forgotError.scanner []).progress).getD
        forgotError.owned.progress := by
  show (step forgotError (.ptyOut (clearProgress ++ []))).1.seen.progress ≠ _
  rw [step_ptyOut_progress, forgotError_scanner, List.append_nil,
    show clearProgress = report 0x30 from rfl, feed_report _ _ (by decide)]
  show none ≠ forgotError.owned.progress
  rw [forgotError_progress]
  decide

/-- Empty output adds no line to the history. -/
theorem feed_nil_lines (v : Vt.Vt) (scan : Terminal.Mediation.Scan) :
    (Terminal.Mediation.feed v scan []).lines = false := rfl

/-! ## What the program says through `sd_notify`

A program is ready once a notification it sent says `READY=1`, and its status text is the last
`STATUS=` it sent: a notification changes these and nothing else does. -/

/-- The notifications of a trace are its first event's, then the rest's. -/
theorem Notify.heard_cons (ev : Event) (evs : List Event) :
    Notify.heard (ev :: evs) = Notify.heard [ev] ++ Notify.heard evs := by cases ev <;> rfl

/-- Notifications in turn say a program is ready when one of them does. -/
theorem Notify.ready_append (a b : List (List UInt8)) :
    Notify.ready (a ++ b) = (Notify.ready a || Notify.ready b) := by
  simp [Notify.ready, List.any_append]

/-- The status text of notifications in turn is the later ones' last, else the earlier ones'. -/
theorem Notify.status_append (a b : List (List UInt8)) :
    Notify.status (a ++ b) = (Notify.status b).or (Notify.status a) := by
  simp only [Notify.status, List.flatMap_append, List.filterMap_append, List.getLast?_append]

/-- One event leaves the readiness and the status text as its notification, if it is one, says. -/
theorem step_notified_fields (s : State) (ev : Event) :
    (step s ev).1.owned.ready = (s.owned.ready || Notify.ready (Notify.heard [ev])) ∧
      (step s ev).1.owned.status = (Notify.status (Notify.heard [ev])).or s.owned.status := by
  have none : Notify.ready [] = false ∧ Notify.status [] = none := ⟨rfl, rfl⟩
  cases ev with
  | notified d => exact ⟨rfl, rfl⟩
  | ptyOut chunk =>
    rw [step_ptyOut_owned]
    simp [Owned.hear, Notify.heard, none]
  | bytes id chunk =>
    rcases step_bytes_owned s id chunk with h | ⟨h, -⟩ <;> rw [h] <;>
      simp [Owned.look, Notify.heard, none]
  | msg id m =>
    rcases step_msg_owned s id m with h | ⟨h, -⟩ <;> rw [h] <;>
      simp [Owned.look, Notify.heard, none]
  | observed o =>
    rw [step_observed_owned]
    simp [Owned.observe, Notify.heard, none]
  | _ =>
    rw [step_owned_kept s _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)]
    simp [Notify.heard, none]

/-- **A program is ready once it said so, and its status is the last it gave**: a trace leaves the
readiness and the status text as its notifications, in order, say, from what they were before. -/
theorem trace_notified (s : State) (evs : List Event) :
    (trace step s evs).1.owned.ready = (s.owned.ready || Notify.ready (Notify.heard evs)) ∧
      (trace step s evs).1.owned.status = (Notify.status (Notify.heard evs)).or s.owned.status := by
  induction evs generalizing s with
  | nil =>
    exact
      ⟨by simp [trace, Notify.heard, Notify.ready], by simp [trace, Notify.heard, Notify.status]⟩
  | cons ev evs ih =>
    obtain ⟨h1, h2⟩ := ih (step s ev).1
    obtain ⟨e1, e2⟩ := step_notified_fields s ev
    simp only [trace]
    rw [h1, h2, e1, e2, Notify.heard_cons ev evs, Notify.ready_append, Notify.status_append]
    exact ⟨Bool.or_assoc _ _ _, Option.or_assoc.symm⟩

/-- A session that reads its program's output as notifications is ready once the output says
`READY=1`: the kill's witness. -/
theorem outputNotifies_ready :
    (trace (outputNotifies step) (State.boot (Vt.Vt.init 1 1) [] [])
          [.ptyOut [0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]]).1.owned.ready =
      true := by
  simp only [trace, outputNotifies, List.append_nil]
  rw [step_notified_owned]
  simp only [Owned.notify]
  have : Notify.ready [[0x52, 0x45, 0x41, 0x44, 0x59, 0x3D, 0x31]] = true := rfl
  rw [this, Bool.or_true]

end Linger.Session
