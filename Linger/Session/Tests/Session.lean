module

import all Linger.Session.CoreCode
-- These fixtures read the screen they assert about and run compiled under `native_decide`.
import all Terminal.CoreCode.Vt
import all Linger.Session.CoreCode.Wire
import Linger.Session.WorldSpec
import Os.WorldSpec
import Linger.Session.Tests.Reads
meta import Linger.Session.CoreCode
meta import Linger.Session.Tests.Reads

/-! # Session state-machine scenario tests

Whole client conversations at the pure level: events in, effects out —
no sockets involved. Frames are built with the real `Wire.encode` and read
through each connection's framer (`Reads.run`), as the daemon reads them, so
these also exercise the decoding path the daemon runs.

**Friend module**: the fixtures that rig rosters and
scanners directly (`{ s0 with clients := …, scan := … }`) are legitimate test
scaffolding, and `import all Linger.Session` is what admits it; the daemon
itself cannot do the same. -/

namespace Linger.Session.Tests

open Terminal
open Terminal.Mediation
open Linger.Session.Wire (Msg encode)
open Terminal.Replay (Plan)
open Linger.Session.Tests.Reads (Input)

def s0 : State := { vt := Vt.Vt.init 20 5, metaKv := [("name", "t")] }

/-- Run a list of inputs, collecting effects — `Reads.run`, which reads each connection's bytes
through its framer, as the daemon does, and steps every other event as it comes (so every
scenario below concretely pins its state threading + effect order), with the test-friendly
argument order. -/
def run (ins : List Input) (s : State := s0) : State × List (Effect Plan) := Reads.run s ins

/-- Attach: client connects, sends attach frame, gets a restore
(output frames) and the pty is resized. -/
example :
    (let (s, effs) := run [.connected 1, .bytes 1 (encode (.attach .writable 100 30))]
     (s.client? 1).any (·.attached)
       && effs.contains (.resizePty 100 30)
       && effs.any (fun e => match e with | .replay 1 _ => true | _ => false)
       && s.vt.cols == 100 && s.vt.rows == 30) = true := by native_decide

/-- Keystrokes are forwarded to the pty verbatim, not interpreted. -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 80 24)),
            .bytes 1 (encode (.input [104, 105]))]
     effs.contains (.typePty 1 [104, 105])) =
      true := by
  native_decide

/-- What the program a resume starts finds on its terminal, 3 columns by 2 rows, where the program
before it wrote `text`: where it begins, how many rows the history holds and the screen as text. -/
def begins (text : String) : (Nat × Nat) × Nat × List UInt8 :=
  let v := bootVt (some ((Vt.Vt.init 3 2).feed text.toUTF8.toList))
  (v.cursorPos, v.scrollback.length, Render.screenText v)

/-- A resume's program begins on the row below what the screen shows, however far down its cursor
was, and at the top of a screen that shows nothing. -/
example :
    (begins "ab" == ((0, 1), 0, "ab\n\n".toUTF8.toList) &&
        begins "ab\r\n" == ((0, 1), 0, "ab\n\n".toUTF8.toList) &&
        begins "\r\n" == ((0, 0), 0, "\n\n".toUTF8.toList)) =
      true := by
  native_decide

/-- A resume's program begins on a row of its own below a full screen: the screen moves up by a row,
its top one into the history. -/
example : begins "ab\r\ncd" = ((0, 1), 1, "cd\n\n".toUTF8.toList) := by native_decide

/-- pty output reaches the emulator AND every attached client — but a
detached session still advances (the detach theorems, executable form). -/
example :
    (let (s1, effs1) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24)),
                             .ptyOut "hello".toUTF8.toList]
     let (s2, effs2) := run [.ptyOut "hello".toUTF8.toList]
     effs1.any (fun e => match e with | .send 1 (.output _) => true | _ => false)
       && !effs2.any (fun e => match e with | .send _ _ => true | _ => false)
       && ((s1.vt.getRow 0).toList.take 5 == (s2.vt.getRow 0).toList.take 5)) = true := by
  native_decide

/-- The output frames effects send client `id`, in order. -/
def framesTo (id : Nat) (effs : List (Effect Plan)) : List (List UInt8) :=
  effs.filterMap
    (fun e =>
      match e with
      | .send to (.output bs) => if to == id then some bs else none
      | _ => none)

/-- The output frames an attached client is sent for one read of the session's program's bytes. -/
def sentAttached (bytes : List UInt8) : List (List UInt8) :=
  let (s, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24))]
  framesTo 1 (run [.ptyOut bytes] s).2

/-- Output longer than a frame is cut before an OSC that would straddle the cut: 60 KiB of text
and then a 10 KiB OSC 52 go as two frames, the text and the whole OSC, where a cut every 64 KiB
would end the first frame inside the OSC (`Output.Splits`). -/
example :
    (let text := List.replicate 61440 0x41
     let osc := [0x1B, 0x5D] ++ "52;c;".toUTF8.toList ++ List.replicate 10232 0x41 ++ [0x07]
     sentAttached (text ++ osc) == [text, osc]) = true := by
  native_decide

/-- Nor is a frame cut inside a UTF-8 character: 65535 bytes of text and then `é`, two bytes, go
as the text and then the character. -/
example :
    (let text := List.replicate 65535 0x61
     sentAttached (text ++ "é".toUTF8.toList) == [text, "é".toUTF8.toList]) =
      true := by
  native_decide

def ptyWrites (effs : List (Effect Plan)) : List (List UInt8) :=
  effs.filterMap
    (fun e =>
      match e with
      | .writePty bs => some bs
      | _ => none)

def ptyResizes (effs : List (Effect Plan)) : List (UInt32 × UInt32) :=
  effs.filterMap
    (fun e =>
      match e with
      | .resizePty c r => some (c, r)
      | _ => none)

/-- DA1 is owned once with zero, one, or two clients: the reply stream is
identical and no presentation output frame leaks the request. -/
example :
    (let query := [ESC, 0x5B, 0x63]
     let one : State := { s0 with clients := [{ id := 1, attached := true }] }
      let two : State :=
        { s0 with clients := [{ id := 1, attached := true }, { id := 2, attached := true }] }
      let rz := step s0 (.ptyOut query)
      let r1 := step one (.ptyOut query)
      let r2 := step two (.ptyOut query)
      ptyWrites rz.2 == [da1Reply] && ptyWrites r1.2 == [da1Reply] &&
        ptyWrites r2.2 == [da1Reply] &&
        !r1.2.any
            (fun e =>
              match e with
              | .send _ (.output _) => true
              | _ => false) &&
        !r2.2.any
            (fun e =>
              match e with
              | .send _ (.output _) => true
              | _ => false)) =
      true := by
  native_decide

/-- A query split across pty reads persists in the sole scanner and replies
once when its final byte arrives. -/
example :
    (let first := step s0 (.ptyOut [ESC, 0x5B])
     let second := step first.1 (.ptyOut [0x63])
     first.2.isEmpty && ptyWrites second.2 == [da1Reply] &&
       second.1.scan == .ground) = true := by
  native_decide

/-- Child exit first saves the terminal as the name's final screen, asking nothing of what the
program left running, then flushes an incomplete prefix before exited/close effects and resets the
scanner without feeding those bytes to `Vt` again; the attached client saw the ending, so the
checkpoint is deleted. -/
example :
    (let s : State := { s0 with scan := .csi [0x5B, ESC],
                                clients := [{ id := 7, attached := true }] }
     let r := step s (.childExited (.exited 0))
     r.1.scan == .ground && r.1.vt.cursor == s.vt.cursor &&
       r.2 == [.finalScreen, .send 7 (.output [ESC, 0x5B]),
               .send 7 (.ended (.exited 0)), .send 7 (.exited 0), .close 7,
               .record (.ended (.exited 0)), .dropCheckpoint, .exit]) = true := by
  native_decide

/-- A program that ends within a UTF-8 character leaves it as the terminal's decoder does: no byte
comes to cut it short, so the terminal draws nothing of it, and no client is shown anything of it,
neither its bytes nor a U+FFFD, so that each client draws what the terminal draws. -/
example :
    (let s : State := { s0 with clients := [{ id := 7, attached := true }] }
     let fed := step s (.ptyOut [0x61, 0xE2, 0x82])
      let r := step fed.1 (.childExited (.exited 0))
      fed.1.scan == .lead [0x82, 0xE2] && fed.1.vt.u8need == 1 && r.1.scan == .ground &&
        Render.screenText r.1.vt == Render.screenText (step s (.ptyOut [0x61])).1.vt &&
        r.2 ==
          [.finalScreen, .send 7 (.ended (.exited 0)), .send 7 (.exited 0), .close 7,
            .record (.ended (.exited 0)), .dropCheckpoint, .exit]) =
      true := by
  native_decide

/-- A watcher is told the same ending, and sees it as a typist does. A connection that only
waits hears it but sees nothing, so the session is kept. -/
example :
    (let watched : State := { s0 with clients := [{ id := 7, attached := true, mode := .readOnly }] }
     let waited : State := { s0 with clients := [{ id := 7, waiting := true }] }
     (step watched (.childExited (.exited 0))).2.getLast? == some .exit &&
       (step watched (.childExited (.exited 0))).2.contains .dropCheckpoint &&
       (step waited (.childExited (.exited 0))).2 ==
         [.finalScreen, .send 7 (.ended (.exited 0)), .send 7 (.exited 0),
           .close 7, .record (.ended (.exited 0)), .checkpoint, .exit]) = true := by
  native_decide

/-- A client closing changes nothing but the roster (a checkpoint
effect is permitted — that's the reboot-resume save point). -/
example :
    (let (sA, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24)),
                         .ptyOut "x".toUTF8.toList]
     let (sB, effsB) := step sA (.closed 1)
     sB.clients.isEmpty && effsB.all (· == .checkpoint)
       && (sB.vt.getRow 0 == sA.vt.getRow 0)) = true := by native_decide

/-- info replies with meta and the record's fields: a description an older linger saved. -/
example :
    (let (_, effs) :=
        run [.connected 1, .bytes 1 (encode .info)]
          (State.boot (Vt.Vt.init 20 5) [("description", "dev")] [])
     effs.any
        (fun e =>
          match e with
          | .send 1 (.infoReply bs) =>
            let txt := String.fromUTF8? (ByteArray.mk bs.toArray) |>.getD ""
            txt.contains "description\tdev"
          | _ => false)) =
      true := by
  native_decide

/-- A C1 control in a description (U+009B, the 8-bit CSI) reaches `infoText` as U+FFFD, the
bytes 239 191 189: `ls --porcelain` prints these records. -/
example :
    (let (s, _) := run [] (State.boot (Vt.Vt.init 20 5) [("description", "a\u009b31mb")] [])
     let txt := String.fromUTF8? (ByteArray.mk (infoText s).toArray) |>.getD ""
     txt.contains "description\ta\uFFFD31mb" && !txt.contains '\u009b') =
      true := by
  native_decide

/-- Each restored field fits an incoming wire frame; their combined info need not. -/
def largeInfoFields (count : Nat) : List (String × String) :=
  let value := String.ofList (List.replicate (Wire.maxPayload / 2) 'x')
  (List.range count).map (fun i => (s!"tmux.{i}", value))

def storeInfoFields (fields : List (String × String)) : State × List (Effect Plan) :=
  run [.connected 1] (State.boot (Vt.Vt.init 20 5) fields [("name", "t")])

def infoReplies (effs : List (Effect Plan)) : List Msg :=
  effs.filterMap
    (fun e =>
      match e with
      | .send 1 m => some m
      | _ => none)

/-- Two restored fields make an `info` reply longer than one frame may carry. The real
wire decoder must accept the entire reply, including every byte of both fields. -/
example :
    (let fields := largeInfoFields 2
     let (s, _) := storeInfoFields fields
      let (after, effs) := run [.bytes 1 (encode .info)] s
      let msgs := infoReplies effs
      let (dec, received) := Wire.decode (msgs.flatMap encode)
      fields.all (fun (k, v) => s!"{k}={v}".toUTF8.size ≤ Wire.maxPayload) && s.fields == fields &&
        after.fields == fields &&
        Wire.maxPayload < (infoText s).length &&
        (infoText s).length < infoReplyCap &&
        msgs.length > 2 &&
        msgs.all (fun m => m.payload.length ≤ outputChunk) &&
        !dec.errored &&
        dec.buf.isEmpty &&
        received.getLast? == some .done &&
        (received.filterMap
              (fun m =>
                match m with
                | .infoReply bs => some bs
                | _ => none)).flatten ==
          infoText s) =
      true := by
  native_decide

/-- Many restored fields can exceed the whole-answer policy.
Refuse that request with the spec's refusal, text that decodes as UTF-8, without sending a prefix,
reporting done, or losing fields. -/
example :
    (let fields := largeInfoFields 9
     let (s, _) := storeInfoFields fields
      let (after, effs) := run [.bytes 1 (encode .info)] s
      fields.all (fun (k, v) => s!"{k}={v}".toUTF8.size ≤ Wire.maxPayload) && s.fields == fields &&
        after.fields == fields &&
        infoReplyCap < (infoText s).length &&
        (match infoReplies effs with
        | [.err bs] =>
          (String.fromUTF8? (ByteArray.mk bs.toArray)).map (·.toUTF8.toList) ==
            some Wire.infoRefusal
        | _ => false)) =
      true := by
  native_decide

/-- An `info` answer tells first how many bytes of the connection's input the daemon dropped, when
it dropped any: every byte of the drops of that connection's input, and of no other's, and nothing
to a connection none of whose input it dropped. -/
example :
    (let s :=
        (run
            [.connected 1, .connected 2, .event (.dropped 1 3), .event (.dropped 1 4),
              .event (.dropped 9 5)]).1
     let told := fun (effs : List (Effect Plan)) =>
        effs.filter fun e =>
          match e with
          | .send _ (.dropped _) => true
          | _ => false
      let one := (run [.msg 1 .info] s).2
      let two := (run [.msg 2 .info] s).2
      one.head? == some (.send 1 (.dropped 7)) && told one == [.send 1 (.dropped 7)] &&
        told two == [] &&
        two.getLast? == some (.send 2 .done)) =
      true := by
  native_decide

/-- Exactly the byte cap completes; one byte beyond it is refused. -/
example :
    (let atCap := infoMsgs 1 (List.replicate infoReplyCap 0x78) 0
     let over := infoMsgs 1 (List.replicate (infoReplyCap + 1) 0x78) 0
     atCap.getLast? == some (.send 1 .done) &&
       (match over with
       | [.send 1 (.err _)] => true
       | _ => false)) =
      true := by
  native_decide

/-- Every request is answered: of 1,000 `.history` requests decoded from one chunk, each is
answered, and none is refused. -/
example :
    (let (_, effs) := run [.connected 1, .bytes 1 (List.replicate 1000 (encode .history)).flatten]
     effs.count (.send 1 .done) == 1000 &&
        effs.all fun
          | .send _ (.err _) => false
          | _ => true) =
      true := by
  native_decide

/-- The events `n` releases of a framer give the connection `id`, one release after another. -/
def released (f : Framer) (id : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => (f.release id).2 ++ released (f.release id).1 id n

/-- The message each event carries, when it is a `.msg`, in order. -/
def carried (evs : List Event) :
    List (Option Msg) := evs.map fun
    | .msg _ m => some m
    | _ => none

/-- A read's requests are answered as the same requests are in reads of their own, and so are the
messages a connection's framer releases from them (`Framer.release`), one a round: a control
resize after three requests sizes the session in each. -/
example :
    (let batch := encode .info ++ encode .history ++ encode .screen ++ encode (.resize 30 10)
     let (waited, alone) :=
        run
          [.connected 1, .bytes 1 (encode .history), .bytes 1 (encode .screen),
            .bytes 1 (encode .info), .bytes 1 (encode (.resize 30 10))]
      let (read, batched) := run [.connected 2, .bytes 2 batch]
      let (framed, messages) :=
        run (.connected 3 :: (released (Framer.take {} batch) 3 4).map .event)
      alone.count (.send 1 .done) == 4 && batched.count (.send 2 .done) == 4 &&
        messages.count (.send 3 .done) == 4 &&
        waited.vt.cols == 30 &&
        read.vt.cols == 30 &&
        framed.vt.cols == 30) =
      true := by
  native_decide

/-- A release gives the input a framer holds up to its first request, and that request; the next
gives the rest, and the one after it nothing, the framer then holding nothing. -/
example :
    (let f :=
        Framer.take {}
          (encode (.input [1]) ++ encode (.input [2]) ++ encode .info ++ encode (.input [3]) ++
            encode (.resize 30 10))
     let r1 := f.release 7
      let r2 := r1.1.release 7
      let r3 := r2.1.release 7
      f.holds && carried r1.2 == [some (.input [1]), some (.input [2]), some .info] &&
        carried r2.2 == [some (.input [3]), some (.resize 30 10)] &&
        r3.2.isEmpty &&
        !r3.1.holds) =
      true := by
  native_decide

/-- A frame over `Wire.maxPayload` after a request: the request comes first, then `.malformed`
once, then nothing; a read the failed decoder takes adds nothing. -/
example :
    (let f := Framer.take {} (encode .info ++ [6, 0xFF, 0xFF, 0xFF, 0x7F])
     let r1 := f.release 7
      let r2 := r1.1.release 7
      let r3 := (r2.1.take (encode .info)).release 7
      carried r1.2 == [some .info] &&
        (match r2.2 with
        | [.malformed 7] => true
        | _ => false) &&
        r3.2.isEmpty &&
        !r3.1.holds) =
      true := by
  native_decide

/-- A frame split across two reads is one message: after the first the framer holds part of it
and nothing to release, and the second completes it, which the next release gives. -/
example :
    (let frame := encode (.resize 30 10)
     let f := Framer.take {} (frame.take 3)
      let g := f.take (frame.drop 3)
      !f.holds && f.decoder.buf.length == 3 && carried (g.release 4).2 == [some (.resize 30 10)] &&
        g.decoder.buf.isEmpty) =
      true := by
  native_decide

/-! ### `detach-all`

`onMsg_detachAll` pins the effect list as an equation; these run the same verb through the real
decoder so the promise is checked end to end, and they are what fails if an arm is rewired rather
than merely reshaped. -/

/-- **`detach-all` tells the attached clients, closes them and spares a control connection.**
Clients 1 and 2 attach; client 3 never does — it is the `linger detach` control
connection, and it is the one asking. The `.attached` filter is the claim: drop it
and client 3 closes its own socket before its `.done` is read. -/
example :
    (let (_, effs) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24)),
                           .connected 2, .bytes 2 (encode (.attach .writable 80 24)),
                           .connected 3, .bytes 3 (encode .detachAll)]
     effs.contains (.send 1 .detached) && effs.contains (.close 1)
       && effs.contains (.send 2 .detached) && effs.contains (.close 2)
       && !effs.contains (.send 3 .detached) && !effs.contains (.close 3)
       && effs.contains (.send 3 .done)) = true := by native_decide

/-- A close requested by an attached sender stops the rest of its decoded
packet before it can write input or resize the child. -/
example :
    (let s := (run [.connected 1, .bytes 1 (encode (.attach .writable 20 5))]).1
     let packet :=
        encode .detachAll ++ encode (.input [0x77]) ++ encode (.input [0x78]) ++
          encode (.resize 21 6)
      let r := run [.bytes 1 packet] s
      r.1.fields.isEmpty && r.1.vt.colCount == 20 && r.1.vt.rowCount == 5 &&
        r.2 == [.send 1 .detached, .close 1, .send 1 .done]) =
      true := by
  native_decide

/-- Detaching someone else does not stop a control connection's next command. -/
example :
    (let s := (run [.connected 1, .bytes 1 (encode (.attach .writable 20 5)), .connected 2]).1
     let r := run [.bytes 2 (encode .detachAll ++ encode (.input [0x78]))] s
     r.2 == [.send 1 .detached, .close 1, .send 2 .done, .typePty 2 [0x78]]) = true := by
  native_decide

/-- **`detach-all` keeps the pty's size.** Writers 1 and 2 attach at 30×10 and 20×5, and 1 types
last, so it owns the size; the control connection 3 detaches every client, and the closes the
runtime feeds back find no record attached, so no heir takes the size and the pty keeps 30×10. -/
example :
    (let s :=
        (run
            [.connected 1, .bytes 1 (encode (.attach .writable 30 10)), .connected 2,
              .bytes 2 (encode (.attach .writable 20 5)), .bytes 1 (encode (.input [0x61])),
              .connected 3]).1
     let r := run [.bytes 3 (encode .detachAll), .closed 1, .closed 2] s
     s.vt.cols == 30 && s.vt.rows == 10 && r.1.vt.cols == 30 && r.1.vt.rows == 10 &&
       !r.2.any (fun e => match e with | .resizePty .. => true | _ => false)) =
      true := by
  native_decide

/-- **`detach-all` saves as the last detach does**: a writer attached to a session whose screen
changed is detached by a control connection, and the session is saved once, at the `detachAll`,
before the closes; the close the runtime feeds back saves nothing more. -/
example :
    (let s := (run [.connected 1, .bytes 1 (encode (.attach .writable 30 10)), .connected 2]).1
     let r := run [.bytes 2 (encode .detachAll), .closed 1] s
     r.2.filter
         (fun e => match e with | .checkpoint | .close _ | .send _ .done => true | _ => false) ==
       [.checkpoint, .close 1, .send 2 .done]) =
      true := by
  native_decide

/-- A kill stops the decoded packet too: it closes its sender, so later input must not follow
it. -/
example :
    (let s := (run [.connected 1]).1
     let packet := encode .kill ++ encode (.resize 21 6) ++ encode (.input [0x78])
      let r := run [.bytes 1 packet] s
      r.1.fields.isEmpty && r.2 == [.stopProgram, .close 1]) =
      true := by
  native_decide

/-- One 64 KiB read of one-byte inputs with a kill near its end writes every byte
before the kill to the pty, in order, and nothing after it. -/
example :
    (let s := (run [.connected 1]).1
     let n := 10920
      let packet :=
        (List.replicate n (encode (.input [0x61]))).flatten ++ encode .kill ++
          encode (.input [0x62])
      let r := run [.bytes 1 packet] s
      packet.length ≤ 65536 &&
        r.2 == List.replicate n (.typePty 1 [0x61]) ++ [.stopProgram, .close 1]) =
      true := by
  native_decide

/-- **No message changes the fields**: the description an older linger saved and the provenance a
restored checkpoint gave stay through an attach, input, a resize and a query. -/
example :
    (let (s, _) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 20 5)),
            .bytes 1 (encode (.input [97])), .bytes 1 (encode (.resize 30 6)),
            .bytes 1 (encode .info)]
          (State.boot (Vt.Vt.init 20 5) [("tmux.pane", "0"), ("description", "d")] [])
     s.fields == [("tmux.pane", "0"), ("description", "d")]) =
      true := by
  native_decide

/-- A booted session keeps only the record's own fields: a label an older linger saved is not
restored, and is never reported as a field of its own. -/
example :
    (let s := State.boot (Vt.Vt.init 20 5) [("pid", "1"), ("description", "d"), ("env", "x")] []
     s.fields == [("description", "d")] &&
        !(String.fromUTF8? (ByteArray.mk (infoText s).toArray) |>.getD "").contains "pid\t1") =
      true := by
  native_decide

/-! ### Agent observability fields

`info` carries what an agent needs to *see* the session: geometry + cursor
(for `capture`), `alt` (a full-screen app is live), and `outseq` (the change
cursor — "look again only when it moved"). Pinned against the record text so a
renamed or dropped key fails here, not in a consumer. -/

def infoTxt (s : State) : String := String.fromUTF8? (ByteArray.mk (infoText s).toArray) |>.getD ""

/-- Geometry and cursor are reported, current as of the reply. -/
example :
    (let (s, _) := run [.ptyOut "hi".toUTF8.toList]
     let txt := infoTxt s
     txt.contains "cols\t20" && txt.contains "rows\t5"
       && txt.contains "cursorx\t2"
       && txt.contains "cursory\t0") = true := by native_decide

/-- `alt` flips with the alt screen (1049h enters, 1049l leaves). -/
example :
    (let (sIn, _) := run [.ptyOut "\x1b[?1049h".toUTF8.toList]
     let (sOut, _) := run [.ptyOut "\x1b[?1049l".toUTF8.toList] sIn
     (infoTxt sIn).contains "alt\ttrue"
       && (infoTxt sOut).contains "alt\tfalse") = true := by native_decide

/-- `outseq` counts pty-output events — the agent's change cursor. -/
example :
    (let (s2, _) := run [.ptyOut "a".toUTF8.toList, .ptyOut "b".toUTF8.toList]
     (infoTxt s2).contains "outseq\t2") =
      true := by
  native_decide

/-! ### capture

`.screen` replies with the grid — never the ring — and marks the session seen.
The scenario forces the two apart: eight printed lines on a five-row screen
push three into scrollback, so a capture that painted `history` would show
eight lines and start at `line0`. -/

def eightLines : List UInt8 :=
  (String.intercalate "\r\n" ((List.range 8).map (fun i => s!"line{i}"))).toUTF8.toList

example :
    (let (s1, _) := run [.ptyOut eightLines]
     let (s2, effs) := run [.connected 9, .bytes 9 (encode .screen)] s1
      let sent :=
        (effs.filterMap
            (fun e =>
              match e with
              | .send 9 (.output bs) => some bs
              | _ => none)).flatten
      -- the reply is exactly the screen: five lines, the first being line3…
      sent == Render.screenText s1.vt && sent.count 0x0A == 5 &&
        ((String.fromUTF8? (ByteArray.mk sent.toArray)).getD "").startsWith "line3" &&
        effs.contains (.send 9 .done)
        -- …while the ring really holds more (non-vacuity: history shows 8)
        && (Render.history s2.vt).count 0x0A == 8
        -- a capture is a look: unread before, read after, nothing behind
        && unseen s1 &&
        !unseen s2 &&
        behind s2 == 0
        -- and the screen itself is untouched by being looked at
        && s2.vt.grid == s1.vt.grid &&
        s2.fields == s1.fields) =
      true := by
  native_decide

/-- `wait` parks until the child exits, then hears how it ended and the status a shell would
report; the last screen is checkpointed, not dropped. -/
example :
    (let (_, effs) := run [.connected 1, .bytes 1 (encode .wait),
                           .childExited (.exited 0)]
     effs.contains (.send 1 (.ended (.exited 0)))
       && effs.contains (.send 1 (.exited 0))
       && effs.contains .checkpoint
       && !effs.contains .dropCheckpoint
       && effs.contains .exit) = true := by native_decide

/-- A signal reads as 128 plus its number, and the ending says it was a signal. -/
example :
    (let (_, effs) := run [.connected 1, .bytes 1 (encode .wait), .childExited (.signaled 15)]
     effs.contains (.send 1 (.ended (.signaled 15))) && effs.contains (.send 1 (.exited 143))) =
      true := by
  native_decide

/-- A kill asks the program to end and nothing else, as a second one does, and its end, whenever it
comes, ends the session as the program's own does: the waiter hears how it ended before the closes,
and the session is discarded instead of saved. -/
example :
    (let (s, effs) :=
        run [.connected 1, .bytes 1 (encode .wait), .connected 2, .bytes 2 (encode .kill)]
     let again := run [.bytes 2 (encode .kill)] s
      let r := step again.1 (.stopped (.signaled 1))
      effs == [.stopProgram, .close 2] && again.2 == effs &&
        r.2 ==
          [.send 1 (.ended (.signaled 1)), .send 1 (.exited 129), .close 1, .close 2,
            .record (.ended (.signaled 1)), .dropCheckpoint, .exit]) =
      true := by
  native_decide

/-- A stop signal ends the session saved: the daemon hangs the program up, the waiter and the
attached client hear that SIGTERM stopped the daemon and no status, the record says so, and the
screen it found is saved, not dropped. A wait or an attach that comes once it ended hears the
same. -/
example :
    (let (s, _) :=
        run
          [.connected 1, .bytes 1 (encode .wait), .connected 2,
            .bytes 2 (encode (.attach .writable 80 24)), .connected 3]
     let r := step s (.signal 15)
      let late := run [.bytes 3 (encode .wait)] r.1
      r.2.head? == some .hangUp && !r.2.contains .stopProgram &&
        r.2.contains (.send 1 (.saved 15)) &&
        r.2.contains (.send 2 (.saved 15)) &&
        !r.2.any
            (fun e =>
              match e with
              | .send _ (.exited _) => true
              | _ => false) &&
        r.2.getLast? == some .exit &&
        r.2.contains (.record (.saved 15)) &&
        r.2.contains .checkpoint &&
        !r.2.contains .dropCheckpoint &&
        late.2 == [.send 3 (.saved 15)]) =
      true := by
  native_decide

/-- An unknown tag in a real frame is refused and changes nothing else. -/
example :
    (let refused := run [.connected 1, .bytes 1 (encode (.unknown 99 [1, 2, 3]))]
     let base := run [.connected 1]
     refused.2 == base.2 ++ [.send 1 (.err "unknown message".toUTF8.toList)] &&
       refused.1.clients.length == base.1.clients.length) = true := by
  native_decide

/-- A session turns no connection away for how many it holds: past as many waiters as a daemon
holds connections, a kill still asks the program to end. -/
example :
    (let waiters :=
        (List.range maxClients).flatMap fun id => [Input.connected id, .bytes id (encode .wait)]
     let (s, waited) := run waiters
      let (s', effs) := run [.connected maxClients, .bytes maxClients (encode .kill)] s
      waited.isEmpty && s'.clients.length == maxClients + 1 &&
        effs == [.stopProgram, .close maxClients]) =
      true := by
  native_decide

/-- Of the connections that only look a daemon keeps half of `maxClients`, those that attached
before those that wait, and lets the others go; one that attached to type and one that asked for
nothing yet it never lets go. -/
example :
    (let waits : List Peer := (List.range 40).map fun id => { id, waiting := true }
     let watch : Peer := { id := 40, attached := true, mode := .readOnly }
      let acts : List Peer := [{ id := 41, attached := true, waiting := true }, { id := 42 }]
      Peer.excess (waits ++ watch :: acts) == (List.range 40).drop 31 &&
        (Peer.excess (waits.take 32 ++ acts)).isEmpty) =
      true := by
  native_decide

/-- A repeated `.connected` under an open identifier leaves that connection's one record as it
was and asks nothing. -/
example :
    (let (s1, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24))]
     let (s2, effs) := run [.connected 1] s1
     s2.clients.length == 1 && (s2.client? 1).any (·.attached) && effs.isEmpty) = true := by
  native_decide

/-- A malformed frame (oversize length claim) gets the client dropped,
not buffered (the decoder bound at the session layer). -/
example :
    (let (s, effs) := run [.connected 1, .bytes 1 [0, 1, 0, 4, 0]]
     s.clients.isEmpty && effs.contains (.close 1)) =
      true := by
  native_decide

/-- Checkpoint cadence: dirty output + a late-enough tick ⇒ exactly one
checkpoint; a second immediate tick does nothing. -/
example :
    (let (s1, e1) := run [.ptyOut "x".toUTF8.toList, .tick 70000]
     let (_, e2) := step s1 (.tick 70001)
     e1.contains .checkpoint && e2.isEmpty) = true := by native_decide

/-- A checkpoint thirty seconds below the UInt64 boundary must not make the
next dirty tick eligible after only one millisecond. -/
example :
    (let (saved, initial) := run [.ptyOut [65], .tick 18446744073709521616]
     let last := saved.lastCkptMs
      let dirty := (step saved (.ptyOut [66])).1
      let (early, effs) := step dirty (.tick (last + 1))
      initial == [.checkpoint] && effs.isEmpty && early.dirty && early.lastCkptMs == last) =
      true := by
  native_decide

/-- At the exact cadence across the UInt64 boundary, save once and advance the
attempt clock without wrapping it into the past. -/
example :
    (let (saved, _) := run [.ptyOut [65], .tick 18446744073709521616]
     let last := saved.lastCkptMs
      let dirty := (step saved (.ptyOut [66])).1
      let (due, effs) := step dirty (.tick (last + ckptIntervalMs))
      effs == [.checkpoint] && !due.dirty && due.lastCkptMs > last &&
        due.lastCkptMs == last + ckptIntervalMs) =
      true := by
  native_decide

/-- A malformed final attacher still reaches the last-detach save point.
The decoder must be removed immediately, before runtime close feedback. -/
example :
    (let (s, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 20 5)), .ptyOut [65]]
     let (s, effs) := run [.bytes 1 [255, 255, 255, 255, 255]] s
     s.clients.isEmpty && effs == [.close 1, .checkpoint] &&
       (step s (.closed 1)).2.isEmpty) = true := by
  native_decide

/-- Attach after exit tells the client immediately. -/
example :
    (let (s1, _) := run [.childExited (.exited 3)]
     let (_, effs) := run [.connected 9, .bytes 9 (encode (.attach .writable 80 24))] s1
     effs.contains (.send 9 (.ended (.exited 3))) && effs.contains (.send 9 (.exited 3)))
      = true := by native_decide

/-! ### Watchers and the size owner

A watcher mirrors output, whatever its terminal's size, but never types or sizes the session; a
writable client types whatever its size, and of the writable clients whose terminals have a size,
the one active last, by attaching, typing or resizing, sizes the session. -/

/-- A watcher with a terminal of its own sees output but its keys go nowhere. -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .readOnly 100 30)),
            .bytes 1 (encode (.input [120])), .ptyOut [104, 105]]
     (!effs.any
            (fun e =>
              match e with
              | .writePty _ | .typePty .. => true
              | _ => false)) &&
        effs.any
          (fun e =>
            match e with
            | .send 1 (.output _) => true
            | _ => false)) =
      true := by
  native_decide

/-- The newest full attacher owns the size, and an older client's resize makes it the one active
last: its size is the pty's. -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 80 24)), .connected 2,
            .bytes 2 (encode (.attach .writable 100 30)), .bytes 1 (encode (.resize 120 40))]
     ptyResizes effs == [(80, 24), (100, 30), (120, 40)]) =
      true := by
  native_decide

/-- A same-size reattach preserves the scroll region and tab ruler the child set, which no
`SIGWINCH` at an unchanged winsize would make it re-emit. -/
example :
    (let dirty := "\x1b[2;4r\x1b[3g".toUTF8.toList  -- DECSTBM top=1 bot=3, clear all tabs
     let (s, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 20 5)),
                        .ptyOut dirty,
                        .connected 2, .bytes 2 (encode (.attach .writable 20 5))]
     s.vt.top == 1 && s.vt.bot == 3 && s.vt.tabs == Array.replicate 20 false) = true := by
  native_decide

/-- Non-vacuity: a genuine size change still resets the region (it is size-relative), so
what preserves it above is the size staying the same, not a dead resize. -/
example :
    (let dirty := "\x1b[2;4r".toUTF8.toList
     let (s, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 20 5)),
                        .ptyOut dirty,
                        .connected 2, .bytes 2 (encode (.attach .writable 40 10))]
     s.vt.top == 0 && s.vt.bot == 9) = true := by native_decide

/-- A watcher never owns the size, even as the newest attacher with a size of its own. -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 80 24)), .connected 2,
            .bytes 2 (encode (.attach .readOnly 100 30)), .bytes 2 (encode (.resize 5 5))]
     ptyResizes effs == [(80, 24)]) =
      true := by
  native_decide

/-- A writable client whose terminal has no size yet types: its keys reach the pty, and its 0×0
reaches no resize. -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 0 0)),
            .bytes 1 (encode (.input [120]))]
     effs.contains (.typePty 1 [120]) && ptyResizes effs == []) =
      true := by
  native_decide

/-- …it sizes the session once its terminal has a size, and a size that drops back to 0 in
either dimension reaches no resize, while its keys still reach the pty. -/
example :
    (let (s, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 0 0)),
            .bytes 1 (encode (.resize 100 30)), .bytes 1 (encode (.resize 0 0)),
            .bytes 1 (encode (.resize 0 24)), .bytes 1 (encode (.input [121]))]
     ptyResizes effs == [(100, 30)] && s.vt.cols == 100 && effs.contains (.typePty 1 [121])) =
      true := by
  native_decide

/-- Once the newest writable client has no size, the older one's resize applies again. -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 80 24)), .connected 2,
            .bytes 2 (encode (.attach .writable 100 30)), .bytes 2 (encode (.resize 0 0)),
            .bytes 1 (encode (.resize 90 25))]
     ptyResizes effs == [(80, 24), (100, 30), (90, 25)]) =
      true := by
  native_decide

/-! ### control resize

`linger resize` from a non-attached connection: applies to a detached
session, is refused — loudly — while an attached client sizes it, and leaves the
emulator alone at an unchanged size. -/

/-- Every resize path sends the model's effective dimensions, even when a wire
dimension exceeds both the emulator cap and the kernel's winsize field. -/
example :
    ([[Input.connected 1, .bytes 1 (encode (.attach .writable 65536 5))],
            [.connected 1, .bytes 1 (encode (.resize 65536 5))],
            [.connected 1, .bytes 1 (encode (.attach .writable 20 5)),
              .bytes 1 (encode (.resize 65536 5))]].all
        fun evs =>
        let (s, effs) := run evs
        s.vt.colCount == Terminal.Vt.clampDim 65536 &&
          (effs.filterMap fun
                | .resizePty c r => some (c.toNat, r.toNat)
                | _ => none).getLast? ==
            some (s.vt.colCount, s.vt.rowCount)) =
      true := by
  native_decide

/-- An attached resize with no effective change preserves the child's scroll
region and tab ruler too, including a repeated oversized request. -/
example :
    ([20, 65536].all fun width =>
        let (s, _) :=
          run
            [.connected 1, .bytes 1 (encode (.attach .writable width 5)),
              .ptyOut "\x1b[2;4r\x1b[3g".toUTF8.toList, .bytes 1 (encode (.resize width 5))]
        s.vt.top == 1 && s.vt.bot == 3 && s.vt.tabs == Array.replicate s.vt.colCount false) =
      true := by
  native_decide

/-- A geometry-only change also reaches the periodic save point. -/
example :
    (let (s, _) := run [.connected 1, .bytes 1 (encode (.resize 40 10))]
     (step s (.tick ckptIntervalMs)).2.contains .checkpoint) = true := by
  native_decide

/-- Detached session: the control resize applies (one resizePty, then done)
and the emulator follows. -/
example :
    (let (s, effs) := run [.connected 1, .bytes 1 (encode (.resize 100 30))]
     ptyResizes effs == [(100, 30)] && s.vt.cols == 100 && s.vt.rows == 30
       && effs.contains (.send 1 .done)) = true := by native_decide

/-- While an attached client sizes the session, the control resize is refused with an `.err`,
no `resizePty` is emitted beyond the attach's own, and the emulator keeps the
attached client's size. -/
example :
    (let (s, effs) := run [
        .connected 1, .bytes 1 (encode (.attach .writable 80 24)),
        .connected 2, .bytes 2 (encode (.resize 100 30))]
     ptyResizes effs == [(80, 24)] && s.vt.cols == 80 && s.vt.rows == 24
       && effs.any (fun e => match e with
            | .send 2 (.err _) => true | _ => false)) = true := by native_decide

/-- …and once the owner leaves, the same request applies: attachment is the
fact that decides, not history. -/
example :
    (let (s, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 80 24)), .closed 1, .connected 2,
            .bytes 2 (encode (.resize 100 30))]
     ptyResizes effs == [(80, 24), (100, 30)] && s.vt.cols == 100) =
      true := by
  native_decide

/-- As the connection whose record owns the size leaves, the pty takes the size of the record that
owns it among those left (`Size.heir`): the one active last, not the first. -/
example :
    (let (s, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 100 30)), .connected 2,
            .bytes 2 (encode (.attach .writable 120 40)), .connected 3,
            .bytes 3 (encode (.attach .writable 80 24)), .closed 3]
     ptyResizes effs == [(100, 30), (120, 40), (80, 24), (120, 40)] && s.vt.cols == 120 &&
       s.vt.rows == 40) =
      true := by
  native_decide

/-- …and so do bytes its framer cannot read; a connection whose record owns no size leaves the
size alone as it leaves, and so does any once the session ended. -/
example :
    (let (s, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 100 30)), .connected 2,
            .bytes 2 (encode (.attach .writable 120 40)), .connected 3,
            .bytes 3 (encode (.attach .writable 80 24)), .closed 1, .malformed 3]
     let (ended, endedEffs) :=
       run
         [.connected 1, .bytes 1 (encode (.attach .writable 100 30)), .connected 2,
           .bytes 2 (encode (.attach .writable 120 40)), .childExited (.exited 0), .closed 2]
     ptyResizes effs == [(100, 30), (120, 40), (80, 24), (120, 40)] && s.vt.cols == 120 &&
       ptyResizes endedEffs == [(100, 30), (120, 40)] && ended.vt.cols == 120) =
      true := by
  native_decide

/-- A same-size control resize is a `.done` no-op that keeps the child's scroll region and tab
ruler and resizes no pty. -/
example :
    (let dirty := "\x1b[2;4r\x1b[3g".toUTF8.toList  -- DECSTBM 2..4, clear all tabs
     let (s, effs) := run [.ptyOut dirty,
                                 .connected 5, .bytes 5 (encode (.resize 20 5))]
     s.vt.top == 1 && s.vt.bot == 3 && s.vt.tabs == Array.replicate 20 false
       && !effs.any (fun e => match e with
            | .resizePty _ _ => true | _ => false)
       && effs.contains (.send 5 .done)) = true := by native_decide

/-- A zero dimension is never a size. -/
example :
    (let (s, effs) := run [.connected 1, .bytes 1 (encode (.resize 0 30))]
     s.vt.cols == 20 &&
        effs.any
          (fun e =>
            match e with
            | .send 1 (.err _) => true
            | _ => false)) =
      true := by
  native_decide

/-- `info` reports the attached-client count (the `ls` row's `+N` marker,
as data). -/
example :
    (let (_, effs) :=
        run
          [.connected 1, .bytes 1 (encode (.attach .writable 80 24)), .connected 2,
            .bytes 2 (encode .info)]
     effs.any
        (fun e =>
          match e with
          | .send 2 (.infoReply bs) =>
            let txt := (String.fromUTF8? (ByteArray.mk bs.toArray)).getD ""
            txt.contains "clients\t1"
          | _ => false)) =
      true := by
  native_decide

/-! ### Listing integrity — the forged listing record

The forged-record attack, as a fixture. `infoText` frames
records as `k` TAB `v` LF, `.describe` applies no filter and `linger describe` passes the
text through — so a description carrying a newline and a tab would forge an **extra
record**, including a `status`/`state` pair that `linger ls` would then display as the
session's state, if `infoText` let the framing bytes through.

`infoText_records` proves it cannot happen. -/

def forged : State := { s0 with fields := [("description", "a\nstatus\tlive")] }

/-- The injected controls are replaced by U+FFFD, not dropped. -/
example : (infoText forged).any (· == 0xEF) = true := by native_decide

/-- **Boot caps restored fields at `maxFields`**, at the door: `.describe` enforces the cap,
and a forged checkpoint's 70-field list cannot boot past it. -/
example :
    (State.boot (Vt.Vt.init 20 5) ((List.range 70).map (fun i => (s!"tmux.{i}", "v")))
          []).fields.length ==
      maxFields := by
  native_decide

/-- Focus reports: a program that enabled focus reporting hears `CSI I` when the first client
that can type attaches, here one whose terminal has no size yet, nothing from a watcher or a
second typist, and `CSI O` when the last typist leaves. -/
example :
    (let focusOn := [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x34, 0x68]
     let (s1, _) := run [.ptyOut focusOn, .connected 1, .connected 2, .connected 3]
      let (s2, watch) := run [.bytes 1 (encode (.attach .readOnly 80 24))] s1
      let (s3, first) := run [.bytes 2 (encode (.attach .writable 0 0))] s2
      let (s4, second) := run [.bytes 3 (encode (.attach .writable 80 24))] s3
      let (s5, leaveOne) := step s4 (.closed 2)
      let (s6, leaveLast) := step s5 (.closed 3)
      let (_, leaveWatcher) := step s6 (.closed 1)
      let reports := fun (effs : List (Effect Plan)) =>
        effs.filter fun e => e == .writePty (focusReport true) || e == .writePty (focusReport false)
      reports watch == [] && reports first == [.writePty [0x1B, 0x5B, 0x49]] &&
        reports second == [] &&
        reports leaveOne == [] &&
        reports leaveLast == [.writePty [0x1B, 0x5B, 0x4F]] &&
        reports leaveWatcher == []) =
      true := by
  native_decide

/-- A program that did not enable focus reporting hears no focus report. -/
example :
    (let (_, effs) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24)), .closed 1]
     !effs.any fun e => e == .writePty (focusReport true) || e == .writePty (focusReport false)) =
      true := by
  native_decide

/-- Work follows events: unsaved changes get the tick that saves them, and a session with none
needs no tick at all; output sets no other. -/
example :
    (let (quiet, _) := run []
     let (wrote, _) := run [.ptyOut "x".toUTF8.toList]
      let (saved, _) := run [.ptyOut "x".toUTF8.toList, .tick 70000]
      let (busy, _) := step saved (.ptyOut "y".toUTF8.toList)
      quiet.nextTick == none && wrote.nextTick == some ckptIntervalMs && saved.nextTick == none &&
        busy.nextTick == some (70000 + ckptIntervalMs)) =
      true := by
  native_decide

/-- A notification: `ESC ] 9 ; text BEL`. -/
def osc9 (text : String) : List UInt8 := [0x1B, 0x5D, 0x39, 0x3B] ++ text.toUTF8.toList ++ [0x07]

/-- A bell with nobody attached asks, and so does later output until someone looks; `info`
reports the ask, and a notification's text, which an attach clears with it. A bell while a client
is attached is seen as it rings and asks nothing, nor does a notification then. -/
example :
    (let (rang, _) := run [.ptyOut [0x61, 0x07]]
     let (later, _) := step rang (.ptyOut "more".toUTF8.toList)
      let (posted, _) := step later (.ptyOut (osc9 "edit src/Foo.lean?"))
      let (looked, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24))] posted
      let (seen, _) := run [.ptyOut [0x07], .ptyOut (osc9 "seen")] looked
      (infoFields rang).contains ("asks", "true") && rang.seen.asks && later.seen.asks &&
        (infoFields posted).contains ("notice", "edit src/Foo.lean?") &&
        (infoFields looked).contains ("asks", "false") &&
        !looked.seen.asks &&
        !(infoFields looked).any (·.1 == "notice") &&
        !seen.seen.asks &&
        !(infoFields seen).any (·.1 == "notice")) =
      true := by
  native_decide

/-- A capture is a look: it clears an ask and its text, as an attach does. -/
example :
    (let (posted, _) := run [.ptyOut (osc9 "done")]
      let (captured, _) := run [.connected 9, .bytes 9 (encode .screen)] posted
      posted.seen.asks && (infoFields posted).contains ("notice", "done") && !captured.seen.asks &&
        !(infoFields captured).any (·.1 == "notice")) =
      true := by
  native_decide

/-- The title's terminating BEL, a ConEmu progress report and plain output ask nothing. -/
example :
    (let (titled, _) := run [.ptyOut ([0x1B, 0x5D, 0x32, 0x3B, 0x74, 0x07] ++ "x".toUTF8.toList)]
      let (progress, _) := run [.ptyOut (osc9 "4;1;50")]
      !titled.seen.asks && !progress.seen.asks && !titled.seen.unseen &&
        !(infoFields progress).any (·.1 == "notice")) =
      true := by
  native_decide

/-- A program's declared progress is the state its last report set, as `info` reports it,
whatever ticks happen meanwhile, until a report removes it, and output alone declares nothing. -/
example :
    (let (wrote, _) := run [.ptyOut "x".toUTF8.toList, .tick 70000]
     let (busy, _) := run [.ptyOut (osc9 "4;3;"), .tick 70000, .tick 900000]
      let (done, _) := step busy (.ptyOut (osc9 "4;0;"))
      let (normal, _) := run [.ptyOut (osc9 "4;1;50")]
      let (failed, _) := run [.ptyOut (osc9 "4;2")]
      let (paused, _) := run [.ptyOut (osc9 "4;4;10")]
      wrote.seen.progress == none && (infoFields wrote).contains ("progress", "none") &&
        busy.seen.progress == some .indeterminate &&
        (infoFields busy).contains ("progress", "indeterminate") &&
        done.seen.progress == none &&
        (infoFields done).contains ("progress", "none") &&
        normal.seen.progress == some .normal &&
        failed.seen.progress == some .error &&
        (infoFields failed).contains ("progress", "error") &&
        paused.seen.progress == some .paused &&
        (infoFields paused).contains ("progress", "paused")) =
      true := by
  native_decide

/-- Lines that enter the history with nobody attached are unseen until a look; a line rewritten
in place, a title and anything on the alternate screen add none. -/
example :
    (let (scrolled, _) := run [.ptyOut ((List.range 30).flatMap fun _ => "x\r\n".toUTF8.toList)]
     let (looked, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24))] scrolled
      let (spun, _) :=
        run
          [.ptyOut
              ((List.range 30).flatMap fun _ =>
                "\rtick".toUTF8.toList ++ [0x1B, 0x5D, 0x30, 0x3B, 0x73, 0x07])]
      let (alt, _) :=
        run
          [.ptyOut
              ([0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x34, 0x39, 0x68] ++
                (List.range 30).flatMap fun _ => "x\r\n".toUTF8.toList)]
      scrolled.seen.unseen && (infoFields scrolled).contains ("unseen", "true") &&
        !looked.seen.unseen &&
        !spun.seen.unseen &&
        !alt.seen.unseen) =
      true := by
  native_decide

/-- What a daemon publishes to its name's end record carries the ask, and reads back. An ask its
daemon dated reads back with its start, however many bytes the start takes, and an undated one is
a version 3 record, which a reader from before dated asks reads. -/
example :
    (Record.published
            (Record.encode
              (.running (some ⟨some .error, true, false, true, some 98765432101234⟩))) ==
          some ⟨some .error, true, false, true, some 98765432101234⟩ &&
        Record.encode (.running (some ⟨none, false, false, true, none⟩)) ==
          [0x4C, 0x4E, 0x47, 0x45, 3, 0, 4]) =
      true := by
  native_decide

/-- What a daemon publishes to its name's end record carries the ask, and reads back. -/
example :
    (let (rang, _) := run [.ptyOut [0x07]]
     Record.published (Record.encode (.running (some rang.seen))) ==
        some ⟨none, false, false, true, none⟩) =
      true := by
  native_decide

/-- A shell's mark: `ESC ] 133 ;`, the mark, and BEL. -/
def mark (text : String) : List UInt8 :=
  [0x1B, 0x5D, 0x31, 0x33, 0x33, 0x3B] ++ text.toUTF8.toList ++ [0x07]

/-- Whether `info` reports no ending. -/
def untold (s : State) : Bool :=
  !(infoFields s).any fun kv => kv.1 == "lastcmd" || kv.1 == "lastexit"

/-- A `D` after a `C` with nobody attached is a command's ending, told in `info` with the command
line its `C` gave and the status its `D` gave, across chunks, and a `D` after it, with no `C` since,
tells nothing; the session's status is unchanged, no command running and no line in the history,
which a summary that reads the end record sees too; an attach clears the ending, and an ending while
a client is attached is seen as it arrives. -/
example :
    (let (ended, _) :=
        run
          [.ptyOut (mark "A;click_events=1" ++ mark "B" ++ mark "C;cmdline_url=make%20test"),
            .ptyOut ("out".toUTF8.toList ++ mark "D;2" ++ mark "D;5" ++ mark "A")]
      let (looked, _) := run [.connected 1, .bytes 1 (encode (.attach .writable 80 24))] ended
      let (seen, _) := run [.ptyOut (mark "C;cmdline_url=ls" ++ mark "D;1")] looked
      (infoFields ended).contains ("lastcmd", "make test") &&
        (infoFields ended).contains ("lastexit", "2") &&
        ended.seen == ⟨none, false, false, false, none⟩ &&
        Record.published (Record.encode (.running (some ended.seen))) == some ended.seen &&
        untold looked &&
        untold seen) =
      true := by
  native_decide

/-- A capture is a look: it clears an ending. A later `C` replaces an ending nobody saw, and a `D`
after an `A`, with no `C` since, is no ending. -/
example :
    (let (ended, _) := run [.ptyOut (mark "C;cmdline=make\\ check" ++ mark "D;1")]
      let (captured, _) := run [.connected 9, .bytes 9 (encode .screen)] ended
      let (replaced, _) := step ended (.ptyOut (mark "C;cmdline_url=sleep%201"))
      let (prompted, _) := run [.ptyOut (mark "A"), .ptyOut (mark "D;0")] replaced
      (infoFields ended).contains ("lastcmd", "make check") &&
        (infoFields ended).contains ("lastexit", "1") &&
        untold captured &&
        untold replaced &&
        untold prompted) =
      true := by
  native_decide

/-- A `D` with no status reports the command line alone, a `C` with no command line the status
alone, and a command line linger read only in part ends with `…`; output with no marks tells
nothing. -/
example :
    (let (silent, _) := run [.ptyOut (mark "C;cmdline_url=true" ++ mark "D")]
      let (unnamed, _) := run [.ptyOut (mark "C" ++ mark "D;3")]
      let (cut, _) := run [.ptyOut (mark "C;cmdline_url=make%2" ++ mark "D;4")]
      let (plain, _) := run [.ptyOut "$ make\r\nok\r\n".toUTF8.toList]
      (infoFields silent).contains ("lastcmd", "true") &&
        !(infoFields silent).any (·.1 == "lastexit") &&
        (infoFields unnamed).contains ("lastexit", "3") &&
        !(infoFields unnamed).any (·.1 == "lastcmd") &&
        (infoFields cut).contains ("lastcmd", "make…") &&
        untold plain) =
      true := by
  native_decide

/-- A key event of the character `c`, with no modifiers. -/
def keyOf (c : Char) : Wire.Key := .event (.key (.char c) {})

/-- A mouse motion with no button held, in the top left cell. -/
def motion : Wire.Key :=
  .event (.mouse { action := .motion, button := .none, column := 0, row := 0 })

/-- An attached writer whose terminal is 100 by 30, the connection 1. -/
def typer : Peer := { id := 1, attached := true, cols := 100, rows := 30, seq := 1 }

/-- The records of `typer` and of an attached writer whose terminal is 80 by 24, active last, so
that it owns the session's size. -/
def typers : List Peer := [typer, { id := 2, attached := true, cols := 80, rows := 24, seq := 2 }]

/-- What the session owes at a `keys` message from `typer`, among `typers`, at a terminal 80 by 24
that holds the modes `modes`: what it writes the program (`Hears.msgs`), the sizes it owes the pty
(`Size.owed`) and whether it makes the connection the one active last (`Size.freshens`). -/
def decides (keys : List Wire.Key) (modes : Vt.Modes := {}) :
    List (List UInt8) × List (Nat × Nat) × Bool :=
  (Hears.msgs modes (80, 24) true (Rights.of typer) "" [.keys keys],
    Size.owed modes (fun id => typers.find? (·.id == id)) typers (80, 24) (.msg 1 (.keys keys)),
    Size.freshens modes typers typer (80, 24) (.keys keys))

/-- The reviewer's pairs of `keys` messages, alike blind (`Wire.Msg.blind`) yet one writing the
program and taking the session's size and the other doing neither: `a` and an empty paste, Ctrl-A's
control, which no key types, and `a`, a paste of `abc` and an empty one, and a motion no tracking
reports and `a`. `Typed` does not relate them (`Typed.acts`). -/
example :
    ([([keyOf 'a'], [.event (.paste "")]), ([keyOf '\x01'], [keyOf 'a']),
            ([.event (.paste "abc")], [.event (.paste "")]), ([motion], [keyOf 'a'])].all
        fun (k, k') =>
        (Msg.keys k).blind == (Msg.keys k').blind &&
          [decides k, decides k'].contains ([], [], false) &&
          (decides k).1 != (decides k').1 &&
          (decides k).2 != (decides k').2 &&
          Typed.acts {} (80, 24) "" (.keys k) != Typed.acts {} (80, 24) "" (.keys k')) =
      true := by
  native_decide

/-- The pair the reviewer named first, `a` and an empty paste, tells apart exactly: `a` writes its
byte, takes the size of `typer`'s terminal and makes it the one active last, and the paste does none
of it; at a terminal in bracketed paste the paste writes its markers, and the two decide alike. -/
example :
    (decides [keyOf 'a'] == ([[0x61]], [(100, 30)], true) &&
        decides [.event (.paste "")] == ([], [], false) &&
        Typed.acts { bracketedPaste := true } (80, 24) "" (.keys [keyOf 'a']) ==
          Typed.acts { bracketedPaste := true } (80, 24) "" (.keys [.event (.paste "")])) =
      true := by
  native_decide

/-- A pair that differs only in holding a piece: a piece of a paste and a motion no tracking
reports write the program nothing, but the piece takes the session's size and the motion does not
(`Size.takes`), the second of what `Typed.acts` tells. -/
example :
    (decides [.piece "x"] == ([], [(100, 30)], true) && decides [motion] == ([], [], false) &&
        Typed.acts {} (80, 24) "" (.keys [.piece "x"]) == (false, true) &&
        Typed.acts {} (80, 24) "" (.keys [motion]) == (false, false)) =
      true := by
  native_decide

/-- `stops_exactly`'s hypotheses can be met together, by a group that is not empty: the program 1
and its job 2 are the members of the group 1, which a signal to the group reaches, and SIGKILL
has ended each process it reached once the hang bound has passed. -/
example :
    Signal.Ends (fun signal ms _ => signal == 9 && decide (Os.hangMs ≤ ms)) ∧
      Os.Signal.Group (fun pgid pid => pgid == 1 && (pid == 1 || pid == 2))
        (fun pgid pid => pgid == 1 && (pid == 1 || pid == 2)) ∧
      [1, 2].all ((fun pgid pid => pgid == 1 && (pid == 1 || pid == 2)) 1) = true :=
  ⟨fun _ _ grace => by simp [grace], fun _ _ reached => reached, rfl⟩

end Linger.Session.Tests
