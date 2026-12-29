module

public import Verify.Harness
public import Linger.App.Suites.Serve

import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Peer
import Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Serve
import Linger.App.WorldCode.Remote
import Linger.App.WorldCode.Serve
import Linger.Display.CoreSpec
import Linger.Session.CoreCode.Checkpoint
import Linger.Session.CoreCode.Wire
import Linger.Session.Suites.Crash
import Linger.Session.WorldCode.Client
import Linger.Session.WorldCode.Daemon.Loop
import Linger.Target.Suites.Remote
import Os.WorldCode
import Terminal.CoreCode.Vt
import ExactJSON.Solution.Read

public section

/-! # `linger serve-table`: a session's screen served to a pane as serve-table 2

A pane runs `linger serve-table NAME` as a child with its three streams on pipes, in the suite's
namespace, and speaks serve-table 2 to it, one JSON-RPC 2.0 object a line. The first line is the
hello, which names the protocol and its version. Then the frames, `screen/changed`, applied
to the grid the pane holds by the protocol's rule, rebuild the screen `capture` prints, row for row,
with its pens and colours, its wide characters and marks, and the cursor and the title its program
set. The pane's `ui/input` types its text's UTF-8 into the session and its `ui/resize` sizes it, as
`stty size` reads it, a size outside 1 to 1000 refused; a read-only table refuses both with -32001,
`read-only: input refused`, and the session receives nothing; and a line that is no request gets
JSON-RPC 2.0's own error, a notification nothing. Through the session's resizes, its rows and its
columns shrunk and grown, the history the pane holds once it applied each frame is the one
`capture --history` prints, row for row. A table outlives its session's worker, killed under it:
what the pane types next reaches the program, its frames show what the program prints then, and the
history the pane holds is still the one `capture --history` prints. A table whose mirror gives its
session up while the table's own connection goes on ends, saying that the connection is lost, as
`attach` does; and one whose session ends while its mirror has no connection, or has one that a
worker which says nothing more holds, ends as the session did. A pane that comes late gets the
latest screen in
one frame, not what led to it. When the session ends, the last frame shows its last screen, output
that comes with the ending included, never an older screen a checkpoint holds, and the command
exits as `attach` does of that ending, at once however long the disk holds up the session's final
screen, as it does when the session's daemon closes the table's
connection before it lets the table in, as an ending one does; the table watches the session only
once its daemon let the table in, so that a session that ends before was seen by no watch of the
table's, and a detach from elsewhere ends the command as it ends `attach`; when the pane's standard
input ends first, the table lets the session go, which runs on, and the command exits 0, as
`serve` does. A saved session resumes, or shows its screen to a read-only table and
stays saved, an ended one shows its final screen, and a `name@host` session is served through its
host's `serve`, a fake host's transport. While as many read-only attaches watch a session as its
daemon keeps, a table that types opens, and a read-only one is refused with the reason. Through
`linger serve`, `session/table` refuses params it does not take, refuses a target as
`session/attach` does, and, read-only, refuses `session/input` and `session/resize` as a read-only
`session/attach` does. In every pane the k-th frame carries k and a control's answer the number of
the last frame written before it, each control answered once; every frame is one serve-table 2
admits; and every line is one JSON-RPC 2.0 object, in canonical text. -/

namespace Linger.App.Suites.Table

open Verify.Harness
open Linger.App.Suites.Serve (Peer request at? textAt? errorOf answerOf resultSaid named)
open Linger.App.Serve.Table

/-- Start `linger serve-table` with `args`, in the suite's namespace with the variables `extra`
sets, as the serve suite's peer, kept in `panes` for the last checks. -/
def Pane.start (panes : IO.Ref (List Peer)) (e : Env) (args : Array String)
    (extra : Array (String × Option String) := #[]) : IO Peer := do
  let p ← Peer.start e (#["serve-table"] ++ args) extra
  panes.modify (· ++ [p])
  return p

/-- The lines a pane was written so far, each read as any JSON text, as ExactJSON reads it. -/
def values (p : Peer) : IO (List (Option ExactJSON.Value)) := do
  return (← p.lines.get).toList.map fun line =>
      ((ExactJSON.Value.reader Linger.Display.Listing.depth).run line.toUTF8).toOption

/-- Whether a message is serve-table 2's frame, `screen/changed`. -/
def isFrame (message : ExactJSON.Value) : Bool :=
  Linger.App.Serve.member? "method" message == some (.string "screen/changed")

/-- The frames a pane was written so far, in order, each as serve-table 2 admits it, or none for
one it does not admit. -/
def frames (p : Peer) : IO (List (Option Frame)) := do
  return (← values p).filterMap fun
      | some message =>
        if isFrame message then some ((Linger.App.Serve.member? "params" message).bind Frame.read?)
        else none
      | none => none

/-- The grid a pane holds once it applied each frame it was written, by serve-table 2's rule
(`Grid.apply`): none before the first frame, or once a frame is none the protocol admits. -/
def held (p : Peer) : IO (Option Grid) := do
  let written ← frames p
  if written.any (·.isNone) then
    return none
  return (written.filterMap id).foldl (fun grid f => some (Grid.apply grid f)) none

/-- A row of a grid as `capture` prints it: its cells' scalars, in order, the trailing blanks
dropped, and a line feed. -/
def rowText (spans : List Span) : String :=
  String.ofList (((cellsOf spans).flatMap (·.scalars)).reverse.dropWhile (· == ' ')).reverse ++ "\n"

/-- A grid's rows as `capture` prints a screen, top first. -/
def gridText (g : Grid) : String := String.join (g.lines.map rowText)

/-- The text the pane's grid shows, empty before its first frame. -/
def shown (p : Peer) : IO String := do
  return ((← held p).map gridText).getD ""

/-- The history a pane holds once it applied each frame it was written, by serve-table 2's rule
(`Edit.apply`): each row's runs, oldest first, or none for a row it holds a gap for. -/
def heldHistory (p : Peer) : IO (List (Option (List Span))) := do
  return ((← frames p).filterMap id).foldl (fun copy f => Edit.apply copy f.passed.history) []

/-- Wait, under the hang guard, for the pane's grid to show `text`. -/
def awaitShown (p : Peer) (text : String) : IO Bool :=
  await s!"the pane's frames to show {text}" (return has (← shown p) text)

/-- Wait, under the hang guard, for the pane's output to end, so that its lines are every line
serve-table wrote. -/
def awaitEnded (p : Peer) : IO Bool := await "the pane's output to end" p.ended.get

/-- Wait, under the hang guard, for the pane's grid to be the screen `capture` prints of `name`. -/
def awaitCapture (e : Env) (p : Peer) (name : String) : IO Bool :=
  await s!"the pane's frames to rebuild the capture of {name}" do
    return (← shown p) == (← e.out #["capture", name]) && (← held p).isSome

/-- The params of a `ui/input` of `text`. -/
def typing (text : String) : Json := .obj [("bytes", .str text)]

/-- The params of a `ui/resize` to `rows` by `cols`. -/
def sizing (rows cols : Int) : Json := .obj [("rows", .int rows), ("cols", .int cols)]

/-- Whether a message answers with the number of a frame, `{"version": N}`, and nothing else. -/
def numbers (message : Option Json) : Bool :=
  match message.bind (at? · ["result"]) with
  | some (.obj [("version", .int _)]) => true
  | _ => false

/-- The error a message carries, in canonical text. -/
def errorText (message : Option Json) : Option String :=
  (message.bind (at? · ["error"])).map Json.render

/-- serve-table 2's read-only refusal, -32001, in canonical text. -/
def refusal : String := ExactJSON.Value.render Linger.App.Serve.readOnlyRefused.value

/-- Why an invalid params error says its params do not read, its `data`. -/
def whyOf (message : Option Json) : Option String := message.bind (textAt? · ["error", "data"])

/-- The error serve-table gives a control of `method` whose params, the JSON text `params`, do not
read as its peer reads a control, in canonical text: `Peer.callError` of why
`Peer.Control.reader` refuses them, and nothing when it reads them. -/
def unread (method params : String) : Option String := do
  let value ← ((ExactJSON.Value.reader 8).run params.toUTF8).toOption
  match Linger.App.Serve.Table.Peer.Control.reader.fromValue? (.tableOf [(method, value)]) with
  | .error why =>
    some (ExactJSON.Value.render (Linger.App.Serve.Table.Peer.callError method value why).value)
  | .ok _ =>
    none

/-- `serve`'s refusal of a size outside 1 to 1000, in canonical text. -/
def sizeRefusal : String :=
  ExactJSON.Value.render (ExactJSON.RPC.invalidParams Linger.App.Serve.sizeRange).value

/-- What a pane's command wrote on its standard error, once it ended, read under the hang guard. -/
def errors (p : Peer) : IO String := do
  let reading ← IO.asTask p.child.stderr.readToEnd .dedicated
  let _ ← await "serve-table's standard error to end" (IO.hasFinished reading)
  if ← IO.hasFinished reading then
    if let .ok text := reading.get then
      return text
  return ""

/-- Start a session `name` running `/bin/sh -c script`, and wait for its capture to show
`marker`. -/
private def started (e : Env) (name script marker : String) : IO Bool := do
  let (rc, _, _) ← e.cli #["start", name, "/bin/sh", "-c", script]
  return rc == 0 && (← e.awaitCapture name marker)

/-- The hello is the first line, serve-table 2's own; a line that is no JSON text gets -32700 and
one that is no request -32600, each with id null, a method serve-table 2 does not have -32601 by
its id, and a notification nothing. -/
private def helloChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let ready ← started e "greeted" "printf 'greeted-ready'; read a" "greeted-ready"
  let p ← Pane.start panes e #["greeted"]
  try
    let first ← await "serve-table's first line" (return !(← p.lines.get).isEmpty)
    let line := (← p.lines.get)[0]?.getD ""
    expect (ready && first && line == ExactJSON.Value.render hello)
        s!"the first line serve-table writes is serve-table 2's hello: its protocol and its version 2 ({line})"
    let _ ← awaitShown p "greeted-ready"
    p.say "not json"
    p.say "[1, 2]"
    p.say (request 9 "ui/zoom" (.obj []))
    p.say "{\"jsonrpc\":\"2.0\",\"method\":\"ui/input\",\"params\":{\"bytes\":\"leaked\\r\"}}"
    p.say (request 10 "ui/resize" (sizing 0 80))
    let last ← p.answer 10
    let answers :=
      (← p.lines.get).toList.filterMap fun line =>
        (Json.parse line).toOption.filter fun message => (at? message ["id"]).isSome
    let codes := answers.map fun message => (textAt? message ["id"], errorOf (some message))
    let quiet := !has (← e.out #["capture", "greeted"]) "leaked"
    expect
        (last.isSome && quiet &&
          codes ==
            [(none, some "-32700"), (none, some "-32600"), (some "9", some "-32601"),
              (some "10", some "-32602")])
        s!"a line that is no JSON text gets -32700 and one that is no request -32600, with id null, a method serve-table 2 lacks -32601 and a size outside 1 to 1000 -32602 by their ids, and a notification nothing ({codes}, {quiet})"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- The frames rebuild the screen `capture` prints, with each cell's pen, a wide character's two
columns and a mark in its base's cell, and the cursor and the title the program set. -/
private def penChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let script :=
    "printf '\\033]2;tbl-title\\007\\033[1;31mbold\\033[0m \\033[38;2;10;20;30mrgb\\033[0m " ++
      "\\033[4;45munder\\033[0m 日本 e\\314\\201!\\n'; printf '\\033[3;9H'; read a"
  let ready ← started e "pens" script "under"
  let p ← Pane.start panes e #["pens"]
  try
    let rebuilt ← awaitCapture e p "pens"
    expect (ready && rebuilt)
        s!"the frames rebuild the screen capture prints, row for row ({(← shown p).length} characters)"
    let g ← held p
    let cells :=
      ((g.map (·.lines)).getD []).headD [] |>.flatMap fun span => span.cells.map (span.pen, ·)
    let pen (i : Nat) : Option Pen := (cells[i]?).map (·.1)
    let cell (i : Nat) : Option Cell := (cells[i]?).map (·.2)
    expect
        (pen 0 == some ({ fg := .index 1, bg := .own, attrs := 1 } : Pen) &&
          pen 4 == some ({ fg := .own, bg := .own, attrs := 0 } : Pen) &&
          pen 5 == some ({ fg := .rgb 10 20 30, bg := .own, attrs := 0 } : Pen) &&
          pen 9 == some ({ fg := .own, bg := .index 5, attrs := 8 } : Pen))
        s!"each cell carries its pen: bold red, a 24-bit colour, underline on a palette background and the pane's own colours ({repr (pen 0)})"
    expect
        (cell 15 == some ({ width := 2, scalars := ['日'] } : Cell) &&
          cell 16 == some ({ width := 0, scalars := [] } : Cell) &&
          cell 17 == some ({ width := 2, scalars := ['本'] } : Cell) &&
          cell 20 == some ({ width := 1, scalars := ['e', Char.ofNat 0x301] } : Cell))
        s!"a wide character covers two cells, its right half holding no scalar, and a mark follows its base in one cell ({repr (cell 15)}, {repr (cell 20)})"
    let cursor := g.map (·.cursor)
    let expected : Linger.App.Serve.Cursor := { x := 8, y := 2, visible := true }
    expect (cursor == some expected && (g.map (·.title)) == some "tbl-title")
        s!"the frame's cursor and title are those the program set ({(g.map (·.title))})"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- `ui/input` types its text's UTF-8 into the session and `ui/resize` sizes it, as `stty size`
reads it, the frames taking its size; each is answered by its id with a frame's number. -/
private def controlChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let script :=
    "printf 'typed-ready'; while read line; do printf 'got:%s\\n' \"$line\"; stty size; done"
  let ready ← started e "typed" script "typed-ready"
  let p ← Pane.start panes e #["typed"]
  try
    let _ ← awaitShown p "typed-ready"
    p.say (request 7 "ui/input" (typing "hello-tablé-日本\r"))
    let answered ← p.answer 7
    let typed ← e.awaitCapture "typed" "got:hello-tablé-日本"
    let framed ← awaitShown p "got:hello-tablé-日本"
    expect (ready && numbers answered && typed && framed)
        s!"ui/input types its text's UTF-8 into the session, which the frames show, answered by its id with a frame's number ({answered.map Json.render})"
    p.say (request 8 "ui/resize" (sizing 30 100))
    let resized ← p.answer 8
    -- the keys wait for no size the session has yet to take
    let taken ←
      await "typed to be 100 by 30" do
          return (← e.info "typed" "cols") == some "100" && (← e.info "typed" "rows") == some "30"
    p.say (request 11 "ui/input" (typing "\r"))
    let _ ← p.answer 11
    let read ← e.awaitCapture "typed" "30 100"
    let sized ←
      await "the frames of typed to be 30 by 100" do
          return ((← held p).map fun g => (g.rows, g.cols)) == some (30, 100) &&
              has (← shown p) "30 100"
    expect (numbers resized && taken && read && sized)
        s!"ui/resize sizes the session, as stty size reads it, and the frames take its size ({resized.map Json.render})"
    -- a control's params read as serve reads its own methods': a member it does not define left
    -- out, a member of another type refused by the codec's own words, and a size outside 1 to 1000
    -- serve's own refusal, passed on by the pane's id
    p.say (request 12 "ui/input" (.obj [("bytes", .str "extra-ok\r"), ("zzz", .int 1)]))
    let extra ← p.answer 12
    let kept ← e.awaitCapture "typed" "got:extra-ok"
    expect (numbers extra && kept)
        s!"a member ui/input does not define is left out, as serve leaves out one its methods do not define ({extra.map Json.render})"
    let mistyped : Json := .obj [("bytes", .int 5)]
    let fraction := "{\"cols\":80,\"rows\":1.0}"
    p.say (request 13 "ui/input" mistyped)
    p.say (request 14 "ui/resize" (sizing 0 80))
    p.say s!"\{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"ui/resize\",\"params\":{fraction}}"
    let answers := [← p.answer 13, ← p.answer 14, ← p.answer 15]
    let expected :=
      [unread "ui/input" (Json.render mistyped), some sizeRefusal, unread "ui/resize" fraction]
    expect
        (expected.all (·.isSome) && answers.all (errorOf · == some "-32602") &&
          answers.map errorText == expected)
        s!"a control's params that do not read get -32602 by its id, in the words serve's codec uses for its own methods, and a size outside 1 to 1000 serve's own refusal ({answers.map whyOf})"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- Whether the history the pane `p` holds is the one `capture --history` prints of the session
`name`, whose screen has `rows` rows, row for row. -/
private def historyHeld (e : Env) (p : Peer) (name : String) (rows : Nat) : IO Bool := do
  let captured := (← e.out #["capture", "--history", name]).splitOn "\n"
  -- the history is what `capture --history` prints before the screen's rows
  let history := captured.take (captured.length - (rows + 1))
  let copy ← heldHistory p
  return copy.length == history.length &&
      (copy.zip history).all fun (row, line) => row.any (rowText · == line ++ "\n")

/-- A table through its session's resizes, its rows grown and shrunk, its columns shrunk and grown
and its rows grown again, each by the pane's `ui/resize`, with 40 lines printed after each: the
history the pane holds once it applied each frame (`Edit.apply`) is still the history
`capture --history` prints, row for row, the rows a shrink pushed into it and those a grow took back
to the screen included. The table's watch follows its session's terminal at its size, so that the
daemon restarts it at each resize and repaints the session's terminal to it at that size. -/
private def resizedChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let name := "resized-table"
  let script :=
    "stty -echo; echo resized-ready; i=0; while read a; do j=0; " ++
      "while [ $j -lt 40 ]; do i=$((i+1)); echo \"line $i\"; j=$((j+1)); done; done"
  let ready ← started e name script "resized-ready"
  let p ← Pane.start panes e #[name]
  try
    let appeared ← awaitShown p "resized-ready"
    let mut kept := true
    let mut copied := 0
    for (rows, cols, k) in
      ([(30, 80, 1), (20, 80, 2), (20, 50, 3), (20, 80, 4), (30, 80, 5)] :
        List (Nat × Nat × Nat)) do
      p.say (request (10 + k) "ui/resize" (sizing rows cols))
      let resized ← p.answer (10 + k)
      p.say (request (20 + k) "ui/input" (typing "\r"))
      let typed ← p.answer (20 + k)
      let printed ← e.awaitCapture name s!"line {40 * k}"
      let held ←
        await s!"the pane's history of {name} to be what capture --history prints, {rows} by {cols}"
            (historyHeld e p name rows)
      if held then
        copied := copied + 1
      kept := kept && numbers resized && numbers typed && printed && held
    expect (ready && appeared && kept)
        s!"a table through its session's resizes, its rows and its columns shrunk and grown, holds the history capture --history prints, row for row ({copied} of 5 sizes, {(← heldHistory p).length} rows held)"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- The program of a session whose pane sends a size, 33 rows by 101 columns, and a line as it starts:
it says `ready`, then the line it read, and then the size `stty size` reads once it is that one, for
which the line, typed after it, does not wait. -/
private def sizedLine (ready : String) : String :=
  s!"printf '{ready}'; read line; printf 'got:%s\\n' \"$line\"; " ++
    "until [ \"$(stty size)\" = '33 101' ]; do sleep 0.1; done; stty size; read b"

/-- Controls the pane sends as it starts, before the table opens, reach the session: its size, as
`stty size` reads it, and its keys, each answered by its id with a frame's number once it did. -/
private def earlyChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let ready ← started e "early" (sizedLine "early-ready") "early-ready"
  let p ← Pane.start panes e #["early"]
  try
    p.say (request 2 "ui/resize" (sizing 33 101))
    p.say (request 3 "ui/input" (typing "early-keys\r"))
    let sized ← p.answer 2
    let typed ← p.answer 3
    let reached ← e.awaitCapture "early" "33 101"
    let got := has (← e.out #["capture", "early"]) "got:early-keys"
    expect (ready && numbers sized && numbers typed && reached && got)
        s!"a size and keys the pane sends as it starts, before the table opens, reach the session, each answered by its id with a frame's number ({sized.map Json.render}, {typed.map Json.render}, {reached}, {got})"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- A pane that keeps writing as the session ends gets nothing after the last frame: the last line
serve-table writes is that frame, and it exits as `attach` does. -/
private def floodChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let ready ← started e "flooded" "printf 'flood-ready'; read a; exit 9" "flood-ready"
  let p ← Pane.start panes e #["flooded"]
  let shown ← awaitShown p "flood-ready"
  -- the pane writes until its output ends, or until serve-table is gone and a write fails
  let batch := String.join (List.replicate 50 "not json\n")
  let flood ←
    IO.asTask
        (do
          p.say (request 2 "ui/input" (typing "\r"))
          while !(← p.ended.get) do
            p.say batch)
        .dedicated
  try
    let code ← awaitProcess p.child "serve-table of flooded to end"
    let over ← awaitEnded p
    let lastFrame :=
      match (← values p).getLast? with
      | some (some message) => isFrame message
      | _ => false
    expect (ready && shown && code == some 9 && over && lastFrame)
        s!"a pane that keeps writing as the session ends gets nothing after the last frame, and serve-table exits 9 ({code}, {lastFrame})"
  finally
    reapOrKill p.child 1000
    discard <| IO.wait flood

/-- A session that ends as its table opens, before, while or after it is attached, shows the screen
its program left in the table's last frame, and serve-table exits as `attach` does of that ending,
saying so as `attach` does, never that the session speaks another protocol; and the final screen
stays, which `capture` prints after, as only a kill or the name's next session discards it. -/
private def briefChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let mut seen : List (Option UInt32 × Bool × Bool × String) := []
  let mut all := true
  -- the delays spread the ending around the table's opening; what each case checks holds wherever
  -- the ending falls, so load only moves which of the cases a delay makes
  for (i, delay) in [(0, "0"), (1, "0.01"), (2, "0.02"), (3, "0.05"), (4, "0.1"), (5, "0.2")] do
    let name := s!"brief{i}"
    let (rc, _, _) ←
      e.cli #["start", name, "/bin/sh", "-c", s!"sleep {delay}; echo fin-{i}-$((6*7)); exit 6"]
    let p ← Pane.start panes e #[name]
    try
      let code ← awaitProcess p.child s!"serve-table of {name} to end"
      let over ← awaitEnded p
      let final := has (← shown p) s!"fin-{i}-42"
      let err ← errors p
      let truthful :=
        !has err "protocol" && !has err "wire level" &&
          has err s!"session '{name}' ended (status 6)"
      let kept := has (← e.out #["capture", name]) s!"fin-{i}-42"
      all := all && rc == 0 && code == some 6 && over && final && truthful && kept
      seen := seen ++ [(code, final, kept, err.trimAscii.copy)]
    finally
      reapOrKill p.child 1000
  expect all
      s!"a session that ends as its table opens shows the screen its program left in the last frame, serve-table exits 6 saying how it ended, as attach does, and capture still prints that screen ({seen})"

/-- A session that ends with its table attached shows, in the table's last frame, the screen its
program left, never the older one its checkpoint holds, saved before the program's last output,
which its daemon deletes only once it told its clients how the session ended: each of a dozen
sessions, so that a table that read that checkpoint while it was still there would show it. -/
private def staleChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let mut seen : List (Option UInt32 × Bool) := []
  let mut all := true
  for i in List.range 12 do
    let name := s!"stale{i}"
    let ready ←
      started e name "printf 'stage-A\\n'; read x; echo stage-B-$((6*7)); exit 5" "stage-A"
    -- the first save comes at once, of the screen before the last output, and the next a minute on
    let saved ←
      await s!"{name}'s checkpoint to be saved" (System.FilePath.pathExists s!"{e.dir}/{name}.ckpt")
    let p ← Pane.start panes e #[name]
    try
      let painted ← awaitShown p "stage-A"
      p.say (request 2 "ui/input" (typing "go\r"))
      let code ← awaitProcess p.child s!"serve-table of {name} to end"
      let over ← awaitEnded p
      let final := has (← shown p) "stage-B-42"
      all := all && ready && saved && painted && code == some 5 && over && final
      seen := seen ++ [(code, final)]
    finally
      reapOrKill p.child 1000
  expect all
      s!"a session that ends with its table attached shows the screen its program left in the last frame, never the older one its checkpoint holds, and serve-table exits 5 ({seen})"

/-- A session that ends with its table attached, while the disk holds up its final screen, ends the
table at once all the same: its daemon tells the ending before any write of it (`loop_off_disk`),
and the table's last frame is the screen the program left, with its whole history, which the table's
watch took from the session's output, so that serve-table exits as `attach` does of that ending,
sooner than a write is called late (`Session.Disk.lateMs`). A FIFO that nothing reads, where the
save of the final screen opens its temporary file (`Os.Shell.replaceFile`), holds that save up until
the check has seen the table end, and is then moved aside and read, so that the session's daemon can
end. -/
private def slowDiskChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let name := "slowdisk"
  let script :=
    "printf 'slow-ready'; read a; i=0; while [ $i -lt 60 ]; do i=$((i+1)); echo row-$i; done; " ++
      "echo left-$((6*7)); exit 4"
  let ready ← started e name script "slow-ready"
  let fifo := s!"{e.dir}/{name}.final.tmp"
  let made ← plantFifo fifo
  let p ← Pane.start panes e #[name]
  try
    let painted ← awaitShown p "slow-ready"
    let began ← Os.Shell.monotonicMs
    p.say (request 2 "ui/input" (typing "\r"))
    let code ← awaitProcess p.child s!"serve-table of {name} to end"
    let took := (← Os.Shell.monotonicMs) - began
    let over ← awaitEnded p
    let final := has (← shown p) "left-42"
    let whole ←
      await s!"the pane's history of {name} to be what capture --history prints"
          (historyHeld e p name 24)
    expect
        (ready && made && painted && code == some 4 && took < Linger.Session.Disk.lateMs && over &&
          final &&
          whole)
        s!"a session that ends with its table attached, while the disk holds up its final screen, ends the table at once, its last frame the screen the program left with its whole history, and serve-table exits 4 ({code} in {took} ms, {final}, {whole}, {(← heldHistory p).length} rows held)"
  finally
    reapOrKill p.child 1000
    freeFifo fifo

/-- A session whose daemon closes the table's connection before it lets the table in, as an ending
daemon closes the connections it has not let attach, is looked at again: the table shows the screen
its program left and serve-table exits as `attach` does of that ending, saying so, writable or
read-only, never that the connection was lost. The daemon is a fixture that answers `info` as this
linger's does and is gone at the attach, in the place of a session that ended. -/
private def unletChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  for (name, options) in [("unlet", #[]), ("unlet-ro", #["--read-only"])] do
    let ready ←
      started e name "printf 'unlet-ready'; read a; echo unlet-$((6*7)); exit 6" "unlet-ready"
    let _ ← e.cli #["send", name, "\r"]
    let (waitRc, _, _) ← e.cli #["wait", name]
    -- the session's holder removes its socket and lets the name go last, after its worker ended,
    -- so the fixture binds there once it has
    let gone ← e.letGo name
    let socketPath := s!"{e.dir}/{name}.sock"
    let readyPath := s!"{e.dir}/{name}.ready"
    let server ←
      IO.Process.spawn
          { cmd := (← IO.appPath).toString
            args := #["--older-daemon", socketPath, readyPath, "ending"]
            stdout := .null, stderr := .null }
    try
      let listening ← awaitListening server readyPath s!"the fixture daemon of {name}"
      let p ← Pane.start panes e (options.push name)
      try
        let code ← awaitProcess p.child s!"serve-table of {name} to end"
        let over ← awaitEnded p
        let final := has (← shown p) "unlet-42"
        let err ← errors p
        let truthful :=
          has err s!"session '{name}' ended (status 6)" && !has err "lost" && !has err "let it in"
        let served ← awaitProcess server s!"the fixture daemon of {name} to end"
        expect
            (ready && waitRc == 6 && gone && listening && code == some 6 && over && final &&
              truthful &&
              served == some 3)
            s!"serve-table {String.intercalate " " (options.toList ++ [name])}, whose daemon closes the connection before it lets the table in, looks again, shows the screen the program left and exits 6 saying how the session ended ({code}, {final}, {served}, {err.trimAscii})"
      finally
        reapOrKill p.child 1000
    finally
      reapOrKill server 0
      for path in [socketPath, readyPath] do
        try
          IO.FS.removeFile path
        catch _ =>
          pure ()

/-- How long `heldDaemon` holds the attach it read first before it takes it: long enough that a
watch its client starts at once attaches meanwhile, in a few round trips to the fixture. -/
def holdMs : Nat := 3000

/-- A session's daemon at `socketPath` that holds the attach it reads first, a table's own, for
`holdMs` before it takes it, as a daemon that reads another client's attach first does, and answers
`info` on every connection as this linger's daemon does, of a terminal of 80×24. Another attach, as
the table's watch, that comes before it took the first is taken before it: with `end`, the session
ends then, seen by that attach alone, which is told it ended (status 6), so the daemon deletes the
session's checkpoint, `ckptPath`, as one does once a client saw the ending, and is gone, its socket
removed and every connection closed, the first attach never let in; with `detach`, a detach comes
then, which tells that attach of it and closes its connection, the only one attached, and the first
attach is let in after, its repaint sent. With no other attach by the hold's end, `end` is gone
then, the session having ended unseen, its checkpoint kept, and `detach` lets the first attach in,
then, at the next attach, tells both of a detach and closes every connection. It ends with 5 when
another attach came before it took the first, at once with `end`, and with `detach` once the client
leaves or `outlastMs` passed; 3 when `end` was gone at the hold's end; 4 when `detach` closed both;
and 1 when no attach came, or nothing came after, under the hang guard. -/
def heldDaemon (socketPath readyPath ckptPath mode : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  -- every connection, with what it sent so far
  let conns ← IO.mkRef (#[] : Array (UInt32 × Linger.Session.Wire.Decoder))
  try
    IO.FS.writeFile readyPath "ready"
    let fields :=
      s!"pid\t1\ncmd\tfixture\nwire\t{Linger.Session.Wire.protocol}\ncols\t80\nrows\t24\n"
    let send (fd : UInt32) (m : Linger.Session.Wire.Msg) : IO Unit := do
      -- a client that left may close before the last write
      try
        Linger.Session.Shell.Client.sendMsg fd m
      catch _ =>
        pure ()
    let repaint := Linger.Session.Wire.Msg.output "\x1b[H\x1b[2Jheld-ready".toUTF8.toList
    let gone : IO Unit := do
      try
        IO.FS.removeFile socketPath
      catch _ =>
        pure ()
    let start ← Os.Shell.monotonicMs
    -- the first attach's connection and when its hold ends, once it came
    let mut held : Option (UInt32 × Nat) := none
    let mut letIn := false
    -- whether another attach came before the first was taken
    let mut early := false
    while (← Os.Shell.monotonicMs) < start + (if early then outlastMs else hangMs) do
      if let some (fd, due) := held then
        if !letIn && !early && due ≤ (← Os.Shell.monotonicMs) then
          if mode == "end" then
            gone
            return 3
          send fd repaint
          letIn := true
      -- a connection or a message, waited for 20 ms at most, so that the hold's end is seen
      let now ← conns.get
      let revs ←
        Os.Shell.poll (#[lfd] ++ now.map (·.1))
            (#[Os.Shell.POLLIN] ++ now.map fun _ => Os.Shell.POLLIN) 20
      if revs[0]! &&& Os.Shell.POLLIN != 0 then
        let accepted ← Os.Shell.accept lfd
        if accepted ≥ 0 then
          conns.modify (·.push (accepted.toUInt64.toUInt32, {}))
      for (fd, dec) in now, rev in revs.extract 1 revs.size do
        if rev &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) == 0 then
          continue
        -- a client that left closes the connection or resets it
        let received ←
          try
            Os.Shell.read fd 65536
          catch _ =>
            pure none
        let some bytes := received |
          do
            if held.map (·.1) == some fd then
              return if early then 5 else 1
            Os.Shell.close fd
            conns.modify (·.filter (·.1 != fd))
            continue
        let (next, msgs) := dec.feed bytes.toList
        conns.modify (·.map fun c => if c.1 == fd then (fd, next) else c)
        for m in msgs do
          match m with
          | .info =>
            send fd (.infoReply fields.toUTF8.toList)
            send fd .done
          | .attach _ _ _ =>
            let some (heldFd, _) := held |
              do
                held := some (fd, (← Os.Shell.monotonicMs) + holdMs)
                continue
            if !letIn then
              if mode == "end" then
                send fd (.ended (.exited 6))
                try
                  IO.FS.removeFile ckptPath
                catch _ =>
                  pure ()
                gone
                return 5
              -- a detach tells every attached connection of it and closes it, this one alone
              early := true
              send fd .detached
              Os.Shell.close fd
              conns.modify (·.filter (·.1 != fd))
              send heldFd repaint
              letIn := true
            else if !early then
              for attached in [heldFd, fd] do
                send attached .detached
              gone
              return 4
          | _ =>
            pure ()
    return if early then 5 else 1
  finally
    for (fd, _) in ← conns.get do
      Os.Shell.close fd
    Os.Shell.close lfd

/-- What a table of a session showed beside the fixture daemon `heldDaemon` (`heldRun`). -/
private structure HeldRun where
  /-- Whether the session ended by itself, unseen, its checkpoint kept, and the fixture listened at
  its socket. -/
  ready : Bool
  /-- serve-table's exit status; none when it outlived the hang guard. -/
  code : Option UInt32
  /-- Whether the pane's output ended. -/
  over : Bool
  /-- Whether the pane's last frame showed the screen the session's program left. -/
  final : Bool
  /-- What serve-table wrote on its standard error. -/
  err : String
  /-- How the fixture daemon ended. -/
  served : Option UInt32
  /-- Whether a daemon answered for the name after. -/
  live : Bool

private instance : ToString HeldRun where
  toString r :=
    s!"ready {r.ready}, exit {r.code}, ended {r.over}, final screen {r.final}, fixture {r.served}, \
      live {r.live}, {r.err}"

/-- Run a table of the session `name` beside the fixture daemon `heldDaemon` in `mode`, in the
place of the session's own, which ended by itself before the fixture listened at its socket, with
no client attached: what the table showed, and how the fixture ended. A session the table began
under the name is killed after. -/
private def heldRun (panes : IO.Ref (List Peer)) (e : Env) (name mode : String) : IO HeldRun := do
  let ready ← started e name "printf 'held-ready'; read a; echo held-$((6*7)); exit 6" "held-ready"
  let _ ← e.cli #["send", name, "\r"]
  let (waitRc, _, _) ← e.cli #["wait", name]
  -- the session's holder removes its socket and lets the name go last, after its worker ended, so
  -- the fixture binds there once it has
  let gone ← e.letGo name
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let ckptPath := s!"{e.dir}/{name}.ckpt"
  -- no client saw the ending, so its daemon kept the checkpoint
  let kept ← System.FilePath.pathExists ckptPath
  let server ←
    IO.Process.spawn
        { cmd := (← IO.appPath).toString
          args := #["--held-daemon", socketPath, readyPath, ckptPath, mode]
          stdout := .null, stderr := .null }
  try
    let listening ← awaitListening server readyPath s!"the fixture daemon of {name}"
    let p ← Pane.start panes e #[name]
    try
      let code ← awaitProcess p.child s!"serve-table of {name} to end"
      let over ← awaitEnded p
      let final := has (← shown p) "held-42"
      let err ← errors p
      let served ← awaitProcess server s!"the fixture daemon of {name} to end"
      let live := (← e.daemonPid name).isSome
      let fit := ready && waitRc == 6 && gone && kept && listening
      return { ready := fit, code, over, final, err := err.trimAscii.copy, served, live }
    finally
      reapOrKill p.child 1000
  finally
    reapOrKill server 0
    -- a table that began a session under the name tables it until the kill
    discard <| e.cli #["kill", name]
    for path in [socketPath, readyPath] do
      try
        IO.FS.removeFile path
      catch _ =>
        pure ()

/-- A table watches its session only once the session's daemon let the table in: a daemon that
reads the table's attach after a watch's sees no watch of the table's before it. A session that
ends before its daemon lets the table in was then seen by no client, so the table looks again,
shows the screen the program left and exits 6 saying how the session ended, and no session begins
under the name; and a detach from elsewhere then ends the table's own connection with its watch's,
before the table opened, which ends serve-table, exit 1, as it showed nothing, saying that it was
detached, never a table that runs on with no watch. The daemon is a fixture in the place of the
session's, which ended unseen. -/
private def heldChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let ended ← heldRun panes e "held-end" "end"
  expect
      (ended.ready && ended.code == some 6 && ended.over && ended.final &&
        has ended.err "session 'held-end' ended (status 6)" &&
        !has ended.err "lost" &&
        ended.served == some 3 &&
        !ended.live)
      s!"a table whose session ends before its daemon lets the table in watches no screen of it, so no client saw the ending: the table looks again, shows the screen the program left and exits 6 saying how the session ended, and no session begins under the name ({ended})"
  let loosed ← heldRun panes e "held-detach" "detach"
  expect
      (loosed.ready && loosed.code == some 1 && has loosed.err "detached from 'held-detach'" &&
        loosed.served == some 4)
      s!"a table watches its session only once its daemon let the table in, so a detach from elsewhere ends serve-table: before its table opened, exit 1, saying that it was detached ({loosed})"

/-- A pane that stops reading, its standard input still open, ends serve-table at once, which lets
the session go, and the session runs on. -/
private def deafChecks (e : Env) : IO Unit := do
  let ready ← started e "deaf" "printf 'deaf-ready'; read a" "deaf-ready"
  let child0 ←
    spawnGuarded
        { cmd := "/bin/sh", args := #["-c", "\"$0\" serve-table deaf | head -c 1 >/dev/null", e.bin]
          env := e.procEnv, stdin := .piped, stdout := .null, stderr := .null }
  let (held, child) ← child0.takeStdin
  try
    let code ← awaitProcess child "serve-table of deaf, whose pane stopped reading, to end"
    let left ← e.awaitClients "deaf" 0
    let live := (← e.info "deaf" "pid").isSome
    expect (ready && code.isSome && left && live)
        s!"a pane that stops reading, its standard input open, ends serve-table at once, which lets the session go, and it runs on ({code}, {left}, {live})"
  finally
    reapOrKill child 1000
    try
      held.flush
    catch _ =>
      pure ()

/-- A detach from elsewhere ends serve-table as it ends `attach`: it exits 0, saying that it was
detached, as `attach` says it. -/
private def detachChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let ready ← started e "loosed" "printf 'loosed-ready'; read a" "loosed-ready"
  let p ← Pane.start panes e #["loosed"]
  try
    let _ ← awaitShown p "loosed-ready"
    let (rc, _, _) ← e.cli #["detach", "loosed"]
    let code ← awaitProcess p.child "serve-table of loosed to end"
    let err ← errors p
    expect (ready && rc == 0 && code == some 0 && has err "detached from 'loosed'")
        s!"a detach from elsewhere ends serve-table as it ends attach: exit 0, saying that it was detached ({code}, {err.trimAscii})"
  finally
    reapOrKill p.child 1000

/-- A table outlives its session's worker: with the worker killed under it, what the pane types next
reaches the program, answered by its id with a frame's number, the frames then show what the program
prints, and the history the pane holds once it applied each frame is still the history
`capture --history` prints, row for row, so none of its lines twice. -/
private def killedChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let name := "outlasted"
  let script :=
    "stty -echo; echo outlast-ready; i=0; while read a; do j=0; " ++
      "while [ $j -lt 40 ]; do i=$((i+1)); echo \"line $i\"; j=$((j+1)); done; done"
  let ready ← started e name script "outlast-ready"
  let p ← Pane.start panes e #[name]
  try
    let appeared ← awaitShown p "outlast-ready"
    p.say (request 7 "ui/input" (typing "\r"))
    let first ← p.answer 7
    let scrolled ← awaitShown p "line 40"
    let rows := ((← held p).map (·.rows)).getD 0
    let some holder ← e.holderPid name | throw (IO.userError s!"no holder of '{name}'")
    let killed ← Linger.Session.Suites.Crash.killWorker e holder
    -- a pane whose table ended with the worker takes no line
    let asked ← (p.say (request 8 "ui/input" (typing "\r"))).toBaseIO
    let went ←
      await s!"the frames of {name} to show line 80 over the history capture prints, or to end" do
          return (← p.ended.get) || (has (← shown p) "line 80" && (← historyHeld e p name rows))
    let over ← p.ended.get
    let typed ←
      if over then
        pure none
      else
        p.answer 8
    expect
        (ready && appeared && numbers first && scrolled && killed.isSome && asked.toOption.isSome &&
          went &&
          !over &&
          numbers typed)
        s!"a table whose session's worker is killed goes on: what is typed next reaches the program, the frames show what it prints, and the pane holds the history capture --history prints, row for row ({ready}, {appeared}, {scrolled}, {killed.isSome}, {went}, ended={over}, {typed.map Json.render}, {(← heldHistory p).length} rows held)"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- How long `watchlessDaemon`'s session goes on, with `end`, once it left a table's mirror with no
connection: long enough that the mirror gave its session up meanwhile, which takes it one connect
that finds nothing. -/
def watchlessMs : Nat := 500

/-- A session's daemon at `socketPath`, with a keyboard beside it, `<name>.keys`, as a session of
this linger has one, since a table that types is let in only where something can be typed, and on
which nothing is typed here, that answers `info` on every connection as this linger's
daemon does, of a terminal of 80×24, and takes the attach it reads first, a table's own, and the
next, the table's mirror's, each at once, with a screen and its word on its saves, the mirror's a
synchronized repaint of `watchless-ready`. It answers the mirror's first ask for a look, and then
leaves the mirror with no connection, or ends, as `mode` says. With `lose`, it closes the mirror's
connection, and each attach that comes after without a word, until the table's own connection
ends: it ends with 5 when `Attach.futileCap` attaches had come after the mirror's first, as many as
a client tries before it gives its session up, and with 2 otherwise. With `end`, it removes its
socket, so that a connect finds nothing, and closes the mirror's connection, and `watchlessMs`
later the session ends (status 6), which it tells the table's own connection: it ends with 6. With
`mute`, it removes its socket, tells the table's own connection that the session ended (status 6)
and closes it, and keeps the mirror's, which it tells nothing, as a worker that a signal stopped
right at the ending does, until that connection ends: it ends with 7. It ends with 1 when nothing
of that came before `outlastMs` passed. -/
def watchlessDaemon (socketPath readyPath mode : String) : IO UInt32 := do
  let lfd ← Os.Shell.unixListen socketPath
  Os.Shell.setNonblock lfd
  let keysPath := ((System.FilePath.mk socketPath).withExtension "keys").toString
  let keys ← Os.Shell.unixListen keysPath
  -- every connection, with what it sent so far
  let conns ← IO.mkRef (#[] : Array (UInt32 × Linger.Session.Wire.Decoder))
  try
    IO.FS.writeFile readyPath "ready"
    let fields :=
      s!"pid\t1\ncmd\tfixture\nwire\t{Linger.Session.Wire.protocol}\ncols\t80\nrows\t24\n"
    let send (fd : UInt32) (m : Linger.Session.Wire.Msg) : IO Unit := do
      -- a client that left may close before the last write
      try
        Linger.Session.Shell.Client.sendMsg fd m
      catch _ =>
        pure ()
    let drop (fd : UInt32) : IO Unit := do
      Os.Shell.close fd
      conns.modify (·.filter (·.1 != fd))
    let gone : IO Unit := do
      for path in [socketPath, keysPath] do
        try
          IO.FS.removeFile path
        catch _ =>
          pure ()
    let deadline := (← Os.Shell.monotonicMs) + outlastMs
    -- how many attaches came, the table's own first and its mirror's next
    let mut attaches := 0
    -- the table's own connection, and its mirror's until that asked for a look
    let mut own : Option UInt32 := none
    let mut mirror : Option UInt32 := none
    -- when the session ends, with `end`, once the mirror has no connection
    let mut due : Option Nat := none
    -- the mirror's connection, with `mute`, once the ending was told
    let mut muted : Option UInt32 := none
    while (← Os.Shell.monotonicMs) < deadline do
      if let some ends := due then
        if ends ≤ (← Os.Shell.monotonicMs) then
          if let some fd := own then
            send fd (.ended (.exited 6))
          return 6
      -- a connection or a message, waited for 20 ms at most, so that the session's end is seen
      let now ← conns.get
      let revs ←
        Os.Shell.poll (#[lfd] ++ now.map (·.1))
            (#[Os.Shell.POLLIN] ++ now.map fun _ => Os.Shell.POLLIN) 20
      if revs[0]! &&& Os.Shell.POLLIN != 0 then
        let accepted ← Os.Shell.accept lfd
        if accepted ≥ 0 then
          conns.modify (·.push (accepted.toUInt64.toUInt32, {}))
      for (fd, dec) in now, rev in revs.extract 1 revs.size do
        if rev &&& (Os.Shell.POLLIN ||| Os.Shell.POLLHUP ||| Os.Shell.POLLERR) == 0 then
          continue
        -- a connection this round closed already
        unless (← conns.get).any (·.1 == fd) do
          continue
        -- a client that left closes the connection or resets it
        let received ←
          try
            Os.Shell.read fd 65536
          catch _ =>
            pure none
        let some bytes := received |
          do
            if own == some fd then
              let gaveUp := attaches == Linger.Session.Attach.futileCap + 2
              return if mode == "lose" && gaveUp then 5 else 2
            if muted == some fd then
              return 7
            drop fd
            continue
        let (next, msgs) := dec.feed bytes.toList
        conns.modify (·.map fun c => if c.1 == fd then (fd, next) else c)
        for m in msgs do
          match m with
          | .info =>
            send fd (.infoReply fields.toUTF8.toList)
            send fd .done
            if mirror == some fd then
              -- the mirror's first look is answered
              mirror := none
              if mode == "mute" then
                gone
                muted := some fd
                if let some first := own then
                  send first (.ended (.exited 6))
                  drop first
                  own := none
              else
                if mode == "end" then
                  gone
                  due := some ((← Os.Shell.monotonicMs) + watchlessMs)
                drop fd
          | .attach _ _ _ =>
            attaches := attaches + 1
            if attaches == 1 then
              own := some fd
              send fd (.output "\x1b[H\x1b[2Jwatchless-own".toUTF8.toList)
              send fd (.saving false false)
            else if attaches == 2 then
              mirror := some fd
              send fd
                  (.output
                    (Terminal.Render.syncBegin ++ "watchless-ready".toUTF8.toList ++
                      Terminal.Render.syncEnd))
              send fd (.saving false false)
            else
              drop fd
          | _ =>
            pure ()
    return 1
  finally
    for (fd, _) in ← conns.get do
      Os.Shell.close fd
    Os.Shell.close keys
    Os.Shell.close lfd

/-- What a table of a session showed beside the fixture daemon `watchlessDaemon`
(`watchlessRun`). -/
private structure WatchlessRun where
  /-- Whether the fixture listened at the session's socket and the pane showed the look the table's
  mirror took. -/
  opened : Bool
  /-- serve-table's exit status; none when it outlived the hang guard. -/
  code : Option UInt32
  /-- What serve-table wrote on its standard error. -/
  err : String
  /-- How the fixture daemon ended; none when serve-table outlived the hang guard. -/
  served : Option UInt32

private instance : ToString WatchlessRun where
  toString r := s!"opened {r.opened}, exit {r.code}, fixture {r.served}, {r.err}"

/-- Run a table of the session `name`, whose daemon is the fixture `watchlessDaemon` in `mode`: what
the table showed, and how the fixture ended. A session the table began under the name is killed
after. -/
private def watchlessRun (panes : IO.Ref (List Peer)) (e : Env) (name mode : String) :
    IO WatchlessRun := do
  let socketPath := s!"{e.dir}/{name}.sock"
  let readyPath := s!"{e.dir}/{name}.ready"
  let server ←
    IO.Process.spawn
        { cmd := (← IO.appPath).toString
          args := #["--watchless-daemon", socketPath, readyPath, mode]
          stdout := .null, stderr := .null }
  try
    let listening ← await s!"{readyPath} to exist" (System.FilePath.pathExists readyPath)
    let p ← Pane.start panes e #[name]
    try
      let looked ← awaitShown p "watchless-ready"
      let code ← awaitProcess p.child s!"serve-table of {name} to end"
      let err ← errors p
      -- a fixture whose table goes on goes on with it
      let served ←
        if code.isSome then
          awaitProcess server s!"the fixture daemon of {name} to end"
        else
          pure none
      return { opened := listening && looked, code, err := err.trimAscii.copy, served }
    finally
      reapOrKill p.child 1000
  finally
    reapOrKill server 0
    discard <| e.cli #["kill", name]
    for path in [socketPath, readyPath, s!"{e.dir}/{name}.keys"] do
      try
        IO.FS.removeFile path
      catch _ =>
        pure ()

/-- A table is its client and its mirror, and goes on while both do. A mirror that gives its
session up while the table's own connection goes on, as one does once `Attach.futileCap` of its
connections in a row ended before the session's repaint, ends the table, which says that the
connection is lost, as an attach that loses its session does, and serve-table exits 1: never a
table that goes on showing a screen that nothing watches. A session that ends while the table's
mirror has no connection, so that the mirror gives it up before the table's own connection hears of
the ending, ends the table as the session ended, exit 6, saying how, never as a loss. And a session
whose ending the table's own connection alone was told, a worker that says nothing more holding its
mirror's, as one that a signal stopped right at the ending does, ends the table so too, once the
hang bound passed, and the mirror leaves that connection then. The daemon is a fixture, which tells
how many attaches came and that the mirror left the connection it held. -/
private def watchlessChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let lost ← watchlessRun panes e "watchless-lose" "lose"
  expect
      (lost.opened && lost.code == some 1 && has lost.err "connection lost for 'watchless-lose'" &&
        lost.served == some 5)
      s!"a table whose mirror gives its session up while the table's own connection goes on ends: exit 1, saying that the connection is lost, as an attach that loses its session does ({lost})"
  let ended ← watchlessRun panes e "watchless-end" "end"
  expect
      (ended.opened && ended.code == some 6 &&
        has ended.err "session 'watchless-end' ended (status 6)" &&
        !has ended.err "lost" &&
        ended.served == some 6)
      s!"a table whose session ends while its mirror has no connection ends as the session did: exit 6, saying how it ended, never that the connection is lost ({ended})"
  let held ← watchlessRun panes e "watchless-mute" "mute"
  expect
      (held.opened && held.code == some 6 &&
        has held.err "session 'watchless-mute' ended (status 6)" &&
        !has held.err "lost" &&
        held.served == some 7)
      s!"a table whose session ended, which its own connection alone was told while a worker that says nothing more holds its mirror's, ends as the session did once the hang bound passed, and its mirror leaves: exit 6, saying how it ended ({held})"

/-- A read-only table refuses `ui/input` and `ui/resize` with -32001 by their ids, and the session
receives nothing: its program reads the next line typed elsewhere, and keeps its size. -/
private def readOnlyChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let script := "printf 'ro-ready'; read line; printf 'line:%s\\n' \"$line\"; read b"
  let ready ← started e "glass" script "ro-ready"
  let p ← Pane.start panes e #["--read-only", "glass"]
  try
    let _ ← awaitShown p "ro-ready"
    p.say (request 5 "ui/input" (typing "leak\r"))
    p.say (request 6 "ui/resize" (sizing 10 40))
    let typed ← p.answer 5
    let sized ← p.answer 6
    expect (ready && errorText typed == some refusal && errorText sized == some refusal)
        s!"a read-only table refuses ui/input and ui/resize by their ids with -32001, read-only: input refused ({errorText typed}, {errorText sized})"
    let _ ← e.cli #["send", "glass", "probe\r"]
    let probed ← e.awaitCapture "glass" "line:probe"
    let screen ← e.out #["capture", "glass"]
    let rows ← e.info "glass" "rows"
    expect (probed && !has screen "leak" && rows == some "24")
        s!"the session receives nothing of a read-only table: its program reads the line typed next elsewhere, and keeps its size ({rows})"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- A table that types at a session with no keyboard, here one whose keyboard's file is gone, which
took a line until then, is refused as an attach is, saying that nothing can be typed there
(`Api.noKeyboard`), and `serve-table` exits as that attach does; a read-only one opens and shows the
session. -/
private def keylessChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let name := "keyless"
  let ready ← started e name "printf 'keyless-ready'; read a" "keyless-ready"
  -- the path: the file removed is the session's keyboard, which took a line until then
  let took := (← (e.line name >>= Os.Shell.close).toBaseIO).toOption.isSome
  IO.FS.removeFile s!"{e.dir}/{name}.keys"
  let p ← Pane.start panes e #[name]
  let (code, err) ←
    try
      let code ← awaitProcess p.child s!"serve-table of {name} to end"
      pure (code, ← errors p)
    finally
      reapOrKill p.child 1000
  let watcher ← Pane.start panes e #["--read-only", name]
  try
    let shown ← awaitShown watcher "keyless-ready"
    expect (ready && took && code == some 1 && has err (Linger.App.Api.noKeyboard name) && shown)
        s!"a table that types at a session with no keyboard, {name}.keys removed, is refused as an attach is, saying that nothing can be typed there, and a read-only one shows the session ({ready}, took a line {took}; exit {code}, said {err.trimAscii.toString.quote}; {shown})"
    discard <| watcher.close
  finally
    reapOrKill watcher.child 1000

/-- While as many read-only attaches watch a session as its daemon keeps, a table that types opens
and shows what its keys do, and a read-only one is told why it is refused, as a watch of the
session's screen through `serve` is. -/
private def crowdChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let script := "printf 'packed-ready'; read line; printf 'line:%s\\n' \"$line\"; read b"
  let ready ← started e "packed" script "packed-ready"
  let kept := Linger.Session.maxClients / 2
  let watchers ← IO.mkRef ([] : List UInt32)
  try
    for _ in [:kept] do
      let fd ← connectedOr "a watcher of packed" (← Os.Shell.unixConnect s!"{e.dir}/packed.sock")
      watchers.modify (fd :: ·)
      Linger.Session.Shell.Client.sendMsg fd (.attach .readOnly 80 24)
    let full ←
      await s!"packed to have {kept} watchers"
          (return (← e.info "packed" "clients") == some (toString kept))
    let p ← Pane.start panes e #["packed"]
    let q ← Pane.start panes e #["--read-only", "packed"]
    let r ← Peer.start e
    try
      let opened ← awaitShown p "packed-ready"
      p.say (request 5 "ui/input" (typing "keys\r"))
      expect (ready && full && opened && (← awaitShown p "line:keys"))
          s!"a table that types opens while {kept} others watch the session, and shows what its \
            keys do ({opened})"
      let code ← awaitProcess q.child "the read-only serve-table of packed to end"
      let err ← errors q
      r.say
          (request 1 "initialize"
            (.obj
              [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str "table-suite")]),
                ("capabilities", .obj [])]))
      let _ ← r.answer 1
      r.say (Linger.App.Suites.Serve.notification "initialized")
      r.say (request 2 "session/screen" (named "packed"))
      let watched ← r.answer 2
      let said := resultSaid watched
      let told := Linger.Session.Shell.Daemon.crowded
      expect
          (code == some 1 && has err told && answerOf watched == some ("notDone", "1") &&
            said.any (has · told))
          s!"a read-only table and a watch past them are told why they are refused ({code}, \
            {err.trimAscii}, {answerOf watched}, {said})"
      discard <| p.close
      discard <| r.close
    finally
      for peer in [p, q, r] do
        reapOrKill peer.child 1000
  finally
    for fd in ← watchers.get do
      Os.Shell.close fd

/-- A pane that comes late gets the latest screen in one frame, not what led to it. -/
private def lateChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let script := "i=0; while [ $i -lt 3000 ]; do echo busy-$i; i=$((i+1)); done; read a"
  let ready ← started e "busy" script "busy-2999"
  let p ← Pane.start panes e #["busy"]
  try
    let rebuilt ← awaitCapture e p "busy"
    -- the pane goes, which the table answers with no frame, so its lines are every frame written
    discard <| p.close
    let over ← awaitEnded p
    let written ← frames p
    expect (ready && rebuilt && over && written.length == 1 && has (← shown p) "busy-2999")
        s!"a pane that comes late gets the latest screen in one frame, not a backlog ({written.length} frames)"
  finally
    reapOrKill p.child 1000

/-- When the session ends, the last line is the frame of its last screen, output that comes with
the ending included, and the command exits as `attach` does of that ending; when the pane's
standard input ends first, the table lets the session go, which runs on, and the command exits 0,
as `serve` does. -/
private def endChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let ready ← started e "ender" "printf 'end-ready'; read a; echo bye-now; exit 3" "end-ready"
  let p ← Pane.start panes e #["ender"]
  try
    let _ ← awaitShown p "end-ready"
    p.say (request 3 "ui/input" (typing "\r"))
    let code ← awaitProcess p.child "serve-table of ender to end"
    let over ← awaitEnded p
    let said := has (← shown p) "bye-now"
    let lastFrame :=
      match (← values p).getLast? with
      | some (some message) => isFrame message
      | _ => false
    expect (ready && code == some 3 && over && lastFrame && said)
        s!"when the session ends, the last line is the frame of its last screen, and serve-table exits as attach does, 3 ({code})"
  finally
    reapOrKill p.child 1000
  -- the program writes its last output and ends only once its daemon is stopped, which the check
  -- tells it by a file, so the daemon reads them in one round and sends the output with the
  -- ending: only the mirror's last look shows it
  let go := s!"{e.dir}/parting.go"
  let script :=
    s!"printf 'part-ready'; read a; printf 'napping'; while [ ! -e '{go}' ]; do sleep 0.05; done; printf 'last-words'; exit 5"
  let parted ← started e "parting" script "part-ready"
  let program := ((← e.info "parting" "pid").bind (·.toNat?)).map UInt32.ofNat
  let daemon ← e.daemon "parting"
  let q ← Pane.start panes e #["parting"]
  try
    let _ ← awaitShown q "part-ready"
    q.say (request 2 "ui/input" (typing "\r"))
    let napping ← awaitShown q "napping"
    let (paused, gone) ←
      match daemon, program with
      | some daemon, some program =>
        let paused ←
          if ← daemon.signal Os.Shell.sigstop then
            await "the daemon of parting to stop" (stopped daemon.pid)
          else
            pure false
        -- the path: the program still runs once its daemon has stopped
        let running := !(← hasEnded program)
        IO.FS.writeFile go ""
        let gone ← await "the program of parting to end" (hasEnded program)
        discard <| daemon.signal Os.Shell.sigcont
        pure (paused && running, gone)
      | _, _ =>
        IO.FS.writeFile go ""
        pure (false, false)
    let code ← awaitProcess q.child "serve-table of parting to end"
    let over ← awaitEnded q
    let said := has (← shown q) "last-words"
    let lastFrame :=
      match (← values q).getLast? with
      | some (some message) => isFrame message
      | _ => false
    expect (parted && napping && paused && gone && code == some 5 && over && said && lastFrame)
        s!"output that comes with the session's ending, its daemon stopped meanwhile, is in the last frame, and serve-table exits 5 ({code})"
  finally
    if let some daemon := daemon then
      try
        discard <| daemon.signal Os.Shell.sigcont
      catch _ =>
        pure ()
      daemon.close
    reapOrKill q.child 1000
  let stays ← started e "stays" "printf 'stay-ready'; read a; read b" "stay-ready"
  let q ← Pane.start panes e #["stays"]
  try
    let _ ← awaitShown q "stay-ready"
    let code ← q.close
    let left ← e.awaitClients "stays" 0
    let live := (← e.info "stays" "pid").isSome
    expect (stays && code == some 0 && left && live)
        s!"when the pane's standard input ends, the table lets the session go, which runs on, and serve-table exits 0 as serve does ({code})"
  finally
    reapOrKill q.child 1000

/-- A saved session resumes and is typed into; a read-only table shows a saved one's screen and
keeps it saved; and an ended one shows its final screen, then ends the command with its ending and
stays saved, as a table, which speaks for its pane, discards nothing (`Recovery.visit`). -/
private def everySessionChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let saved (name text : String) : IO Unit :=
    IO.FS.writeBinFile s!"{e.dir}/{name}.ckpt"
      (Linger.Session.Checkpoint.saveBytes
        ⟨(Terminal.Vt.Vt.init 40 5).feed text.toUTF8.toList, e.dir, [], none⟩)
  saved "kept" "KEPT-MARK"
  let p ← Pane.start panes e #["kept"]
  try
    let painted ← awaitShown p "KEPT-MARK"
    p.say (request 2 "ui/input" (typing "echo resumed-$((2+3))\r"))
    let typed ← awaitShown p "resumed-5"
    let live := (← e.info "kept" "pid").isSome
    expect (painted && typed && live)
        s!"a table of a saved session resumes it, as attach does, and types into it ({live})"
    discard <| p.close
  finally
    reapOrKill p.child 1000
  saved "glimpsed" "GLIMPSED-MARK"
  let q ← Pane.start panes e #["--read-only", "glimpsed"]
  try
    let painted ← awaitShown q "GLIMPSED-MARK"
    let code ← q.close
    let still ← System.FilePath.pathExists s!"{e.dir}/glimpsed.ckpt"
    let unstarted := (← e.info "glimpsed" "pid").isNone
    expect (painted && code == some 0 && still && unstarted)
        s!"a read-only table of a saved session shows its screen until the pane goes, and keeps it saved ({code})"
  finally
    reapOrKill q.child 1000
  let (startRc, _, _) ← e.cli #["start", "over", "/bin/sh", "-c", "echo final-$((6*7)); exit 7"]
  let (waitRc, _, _) ← e.cli #["wait", "over"]
  let r ← Pane.start panes e #["over"]
  try
    let code ← awaitProcess r.child "serve-table of over to end"
    let final ← awaitShown r "final-42"
    let kept ← awaitPath s!"{e.dir}/over.ckpt"
    expect (startRc == 0 && waitRc == 7 && code == some 7 && final && kept)
        s!"a table of an ended session shows its final screen, then ends with its ending, 7, and keeps its checkpoint ({code})"
  finally
    reapOrKill r.child 1000
    e.killAll #["over"]

/-- A host's transport for the remote checks, `fakeTransport`'s, whose `linger serve` reads what
the bridge writes through a shell `case` of each line, `$line`, with `cases` before the one that
passes a line on as it is, and whose lines reach the bridge through `out`, the pipeline's further
stages, none by default. -/
private def filtered (bin log state cases : String) (out : String := "") : String :=
  Linger.Target.Suites.Remote.fakeTransport bin log state
    ("if [ \"$1\" = linger ] && [ \"$2\" = serve ]; then\n" ++ "  while IFS= read -r line; do\n" ++
      "    case \"$line\" in\n" ++
      cases ++
      "      *) printf '%s\\n' \"$line\" ;;\n" ++
      "    esac\n" ++
      "  done | answer \"$@\"" ++
      out ++
      "\n" ++
      "  exit\n" ++
      "fi\n")

/-- A `name@host` session is served through its host's `serve`, here a fake host's transport: the
frames show the host's screen, the pane's keys and size reach it, and its end ends the command
with its ending. A control's answer is its host's: a host whose table is read-only refuses the
pane's `ui/input` and `ui/resize` with -32001, and the session receives nothing; a control whose
host's `serve` ends before it answers is refused once, as no answer from the host; and so is one
whose host answers its request by another id, or writes a request by its request's id, which is no
response, either of which ends the bridge, though its keys reached the session. A table whose host
answered so out of turn, whose transport died, or whose host sent a frame serve-table 2 does not
admit, ends as one that lost its session does, exit 1, though its host let it in and answered so. -/
private def remoteChecks (panes : IO.Ref (List Peer)) (e : Env) : IO Unit := do
  let root := System.FilePath.mk e.dir
  let home := root / "home"
  let transport := root / "transport"
  let far : Env := { e with dir := (root / "far").toString }
  for dir in [home / ".config" / "linger", transport] do
    IO.FS.createDirAll dir
  makeClosed far.dir
  let query := transport / "query"
  writeProgram query
      (Linger.Target.Suites.Remote.fakeTransport e.bin (transport / "query.log").toString far.dir)
  -- a host whose `serve` is asked for the table read-only, whatever the bridge asked
  let readOnlyHost := transport / "readonly"
  writeProgram readOnlyHost
      (filtered e.bin (transport / "readonly.log").toString far.dir
        ("      *'\"method\":\"session/table\"'*) printf '%s' " ++
          shellQuote (Linger.App.Serve.remote.tabling "denied" true) ++
          " ;;\n"))
  -- a host whose `serve` hears nothing from the first `session/input` on, which it keeps
  let swallowed := transport / "cut.input"
  let cutHost := transport / "cut"
  writeProgram cutHost
      (filtered e.bin (transport / "cut.log").toString far.dir
        ("      *'\"method\":\"session/input\"'*) printf '%s\\n' \"$line\" > " ++
          shellQuote swallowed.toString ++
          "; break ;;\n"))
  -- a host whose `serve` hears each `session/input` as a request of id 99, which it answers so
  let strayHost := transport / "stray"
  writeProgram strayHost
      (filtered e.bin (transport / "stray.log").toString far.dir
        ("      *'\"method\":\"session/input\"'*) printf '%s\\n' \"$line\" | " ++
          "sed 's/\"id\":[0-9][0-9]*/\"id\":99/' ;;\n"))
  -- a host whose `serve` writes its answer of a `session/input` as a request by that request's id,
  -- which is no response: the id of each `session/input` the bridge writes is kept, and a line of
  -- the host's that starts with the latest id kept takes a method
  let asked := transport / "asking.id"
  let askingHost := transport / "asking"
  writeProgram askingHost
      (filtered e.bin (transport / "asking.log").toString far.dir
        ("      *'\"method\":\"session/input\"'*) printf '%s\\n' \"$line\" | " ++
          "sed 's/^{\"id\":\\([0-9]*\\),.*/\\1/' > " ++
          shellQuote asked.toString ++
          "; printf '%s\\n' \"$line\" ;;\n")
        (" | while IFS= read -r out; do\n" ++ "    id=$(cat " ++ shellQuote asked.toString ++
          " 2>/dev/null)\n" ++
          "    case \"$out\" in\n" ++
          "      \"{\\\"id\\\":$id,\"*) printf '%s\\n' \"$out\" | " ++
          "sed 's/^{\"id\":\\([0-9]*\\),/{\"id\":\\1,\"method\":\"session\\/input\",/' ;;\n" ++
          "      *) printf '%s\\n' \"$out\" ;;\n" ++
          "    esac\n" ++
          "  done"))
  -- a host whose transport, which the far `serve` it becomes keeps, writes its process id
  let lostPid := transport / "lost.pid"
  let lostHost := transport / "lost"
  writeProgram lostHost
      (Linger.Target.Suites.Remote.fakeTransport e.bin (transport / "lost.log").toString far.dir
        (Linger.Target.Suites.Remote.pidLines lostPid.toString))
  -- a host whose `serve` writes each update of its table, once the file `garbling` is there, with no
  -- `version`, which is no frame serve-table 2 admits
  let garbling := transport / "garbled.on"
  let garbledHost := transport / "garbled"
  writeProgram garbledHost
      (filtered e.bin (transport / "garbled.log").toString far.dir ""
        (" | while IFS= read -r out; do\n" ++ "    case \"$out\" in\n" ++
          "      *'\"method\":\"session/table/changed\"'*)\n" ++
          "        if [ -e " ++
          shellQuote garbling.toString ++
          " ]; then\n" ++
          "          printf '%s\\n' \"$out\" | sed 's/\"version\":/\"versjon\":/'\n" ++
          "        else\n" ++
          "          printf '%s\\n' \"$out\"\n" ++
          "        fi ;;\n" ++
          "      *) printf '%s\\n' \"$out\" ;;\n" ++
          "    esac\n" ++
          "  done"))
  IO.FS.writeFile (home / ".config" / "linger" / "remotes")
      s!"far {query}\nreadonly {readOnlyHost}\ncut {cutHost}\nstray {strayHost}\nasking {askingHost}\nlost {lostHost}\ngarbled {garbledHost}\n"
  let ready ←
    started far "yonder"
        "printf 'far-ready'; read a; echo far-$((5*5)); read b; stty size; read c; exit 4"
        "far-ready"
  let p ← Pane.start panes e #["yonder@far"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown p "far-ready"
    p.say (request 2 "ui/input" (typing "\r"))
    let typed ← awaitShown p "far-25"
    p.say (request 3 "ui/resize" (sizing 20 60))
    let sized ←
      await "yonder to be 60 by 20" do
          return (← far.info "yonder" "cols") == some "60" &&
              (← far.info "yonder" "rows") == some "20"
    -- the frames take the size the session's next output confirms, as a watch's lines do
    p.say (request 4 "ui/input" (typing "\r"))
    let framed ←
      await "the frames of yonder to be 20 by 60" do
          return ((← held p).map fun g => (g.rows, g.cols)) == some (20, 60) &&
              has (← shown p) "20 60"
    expect (ready && painted && typed && sized && framed)
        s!"a table of name@host shows the host's screen, and the pane's keys and size reach it ({painted}, {typed}, {sized}, {framed})"
    p.say (request 5 "ui/input" (typing "\r"))
    let code ← awaitProcess p.child "serve-table of yonder@far to end"
    expect (code == some 4)
        s!"the end of a name@host session ends serve-table with its ending, 4 ({code})"
  finally
    reapOrKill p.child 1000
  let early ← started far "hither" (sizedLine "hither-ready") "hither-ready"
  let q ← Pane.start panes e #["hither@far"] #[("HOME", some home.toString)]
  try
    q.say (request 2 "ui/resize" (sizing 33 101))
    q.say (request 3 "ui/input" (typing "hither-keys\r"))
    let sized ← q.answer 2
    let typed ← q.answer 3
    let reached ← far.awaitCapture "hither" "33 101"
    let got := has (← far.out #["capture", "hither"]) "got:hither-keys"
    expect (early && numbers sized && numbers typed && reached && got)
        s!"a size and keys the pane sends as it starts reach a name@host session through its host's serve, each answered by its id with a frame's number ({sized.map Json.render}, {typed.map Json.render}, {reached}, {got})"
    discard <| q.close
  finally
    reapOrKill q.child 1000
  let denied ←
    started far "denied" "printf 'denied-ready'; read a; echo denied-$((6*7)); read b"
        "denied-ready"
  let r ← Pane.start panes e #["denied@readonly"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown r "denied-ready"
    r.say (request 2 "ui/input" (typing "denied-keys\r"))
    r.say (request 3 "ui/resize" (sizing 21 61))
    let typed ← r.answer 2
    let sized ← r.answer 3
    let screen ← far.out #["capture", "denied"]
    let cols ← far.info "denied" "cols"
    let untouched := !has screen "denied-keys" && !has screen "denied-42" && cols != some "61"
    expect
        (denied && painted && errorText typed == some refusal && errorText sized == some refusal &&
          untouched)
        s!"a table of name@host whose host's table is read-only answers ui/input and ui/resize with the host's refusal, -32001, and the session receives nothing ({typed.map Json.render}, {sized.map Json.render}, {cols})"
    discard <| r.close
  finally
    reapOrKill r.child 1000
  let severed ← started far "severed" "printf 'severed-ready'; read a" "severed-ready"
  let c ← Pane.start panes e #["severed@cut"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown c "severed-ready"
    c.say (request 2 "ui/input" (typing "severed-keys\r"))
    let answered ← c.answer 2
    let ended ← awaitEnded c
    let reached ←
      try
        pure (has (← IO.FS.readFile swallowed) "\"method\":\"session/input\"")
      catch _ =>
        pure false
    let answers :=
      (← c.lines.get).toList.filter fun line =>
        ((Json.parse line).toOption.bind (textAt? · ["id"])) == some "2"
    let lost := ExactJSON.Value.render (Linger.App.Serve.noAnswer "cut").value
    expect
        (severed && painted && reached && ended && errorText answered == some lost &&
          answers.length == 1)
        s!"a control of a table of name@host whose host's serve ends before it answers is refused once, as no answer from the host ({reached}, {answered.map Json.render}, {answers.length})"
  finally
    reapOrKill c.child 1000
  let astray ←
    started far "astray" "printf 'astray-ready'; read a; echo astray-$((7*8)); read b"
        "astray-ready"
  let d ← Pane.start panes e #["astray@stray"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown d "astray-ready"
    d.say (request 2 "ui/input" (typing "\r"))
    let answered ← d.answer 2
    let ended ← awaitEnded d
    -- the host's `serve` typed the keys, so it answered their request, by the id it heard
    let reached ← far.awaitCapture "astray" "astray-56"
    let said := has (← errors d) Linger.App.Remote.astray
    let code ← awaitProcess d.child "serve-table of astray@stray to end"
    let answers :=
      (← d.lines.get).toList.filter fun line =>
        ((Json.parse line).toOption.bind (textAt? · ["id"])) == some "2"
    let lost := ExactJSON.Value.render (Linger.App.Serve.noAnswer "stray").value
    expect
        (astray && painted && reached && said && ended && errorText answered == some lost &&
          answers.length == 1 &&
          code == some 1)
        s!"a control of a table of name@host whose host answers its request by another id ends the bridge and is refused once, as no answer from the host, and the table ends as one that lost its session does, exit 1 ({reached}, {said}, {answered.map Json.render}, {answers.length}, exit {code})"
  finally
    reapOrKill d.child 1000
  let asking ←
    started far "asking" "printf 'asking-ready'; read a; echo asking-$((8*9)); read b"
        "asking-ready"
  let u ← Pane.start panes e #["asking@asking"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown u "asking-ready"
    u.say (request 2 "ui/input" (typing "\r"))
    let answered ← u.answer 2
    let ended ← awaitEnded u
    -- the host's `serve` typed the keys, then wrote a request by their request's id
    let reached ← far.awaitCapture "asking" "asking-72"
    let said := has (← errors u) Linger.App.Remote.astray
    let code ← awaitProcess u.child "serve-table of asking@asking to end"
    let answers :=
      (← u.lines.get).toList.filter fun line =>
        ((Json.parse line).toOption.bind (textAt? · ["id"])) == some "2"
    let lost := ExactJSON.Value.render (Linger.App.Serve.noAnswer "asking").value
    expect
        (asking && painted && reached && said && ended && errorText answered == some lost &&
          answers.length == 1 &&
          code == some 1)
        s!"a control of a table of name@host whose host writes a request by its request's id, which is no response, ends the bridge and is refused once, as no answer from the host, and the table ends as one that lost its session does, exit 1 ({reached}, {said}, {answered.map Json.render}, {answers.length}, exit {code})"
  finally
    reapOrKill u.child 1000
  let bereft ← started far "bereft" "printf 'bereft-ready'; read a" "bereft-ready"
  let l ← Pane.start panes e #["bereft@lost"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown l "bereft-ready"
    -- the path: the transport, the far `serve` itself, dies while the table is open
    let killed ←
      e.signalOwn (← Linger.Target.Suites.Remote.servedBy lostPid.toString) Os.Shell.sigkill
    let ended ← awaitEnded l
    let said := has (← errors l) Linger.App.Remote.lost
    let code ← awaitProcess l.child "serve-table of bereft@lost to end"
    expect (bereft && painted && killed && ended && said && code == some 1)
        s!"a table of name@host whose transport dies ends as one that lost its session does: exit 1, saying that its connection to the host is lost ({painted}, {killed}, {ended}, {said}, exit {code})"
  finally
    reapOrKill l.child 1000
  let marred ←
    started far "marred" "printf 'marred-ready'; read a; echo marred-$((9*9)); read b"
        "marred-ready"
  let g ← Pane.start panes e #["marred@garbled"] #[("HOME", some home.toString)]
  try
    let painted ← awaitShown g "marred-ready"
    -- the path: from here on, each update the host writes of its table is no frame serve-table 2
    -- admits, and what is typed makes it write one
    IO.FS.writeFile garbling ""
    g.say (request 2 "ui/input" (typing "\r"))
    let reached ← far.awaitCapture "marred" "marred-81"
    let ended ← awaitEnded g
    let said := hasBytes (← errors g).toUTF8 Linger.App.Serve.Remote.unadmitted
    let code ← awaitProcess g.child "serve-table of marred@garbled to end"
    expect (marred && painted && reached && ended && said && code == some 1)
        s!"a table of name@host whose host sends a frame serve-table 2 does not admit ends as one that lost its session does: exit 1, saying so ({painted}, {reached}, {ended}, {said}, exit {code})"
  finally
    reapOrKill g.child 1000

/-- Through `linger serve`, `session/table` refuses params it does not take, refuses a target as
`session/attach` does, and a read-only table refuses `session/input` and `session/resize` with
-32001, as a read-only `session/attach` refuses `session/input`. -/
private def serveChecks (e : Env) : IO Unit := do
  let ready ← started e "served" "printf 'served-ready'; read a" "served-ready"
  let p ← Peer.start e
  try
    p.say
        (request 1 "initialize"
          (.obj
            [("protocolVersion", .str "1"), ("clientInfo", .obj [("name", .str "table-suite")]),
              ("capabilities", .obj [])]))
    let _ ← p.answer 1
    p.say (Linger.App.Suites.Serve.notification "initialized")
    p.say (request 2 "session/table" (.obj [("readOnly", .bool true)]))
    let nameless ← p.answer 2
    let opened :=
      (← p.lines.get).any fun line =>
        ((Json.parse line).toOption.bind (textAt? · ["method"])) == some "session/table/changed"
    expect (errorOf nameless == some "-32602" && !opened)
        s!"session/table with params it does not take gets -32602 and opens no table ({errorOf nameless})"
    p.say (request 3 "session/attach" (named "x@"))
    p.say (request 4 "session/table" (named "x@"))
    let attached ← p.answer 3
    let tabled ← p.answer 4
    expect (answerOf tabled == answerOf attached && answerOf tabled != some ("done", "0"))
        s!"session/table refuses a target as session/attach does ({answerOf tabled}, {answerOf attached})"
    p.say (request 5 "session/table" (named "served" [("readOnly", .bool true)]))
    let viewing ← p.answer 5
    let keys := Linger.App.Serve.Base64.encode "x\r".toUTF8.toList
    p.say (request 6 "session/input" (.obj [("subscription", .int 5), ("data", .str keys)]))
    p.say
        (request 7 "session/resize"
          (.obj [("subscription", .int 5), ("cols", .int 40), ("rows", .int 10)]))
    let typed ← p.answer 6
    let sized ← p.answer 7
    p.say (request 8 "session/attach" (named "served" [("readOnly", .bool true)]))
    let _ ← p.answer 8
    p.say (request 9 "session/input" (.obj [("subscription", .int 8), ("data", .str keys)]))
    let attachTyped ← p.answer 9
    expect
        (ready && answerOf viewing == some ("done", "0") && errorText typed == some refusal &&
          errorText sized == some refusal &&
          errorText attachTyped == some refusal)
        s!"through serve, a read-only table refuses session/input and session/resize with -32001, as a read-only session/attach refuses session/input ({errorText typed}, {errorText attachTyped})"
    discard <| p.close
  finally
    reapOrKill p.child 1000

/-- serve-table's loop wakes on its waker's pair while the pair is open, and a wake once the pair
has closed, as one from a writer the table started that outlives it, writes to no descriptor
(`Waker`): once the pair has closed, lock files take the lowest free numbers until one takes the
number of the end a wake writes to, as a descriptor the process opens next may, and a wake then
leaves that lock file as it was. Another attempt, at most 8, follows one whose lock files found
that number taken by another descriptor. -/
private def wakeChecks (e : Env) : IO Unit := do
  let mut verdict : Option (Bool × Bool × Bool) := none
  for attempt in [:8] do
    let w ← Linger.App.Serve.Shell.Waker.new
    w.wake
    let woke ← Os.Shell.read w.woken 64
    w.close
    let mut locks : List UInt32 := []
    let mut landed : Option String := none
    for i in [:64] do
      let path := s!"{e.dir}/wake-{attempt}-{i}.lock"
      let got ← Os.Shell.flock 0o600 path
      if got < 0 then
        break
      let fd := got.toUInt64.toUInt32
      locks := fd :: locks
      if fd == w.waking then
        landed := some path
      if fd ≥ w.waking then
        break
    w.wake
    let wrote ←
      match landed with
      | some path =>
        pure ((← System.FilePath.metadata path).byteSize != 0)
      | none =>
        pure false
    for fd in locks do
      Os.Shell.close fd
    verdict := some (landed.isSome, woke.map (·.toList) == some [1], wrote)
    if landed.isSome then
      break
  let (landed, woke, wrote) := verdict.getD (false, false, false)
  expect woke "the waker wakes serve-table's loop while its pair is open"
  expect landed "once the waker's pair has closed, a lock file takes its waking end's number"
  expect (landed && !wrote) "a wake once the waker's pair has closed writes to no descriptor"

/-- In every pane, the k-th frame carries k, a control's answer the number of the last frame written
before it, and each control is answered once; every frame is one serve-table 2 admits; and every
line is one JSON-RPC 2.0 object, in canonical text. -/
private def lineChecks (panes : IO.Ref (List Peer)) : IO Unit := do
  let mut numbered := true
  let mut admitted := true
  let mut objects := true
  for p in ← panes.get do
    let mut last : Int := 0
    let mut ids : List String := []
    for line in ← p.lines.get do
      match readCanonical line.toUTF8 with
      | .ok message =>
        objects := objects && Linger.App.Serve.member? "jsonrpc" message == some (.string "2.0")
        if isFrame message then
          let params := Linger.App.Serve.member? "params" message
          admitted := admitted && (params.bind Frame.read?).isSome
          numbered :=
            numbered &&
              (params.bind (Linger.App.Serve.member? "version")) == some (.integer (last + 1))
          last := last + 1
        else
          if let some result := Linger.App.Serve.member? "result" message then
            numbered :=
              numbered && Linger.App.Serve.member? "version" result == some (.integer last)
          if let some (.integer id) := Linger.App.Serve.member? "id" message then
            numbered := numbered && !ids.contains (toString id)
            ids := ids ++ [toString id]
      | .error _ =>
        objects := false
  expect numbered
      "in every pane the k-th frame carries k, and each control is answered once, with the number of the last frame written before its answer"
  expect admitted "every frame serve-table writes is one serve-table 2 admits"
  expect objects "every line serve-table writes is one JSON-RPC 2.0 object, in canonical text"

/-- The suite. -/
def run : IO UInt32 :=
  Env.suite "table" fun e => do
    let panes ← IO.mkRef []
    try
      wakeChecks e
      helloChecks panes e
      penChecks panes e
      controlChecks panes e
      resizedChecks panes e
      earlyChecks panes e
      readOnlyChecks panes e
      keylessChecks panes e
      crowdChecks panes e
      lateChecks panes e
      endChecks panes e
      floodChecks panes e
      briefChecks panes e
      staleChecks panes e
      slowDiskChecks panes e
      unletChecks panes e
      heldChecks panes e
      deafChecks e
      detachChecks panes e
      killedChecks panes e
      watchlessChecks panes e
      everySessionChecks panes e
      remoteChecks panes e
      serveChecks e
      lineChecks panes
    finally
      e.endSessions

end Linger.App.Suites.Table
