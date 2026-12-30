module

public import Linger.Display.CoreSpec
import Linger.Display.CoreCode.Status
import Linger.Display.CoreCode.View
import Linger.Display.CoreCode.Title
import Linger.Display.CoreCode.Alert
import ExactJSON.Codec
import ExactJSON.Solution.Render
import Terminal.CoreCode.Render

public section

namespace Linger.Display.Listing

def rowFields (socketName : String) (info : List (String × String)) : List (String × String) :=
  ("name", socketName) :: info.filter (·.1 != "name")

open Linger.Display.Status (Status classify ofName ofAttentionName)

private def flag (info : List (String × String)) (key : String) : Bool :=
  info.lookup key == some "true"

private def answered (info : List (String × String)) : Bool :=
  info.any (fun kv => (kv.1 == "pid" || kv.1 == "cmd") && kv.2 != "")

def rowStatus : Row → Status
  | .live info =>
    classify
      { known := answered info, daemonUp := (info.lookup "saved").isNone,
        exit := (info.lookup "exit").bind String.toNat?,
        progress := Status.progressOfName ((info.lookup "progress").getD ""),
        running := flag info "running", unseen := flag info "unseen", asks := flag info "asks" }
  | .stale => ⟨.none, .resumable⟩
  | .ended status => classify { daemonUp := false, exit := some status, unseen := true }
  | .recorded status => classify { daemonUp := false, exit := some status }
  | .broken => ⟨.none, .unknown⟩
  | .remote live peerAttention peerStatus =>
    let state := ofName peerStatus
    ⟨ofAttentionName peerAttention,
      if live || state == .exitedOk || state == .exitedBad then state else .resumable⟩
  | .published progress running unseen asks => classify { progress, running, unseen, asks }

def statusFields (st : Status) : List (String × String) :=
  [("status", Status.name st.state), ("attention", Status.attentionName st.attention)]

def statusOf (info : List (String × String)) : Status :=
  ⟨ofAttentionName ((info.lookup "attention").getD ""), ofName ((info.lookup "status").getD "")⟩

open Terminal.Render (utf8s dropTrailingBlanks textChar)

structure RowPiece where
  text : List Char
  style : Option (List Nat) := none
  nameSpan : Option (Nat × Nat) := none
  deriving BEq, Repr

def cells (info : List (String × String)) : List String :=
  [noteCell Status.ofName (only (cellSources.getD 0 []) info),
    captionCell Status.ofAttentionName (caption (only (cellSources.getD 1 []) info))
      (only (cellSources.getD 1 []) info),
    program (only (cellSources.getD 2 []) info),
    dirCell (caption (only (cellSources.getD 3 []) info)) (only (cellSources.getD 3 []) info),
    ageCell Status.ofName (only (cellSources.getD 4 []) info),
    watchCell (only (cellSources.getD 5 []) info)]

def project (info : List (String × String)) : List (String × String) := only sources info

def cols (cs : List Char) : Nat := drawnColumns cs

def fitCount (room : Nat) (t : Terminal.Vt.Ref.Typing) (i last : Nat) : List Char → Nat
  | [] => i
  | c :: cs =>
    if (t.type (drawnChar c)).columns ≤ room then
      fitCount room (t.type (drawnChar c)) (i + 1) (if t.joins (drawnChar c) then last else i) cs
    else if t.joins (drawnChar c) then last else i

def takeCols (room : Nat) (cs : List Char) : List Char :=
  cs.take (fitCount room Terminal.Vt.Ref.Typing.start 0 0 cs)

def cut (room : Nat) (cs : List Char) : List Char :=
  if cols cs ≤ room then cs
  else if room = 0 then [] else dropTrailingBlanks (takeCols (room - 1) cs) ++ ['…']

def pad (width : Nat) (cs : List Char) : List Char := cs ++ List.replicate (width - cols cs) ' '

def segments (layout : Layout) (rest : List (String × String)) : List (List Char) :=
  layout.widths.zipIdx.map fun (w, i) =>
    if w = 0 then [] else ' ' :: pad w (cut w ((cells rest).getD i "").toList) ++ [' ']

def columns (layout : Layout) (info : List (String × String)) : List (List Char) :=
  [[Status.mark (ofAttentionName (look info "attention")), ' '],
      [Status.icon (Status.ofName (look info "status")), ' '],
      (pad layout.nameCol (look info "name").toList).map (drawnText textChar)] ++
    (segments layout (project info)).map (·.map (drawnText textChar))

def piecesOf (width : Option Nat) (name attention status : String) (after : List Char) :
    List RowPiece :=
  let a := ofAttentionName attention
  let st := Status.ofName status
  let name := name.toList
  let tail := dropTrailingBlanks after
  let tail :=
    match width with
    | some w => cut (w - 4 - cols name) tail
    | none => tail
  [{ text := [Status.mark a], style := Status.markStyle a }, { text := [' '] },
    { text := [Status.icon st], style := some (Status.style st) },
    { text := (' ' :: name).map (drawnText textChar) ++ tail, nameSpan := some (1, name.length) }]

def rowPiecesIn (width : Option Nat) (layout : Layout) (info : List (String × String)) :
    List RowPiece :=
  piecesOf width (look info "name") (look info "attention") (look info "status")
    (((columns layout info).drop 2).flatten.drop (look info "name").length)

def rowPieces (layout : Layout) (info : List (String × String)) : List RowPiece :=
  rowPiecesIn none layout info

def rowText (width : Option Nat) (layout : Layout) (info : List (String × String)) : List Char :=
  (rowPiecesIn width layout info).flatMap (·.text)

def layoutOf (rows : List (List (String × String))) (capped : Bool := true) : Layout where
  nameCol := rows.foldl (fun m r => max m (cols (look r "name").toList)) 0
  widths :=
    caps.zipIdx.map fun (cap, i) =>
      let widest := rows.foldl (fun m r => max m (cols ((cells (project r)).getD i "").toList)) 0
      if capped then min cap widest else widest

def tilde (home dir : String) : String :=
  if home.isEmpty || home == "/" then dir
  else
    if dir == home then "~"
    else if dir.startsWith (home ++ "/") then "~" ++ (dir.drop home.length).toString else dir

def atHome (home : String) (info : List (String × String)) : List (String × String) :=
  info.map fun (k, v) => if k == "fgdir" then (k, tilde home v) else (k, v)

def humanRow (layout : Layout) (info : List (String × String)) : List UInt8 :=
  utf8s ((rowPieces layout info).flatMap (·.text))

def sgr (params : List Nat) : List UInt8 :=
  Terminal.Render.csiB ++ ((params.map Terminal.Render.digits).intersperse [0x3B]).flatten ++ [0x6D]

private def renderPieces (paint : Paint) (pieces : List RowPiece) : List UInt8 :=
  pieces.flatMap fun piece =>
    let text := utf8s piece.text
    match paint.keep piece.style with
    | some style => sgr style ++ text ++ sgr [0]
    | none => text

def terminalListing (paint : Paint) (width : Option Nat) (rows : List (List (String × String))) :
    List UInt8 :=
  if rows.isEmpty then utf8s "no sessions".toList ++ [0x0A]
  else
    rows.flatMap fun r =>
      (if paint = .plain then utf8s (rowText width (layoutOf rows width.isSome) r)
        else renderPieces paint (rowPiecesIn width (layoutOf rows width.isSome) r)) ++
        [0x0A]

def clean (text : String) : String := text.map Terminal.Render.textChar

def records (rows : List (List (String × String))) : List Record :=
  rows.map fun row => Record.ofRow (row.map fun (key, value) => (clean key, clean value))

def jsonLines (records : List Record) : String :=
  records.foldl
    (fun out record => (out ++ ExactJSON.Value.render (ExactJSON.toValue record)).push '\n') ""

def porcelain (rows : List (List (String × String))) : String := jsonLines (records rows)

end Linger.Display.Listing

namespace Linger.Display

def listing : Listings where
  rowFields := Listing.rowFields
  rowStatus := Listing.rowStatus
  terminalListing := Listing.terminalListing
  rowText := Listing.rowText
  columns := Listing.columns
  cells := Listing.cells
  caption := Listing.caption
  program := Listing.program
  porcelain := Listing.porcelain
  sort := View.sort
  before := View.before
  hidden := View.hidden
  compose := Title.compose
  attention := Title.attention
  announce := Alert.announce
  notification := Alert.notification
  held := Alert.held

end Linger.Display
