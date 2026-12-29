module

public import Linger.Display.CoreSpec

public section

namespace Linger.Display.Status

@[expose]
def State.live : State → Bool
  | .errored | .working | .paused | .idle => true
  | _ => false

@[expose]
def lumped (classify : Obs → Status) (o : Obs) : Status := classify { o with asks := false }

@[expose]
def single (classify : Obs → Status) (o : Obs) : Status :=
  if (classify o).state.live then
    if (classify o).attention = .asked then ⟨.asked, .idle⟩
    else if (classify o).state = .idle then classify o else ⟨.none, (classify o).state⟩
  else ⟨.none, (classify o).state⟩

end Linger.Display.Status

namespace Linger.Display.Listing

@[expose]
def tsv (rows : List (List (String × String))) : String :=
  String.join
    (rows.map fun row =>
      String.join (row.map fun (key, value) => key ++ "\t" ++ value ++ "\n") ++ "\n")

end Linger.Display.Listing

namespace Linger.Display

@[expose]
def View.arrival {α : Type} (_ : α → Status.Status) (rows : List α) : List α := rows

@[expose]
def View.byPlaces {α : Type} (places : List (List Status.State)) (status : α → Status.Status)
    (rows : List α) : List α :=
  ([Status.Attention.asked, .unread, .none].flatMap fun a =>
        places.map fun place => (a, place)).flatMap
    fun (a, place) =>
    rows.filter fun x => (status x).attention == a && place.contains (status x).state

@[expose]
def View.byActivity {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.working], [.paused], [.errored], [.idle], [.resumable], [.exitedOk, .exitedBad], [.unknown]]
    status rows

@[expose]
def View.endedAboveSaved {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.errored, .working, .paused, .idle], [.exitedOk, .exitedBad], [.resumable], [.unknown]] status
    rows

@[expose]
def View.doneAboveLive {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.exitedOk, .exitedBad, .resumable], [.errored, .working, .paused, .idle], [.unknown]] status
    rows

end Linger.Display

namespace Linger.Display.Alert

@[expose]
def everySample (since : Nat) (_ : List (String × Nat)) (current : List (String × Option Nat))
    (own : String) : List String :=
  (current.filter fun row => row.1 != own && row.2.any fun start => since < start).map (·.1)

@[expose]
def withSelf (since : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
    (_ : String) : List String :=
  (current.filter fun row =>
        row.2.any fun start => since < start && known.all fun k => k.1 != row.1 || k.2 < start).map
    (·.1)

@[expose]
def beforeAttach (_ : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
    (own : String) : List String :=
  (current.filter fun row =>
        row.1 != own && row.2.any fun start => known.all fun k => k.1 != row.1 || k.2 < start).map
    (·.1)

end Linger.Display.Alert

namespace Linger.Display

@[expose]
def Listings.unheld (L : Listings) : Listings :=
  { L with
    held := fun status _ rows =>
      rows.map fun row => ((row.lookup "name").getD "", (status row).attention) }

@[expose]
def Statuses.allIdle (S : Statuses) : Statuses :=
  { S with classify := fun _ => { attention := .none, state := .idle } }

@[expose]
def Statuses.lumped (S : Statuses) : Statuses := { S with classify := Status.lumped S.classify }

@[expose]
def Statuses.single (S : Statuses) : Statuses := { S with classify := Status.single S.classify }

@[expose]
def Statuses.unknownIcon (S : Statuses) : Statuses := { S with icon := fun _ => '?' }

@[expose]
def Statuses.swappedIcons (S : Statuses) : Statuses :=
  { S with
    icon := fun x =>
      if x = .exitedOk then S.icon .exitedBad
      else if x = .exitedBad then S.icon .exitedOk else S.icon x
    legend :=
      S.legend.map fun l =>
        if l = Status.legendLine (S.icon .exitedOk) Status.State.exitedOk.meaning then
          Status.legendLine (S.icon .exitedBad) Status.State.exitedOk.meaning
        else
          if l = Status.legendLine (S.icon .exitedBad) Status.State.exitedBad.meaning then
            Status.legendLine (S.icon .exitedOk) Status.State.exitedBad.meaning
          else l }

@[expose]
def Statuses.swappedWords (S : Statuses) : Statuses :=
  { S with
    legend :=
      S.legend.map fun l =>
        if l = Status.legendLine (S.icon .exitedOk) Status.State.exitedOk.meaning then
          Status.legendLine (S.icon .exitedOk) Status.State.exitedBad.meaning
        else
          if l = Status.legendLine (S.icon .exitedBad) Status.State.exitedBad.meaning then
            Status.legendLine (S.icon .exitedBad) Status.State.exitedOk.meaning
          else l }

@[expose]
def Statuses.legendReordered (S : Statuses) : Statuses :=
  { S with
    legend :=
      "Attention" ::
          [Status.Attention.asked, .unread].map (fun a => Status.legendLine (S.mark a) a.meaning) ++
        "State" ::
          (Status.State.listed.map fun x => Status.legendLine (S.icon x) x.meaning).reverse }

@[expose]
def Statuses.counting (S : Statuses) : Statuses :=
  { S with summary := fun all => toString all.length }

@[expose]
def Statuses.oneMark (S : Statuses) : Statuses :=
  { S with
    mark := fun a => if a = .asked then S.mark .unread else S.mark a
    legend :=
      S.legend.map fun line => line.map fun c => if c = S.mark .asked then S.mark .unread else c
    summary := fun attentions =>
      (S.summary attentions).map fun c => if c = S.mark .asked then S.mark .unread else c }

@[expose]
def Statuses.blankIdle (S : Statuses) : Statuses :=
  { S with
    icon := fun x => if x = .idle then ' ' else S.icon x
    legend :=
      S.legend.map fun line =>
        if line = Status.legendLine (S.icon .idle) Status.State.idle.meaning then
          Status.legendLine ' ' Status.State.idle.meaning
        else line }

@[expose]
def Statuses.dashNone (S : Statuses) : Statuses :=
  { S with mark := fun a => if a = .none then '-' else S.mark a }

@[expose]
def Statuses.pausedUnknown (S : Statuses) : Statuses :=
  { S with ofName := fun word => if word = S.name .paused then .unknown else S.ofName word }

@[expose]
def Statuses.unreadNone (S : Statuses) : Statuses :=
  { S with
    ofAttentionName := fun word =>
      if word = S.attentionName .unread then .none else S.ofAttentionName word }

@[expose]
def Listings.unknownRows (L : Listings) : Listings :=
  { L with rowStatus := fun _ => { attention := .none, state := .unknown } }

@[expose]
def Listings.idleRows (L : Listings) : Listings :=
  { L with rowStatus := fun _ => { attention := .none, state := .idle } }

@[expose]
def Listings.endedOk (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .ended _ => L.rowStatus (.ended 0)
      | row => L.rowStatus row }

@[expose]
def Listings.recordedUnread (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .recorded status => L.rowStatus (.ended status)
      | row => L.rowStatus row }

@[expose]
def Listings.peerLive (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .remote _ attention status => L.rowStatus (.remote true attention status)
      | row => L.rowStatus row }

@[expose]
def Listings.remoteSaved (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .remote false attention status =>
        { L.rowStatus (.remote false attention status) with state := .resumable }
      | row => L.rowStatus row }

@[expose]
def Listings.savedRunning (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .live info => L.rowStatus (.live (info.filter fun field => field.1 != "saved"))
      | row => L.rowStatus row }

@[expose]
def Listings.endingUntold (L : Listings) : Listings :=
  { L with
    cells := fun info =>
      if info.lookup "state" == some "resumable" then
        L.cells (info.filter fun field => !["signal", "outcome", "exit"].contains field.1)
      else L.cells info }

@[expose]
def Listings.asReplied (L : Listings) : Listings := { L with rowFields := fun _ info => info }

@[expose]
def Listings.nameOnly (L : Listings) : Listings :=
  { L with rowFields := fun socketName _ => [("name", socketName)] }

@[expose]
def Listings.unknownLive (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .ended status => L.rowStatus (.ended status)
      | .remote live attention status => L.rowStatus (.remote live attention status)
      | _ => { attention := .none, state := .unknown } }

@[expose]
def Listings.peerUnknown (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .remote true attention status =>
        { L.rowStatus (.remote true attention status) with state := .unknown }
      | row => L.rowStatus row }

@[expose]
def Listings.everyField (L : Listings) : Listings :=
  { L with rowText := fun _ _ info => info.flatMap fun kv => kv.2.toList }

@[expose]
def Listings.described (L : Listings) : Listings :=
  { L with caption := fun info => (info.lookup "description").getD "" }

@[expose]
def Listings.unstatused (L : Listings) : Listings :=
  { L with
    caption := fun info => L.caption (info.filter fun field => field.1 != "status_text")
    program := fun info => L.program (info.filter fun field => field.1 != "status_text") }

@[expose]
def Listings.undescribed (L : Listings) : Listings :=
  { L with
    caption := fun info => L.caption (info.filter fun field => field.1 != "description")
    program := fun info => L.program (info.filter fun field => field.1 != "description") }

@[expose]
def Listings.repeatsProgram (L : Listings) : Listings :=
  { L with
    program := fun info =>
      L.program
        (info.filter fun field => !["title", "status_text", "description"].contains field.1) }

@[expose]
def Listings.programless (L : Listings) : Listings := { L with program := fun _ => "" }

@[expose]
def Listings.overflowing (S : Statuses) (textChar : Char → Char) (L : Listings) : Listings :=
  { L with
    rowText := fun _ _ info =>
      S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
        ' ' ::
        S.icon (S.ofName ((info.lookup "status").getD "")) ::
        ' ' :: (((info.lookup "name").getD "").toList.map textChar ++ ['…', '…', '…']) }

@[expose]
def Listing.summedWidth (c : Char) : Nat := Terminal.Vt.Ref.width (drawnChar c)

@[expose]
def Listing.fitSummed : Nat → List Char → List Char
  | _, [] => []
  | room, c :: cs =>
    if Listing.summedWidth c ≤ room then c :: Listing.fitSummed (room - Listing.summedWidth c) cs
    else []

@[expose]
def Listing.clipSummed (room : Nat) (cs : List Char) : List Char :=
  if (cs.map Listing.summedWidth).sum ≤ room then cs
  else
    if room = 0 then []
    else ((Listing.fitSummed (room - 1) cs).reverse.dropWhile (· == ' ')).reverse ++ ['…']

@[expose]
def Listing.clipParted (room : Nat) (cs : List Char) : List Char :=
  if drawnColumns cs ≤ room then cs
  else
    if room = 0 then []
    else
      ((cs.take
                (((List.range (cs.length + 1)).filter fun n =>
                      decide (drawnColumns (cs.take n) ≤ room - 1)).foldl
                  max 0)).reverse.dropWhile
            (· == ' ')).reverse ++
        ['…']

@[expose]
def Listings.clippedBy (clip : Nat → List Char → List Char) (measure : List Char → Nat)
    (L : Listings) : Listings :=
  { L with
    rowText := fun width layout info =>
      match width with
      | some w =>
        (L.rowText none layout info).take (4 + ((info.lookup "name").getD "").length) ++
          clip (w - 4 - measure ((info.lookup "name").getD "").toList)
            ((L.rowText none layout info).drop (4 + ((info.lookup "name").getD "").length))
      | none => L.rowText none layout info }

@[expose]
def Listings.summed (L : Listings) : Listings :=
  Listings.clippedBy Listing.clipSummed (fun cs => (cs.map Listing.summedWidth).sum) L

@[expose]
def Listings.parted (L : Listings) : Listings :=
  Listings.clippedBy Listing.clipParted drawnColumns L

@[expose]
def Listing.layoutSummed (cells : List (String × String) → List String)
    (rows : List (List (String × String))) (capped : Bool) : Listing.Layout
    where
  nameCol :=
    rows.foldl
      (fun widest row =>
        max widest ((((row.lookup "name").getD "").toList.map Listing.summedWidth).sum))
      0
  widths :=
    Listing.caps.zipIdx.map fun (cap, i) =>
      let widest :=
        rows.foldl
          (fun widest row =>
            max widest ((((cells row).getD i "").toList.map Listing.summedWidth).sum))
          0
      if capped then min cap widest else widest

@[expose]
def Listings.cutWhole (L : Listings) : Listings :=
  { L with
    rowText := fun width layout info =>
      match width with
      | some w => Listing.fit w (L.rowText none layout info)
      | none => L.rowText none layout info }

@[expose]
def Listing.bare (S : Statuses) (textChar : Char → Char) (info : List (String × String)) :
    List Char :=
  S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
    ' ' ::
    S.icon (S.ofName ((info.lookup "status").getD "")) ::
    ' ' :: ((info.lookup "name").getD "").toList.map textChar

@[expose]
def Listings.widthBare (S : Statuses) (textChar : Char → Char) (L : Listings) : Listings :=
  { L with
    rowText := fun width layout info =>
      if width.isSome then Listing.bare S textChar info else L.rowText width layout info
    terminalListing := fun paint width rows =>
      if width.isSome then Listing.printed (Listing.bare S textChar) rows
      else L.terminalListing paint width rows }

@[expose]
def Listings.joined (L : Listings) : Listings :=
  { L with columns := fun _ info => [(String.intercalate " " (info.map (·.2))).toList] }

@[expose]
def Listings.cutName (L : Listings) : Listings :=
  { L with
    columns := fun layout info =>
      (L.columns layout info).set 2
        (Listing.fit layout.nameCol ((L.columns layout info).getD 2 [])) }

@[expose]
def Listings.overflowJoined (L : Listings) : Listings :=
  { L with
    columns := fun layout info =>
      if drawnColumns ((info.lookup "name").getD "").toList ≤ layout.nameCol then
        L.columns layout info
      else [(L.columns layout info).flatten] }

@[expose]
def Listings.oneCell (L : Listings) : Listings :=
  { L with cells := fun info => [String.join (info.map (·.2))] }

@[expose]
def Listings.blankCells (L : Listings) : Listings :=
  { L with
    cells := fun info =>
      (L.cells info).map fun cell => String.ofList (List.replicate (drawnColumns cell.toList) ' ') }

@[expose]
def Listings.notesInCaption (L : Listings) : Listings :=
  { L with
    cells := fun info =>
      match L.cells info with
      | note :: caption :: rest =>
        "" :: String.intercalate "  " ([note, caption].filter (!·.isEmpty)) :: rest
      | cells => cells }

@[expose]
def Listing.dropKeys (keys : List String) (info : List (String × String)) :
    List (String × String) := info.filter fun field => !keys.contains field.1

@[expose]
def Listings.without (keys : List String) (L : Listings) : Listings :=
  { L with
    terminalListing := fun paint width rows =>
      L.terminalListing paint width (rows.map (Listing.dropKeys keys))
    rowText := fun width layout info => L.rowText width layout (Listing.dropKeys keys info)
    columns := fun layout info => L.columns layout (Listing.dropKeys keys info)
    cells := fun info => L.cells (Listing.dropKeys keys info) }

@[expose]
def Listings.unnoticed (L : Listings) : Listings := L.without ["notice"]

@[expose]
def Listings.unreached (L : Listings) : Listings := L.without ["reach"]

@[expose]
def Listings.foregroundless (L : Listings) : Listings := L.without ["fg"]

@[expose]
def Listings.dirless (L : Listings) : Listings := L.without ["fgdir"]

@[expose]
def Listings.ageless (L : Listings) : Listings := L.without ["idle"]

@[expose]
def Listings.unwatched (L : Listings) : Listings := L.without ["clients"]

@[expose]
def Listings.extraCell (L : Listings) : Listings :=
  { L with cells := fun info => L.cells info ++ [""] }

@[expose]
def Listings.blankAfter (L : Listings) : Listings :=
  { L with
    columns := fun layout info =>
      if
          layout.widths = [] ∧
            layout.nameCol < drawnColumns ((info.lookup "name").getD "").toList then
        (L.columns layout info).set 2 ((L.columns layout info).getD 2 [] ++ [' '])
      else L.columns layout info }

@[expose]
def Listing.paddedText (columns : Listing.Layout → List (String × String) → List (List Char)) :
    Option Nat → Listing.Layout → List (String × String) → List Char
  | none, layout, info => (columns layout info).flatten
  | some w, layout, info =>
    (columns layout info).flatten.take (4 + ((info.lookup "name").getD "").length) ++
      Listing.clip (w - 4 - drawnColumns ((info.lookup "name").getD "").toList)
        ((columns layout info).flatten.drop (4 + ((info.lookup "name").getD "").length))

@[expose]
def Listings.padded (L : Listings) : Listings :=
  { L with
    rowText := Listing.paddedText L.columns
    terminalListing := fun _ width rows =>
      Listing.printed
        (Listing.paddedText L.columns width (Listing.Layout.of L.cells rows width.isSome)) rows }

@[expose]
def Listings.tsv (L : Listings) : Listings := { L with porcelain := Listing.tsv }

@[expose]
def Listings.escapedRow (L : Listings) : Listings := { L with rowText := fun _ _ _ => ['\x1b'] }

@[expose]
def Listings.overridden (L : Listings) : Listings :=
  { L with rowText := fun width layout info => '\u202E' :: L.rowText width layout info }

@[expose]
def Listings.resetting (L : Listings) : Listings :=
  { L with terminalListing := fun _ _ _ => [0x1B, 0x63] }

@[expose]
def Listings.silent (L : Listings) : Listings := { L with terminalListing := fun _ _ _ => [] }

@[expose]
def Listings.silentInColor (L : Listings) : Listings :=
  { L with
    terminalListing := fun paint width rows =>
      if paint = .colors then [] else L.terminalListing paint width rows }

@[expose]
def Listings.plainInColor (L : Listings) : Listings :=
  { L with terminalListing := fun _ width rows => L.terminalListing .plain width rows }

@[expose]
def Listings.faintless (L : Listings) : Listings :=
  { L with
    terminalListing := fun paint =>
      L.terminalListing (if paint = .attributes then .plain else paint) }

@[expose]
def Listings.rawNotice (L : Listings) : Listings :=
  { L with notification := fun _ notice => notice.toList.flatMap String.utf8EncodeChar }

@[expose]
def Listings.silentNotice (L : Listings) : Listings := { L with notification := fun _ _ => [] }

@[expose]
def Listings.bidiNotice (L : Listings) : Listings :=
  { L with
    notification := fun name notice =>
      (Piece.notify
          (Terminal.Title.shown s!"{name}: {if notice.isEmpty then "bell" else notice}")).bytes }

@[expose]
def Listings.splitsNotices (L : Listings) : Listings :=
  { L with
    notification := fun name notice =>
      (Piece.notify
          (((s!"{name}: {if notice.isEmpty then "bell" else notice}").toList.take
                Terminal.Title.cap).map
            fun c => drawnChar (Terminal.Render.scrub c))).bytes }

@[expose]
def Listings.splitsTitles (L : Listings) : Listings :=
  { L with
    compose := fun session application summary capacity =>
      let name := Target.Name.shown session
      let suffix := if summary.isEmpty then "" else " · " ++ summary
      let shown :=
        String.ofList
          ((application.toList.take (capacity - name.length - suffix.length - 3)).map drawnChar)
      name ++ (if shown.isEmpty then "" else " · " ++ shown) ++ suffix }

@[expose]
def Listings.summaryFirst (L : Listings) : Listings :=
  { L with compose := fun session application summary _ => summary ++ session ++ application }

@[expose]
def Listings.titleless (L : Listings) : Listings :=
  { L with compose := fun _ _ summary _ => if summary.isEmpty then "" else " · " ++ summary }

@[expose]
def Listings.bidiTitle (L : Listings) : Listings :=
  { L with
    compose := fun session application summary capacity =>
      let name :=
        String.ofList
          (session.toList.map fun c =>
            if Target.Name.textChar c || Target.Name.bidiControl c || c == '@' then c else '_')
      let suffix := if summary.isEmpty then "" else " · " ++ summary
      let shown :=
        String.ofList (application.toList.take (capacity - name.length - suffix.length - 3))
      name ++ (if shown.isEmpty then "" else " · " ++ shown) ++ suffix }

@[expose]
def Listings.savesUntitled (L : Listings) : Listings :=
  { L with attention := fun summary _ => summary }

@[expose]
def Listings.savesFlagged (L : Listings) : Listings :=
  { L with
    attention := fun summary failed =>
      if failed then (if summary.isEmpty then "⚑" else summary ++ " ⚑") else summary }

@[expose]
def Listings.everySample (L : Listings) : Listings := { L with announce := Alert.everySample }

@[expose]
def Listings.withSelf (L : Listings) : Listings := { L with announce := Alert.withSelf }

@[expose]
def Listings.beforeAttach (L : Listings) : Listings := { L with announce := Alert.beforeAttach }

@[expose]
def Listings.anewTwice (L : Listings) : Listings :=
  { L with
    announce := fun since known current own =>
      L.announce since known current own ++
        (L.announce since known current own).filter fun name => known.any (·.1 == name) }

@[expose]
def Listings.alertsReversed (L : Listings) : Listings :=
  { L with announce := fun since known current own => (L.announce since known current own).reverse }

@[expose]
def Listings.arrival (L : Listings) : Listings := { L with sort := View.arrival }

@[expose]
def Listings.byActivity (L : Listings) : Listings := { L with sort := View.byActivity }

@[expose]
def Listings.doneAboveLive (L : Listings) : Listings := { L with sort := View.doneAboveLive }

@[expose]
def Listings.endedAboveSaved (L : Listings) : Listings := { L with sort := View.endedAboveSaved }

@[expose]
def Listings.dropsUnknown (L : Listings) : Listings :=
  { L with
    sort := fun {_} status rows =>
      L.sort status (rows.filter fun x => (status x).state != .unknown) }

@[expose]
def Listings.unordered (L : Listings) : Listings := { L with before := fun _ _ => false }

@[expose]
def Listings.lexicographic (L : Listings) : Listings :=
  { L with before := fun a b => decide (a < b) }

@[expose]
def Listings.reflexiveBefore (L : Listings) : Listings :=
  { L with before := fun a b => a == b || L.before a b }

@[expose]
def Listings.lengthFirst (L : Listings) : Listings :=
  { L with before := fun a b => decide (a.length < b.length) || L.before a b }

@[expose]
def Listings.suffixed (L : Listings) : Listings :=
  { L with before := fun a b => L.before (a ++ "x") (b ++ "x") }

@[expose]
def Listings.shortHidden (L : Listings) : Listings := { L with hidden := fun _ => (1, [("a", 0)]) }

end Linger.Display
