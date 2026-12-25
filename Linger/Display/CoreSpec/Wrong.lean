module

public import Linger.Display.CoreSpec

public section

/-! # The status's and the listing's wrong parts

The wrong classifiers, orders, alerts and porcelain the kills put in place of linger's, and the
wrong bundles of statuses and listings, each with what it gets wrong, and the parts they are built
from, over `Linger.Display.CoreSpec`. `Challenge.lean` imports this module for its kills. Bodies
are exposed: each definition here is its own specification. -/

namespace Linger.Display.Status

/-- A state of a running program: `!`, `⣷`, `⣤` or `⣀`. -/
@[expose]
def State.live : State → Bool
  | .errored | .working | .paused | .idle => true
  | _ => false

/-- A wrong classifier: the rule before asks, which lumps a bell and a notification in with the
rest of what a session shows, so a running session that asks shows another status. The headline
that a bell or a notification since the last look makes a running session ask is shown to reject
it. -/
@[expose]
def lumped (classify : Obs → Status) (o : Obs) : Status := classify { o with asks := false }

/-- A wrong classifier: the single glyph before a row had two columns, which shows one of ten
statuses, so a flag hides what a running program does and what it declared hides its new lines.
The headlines that a row shows every attention with every state, and that each column reads only
its own sources, are shown to reject it. -/
@[expose]
def single (classify : Obs → Status) (o : Obs) : Status :=
  if (classify o).state.live then
    if (classify o).attention = .asked then ⟨.asked, .idle⟩
    else if (classify o).state = .idle then classify o else ⟨.none, (classify o).state⟩
  else ⟨.none, (classify o).state⟩

end Linger.Display.Status

namespace Linger.Display.Listing

/-- A wrong part: the porcelain linger printed before canonical JSON, each row a line for each
field, its key, a tab and its value, then a blank line. -/
@[expose]
def tsv (rows : List (List (String × String))) : String :=
  String.join
    (rows.map fun row =>
      String.join (row.map fun (key, value) => key ++ "\t" ++ value ++ "\n") ++ "\n")

end Linger.Display.Listing

namespace Linger.Display

/-- A wrong order: it keeps rows as they arrived, whatever their statuses. The headline that a
view lists the sessions that want attention first is shown to reject it. -/
@[expose]
def View.arrival {α : Type} (_ : α → Status.Status) (rows : List α) : List α := rows

/-- Rows in the order of `places`, each a list of statuses, every attention's places in turn
from `⚑` to blank. -/
@[expose]
def View.byPlaces {α : Type} (places : List (List Status.State)) (status : α → Status.Status)
    (rows : List α) : List α :=
  ([Status.Attention.asked, .unread, .none].flatMap fun a =>
        places.map fun place => (a, place)).flatMap
    fun (a, place) =>
    rows.filter fun x => (status x).attention == a && place.contains (status x).state

/-- A wrong order: each state has its own place, a working session's before a quiet one's, so
a row moves whenever its program starts or stops saying it works. The headline that a running
session's row keeps its place is shown to reject it. -/
@[expose]
def View.byActivity {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.working], [.paused], [.errored], [.idle], [.resumable], [.exitedOk, .exitedBad], [.unknown]]
    status rows

/-- A wrong order: one that puts ended sessions above those a resume runs again. The headline
that a view is ordered by attention, then by lifecycle, is shown to reject it. -/
@[expose]
def View.endedAboveSaved {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.errored, .working, .paused, .idle], [.exitedOk, .exitedBad], [.resumable], [.unknown]] status
    rows

/-- A wrong order: one that puts a session that ended or can only be resumed above the live ones
of its attention. The headline that no row that ended or can only be resumed sits above a live one
of its attention is shown to reject it. -/
@[expose]
def View.doneAboveLive {α : Type} (status : α → Status.Status) (rows : List α) : List α :=
  View.byPlaces
    [[.exitedOk, .exitedBad, .resumable], [.errored, .working, .paused, .idle], [.unknown]] status
    rows

end Linger.Display

namespace Linger.Display.Alert

/-- A wrong alert: one in each sample for every session whose ask began after the client
attached, whether or not it was known before, and never for the attached session. The headline
that an alert fires once per ask is shown to reject it. -/
@[expose]
def everySample (since : Nat) (_ : List (String × Nat)) (current : List (String × Option Nat))
    (own : String) : List String :=
  (current.filter fun row => row.1 != own && row.2.any fun start => since < start).map (·.1)

/-- A wrong alert: one for every session whose ask began after the client attached and after
every ask of it known, the attached session included, whose own bell its terminal already hears.
The headline that an alert never names the attached session is shown to reject it. -/
@[expose]
def withSelf (since : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
    (_ : String) : List String :=
  (current.filter fun row =>
        row.2.any fun start => since < start && known.all fun k => k.1 != row.1 || k.2 < start).map
    (·.1)

/-- A wrong alert: one for every session other than the attached one whose ask began after every
ask of it known, though it began before the client attached. The headline that an alert never
tells of an ask that began before the client attached is shown to reject it. -/
@[expose]
def beforeAttach (_ : Nat) (known : List (String × Nat)) (current : List (String × Option Nat))
    (own : String) : List String :=
  (current.filter fun row =>
        row.1 != own && row.2.any fun start => known.all fun k => k.1 != row.1 || k.2 < start).map
    (·.1)

end Linger.Display.Alert

namespace Linger.Display

/-! ## Wrong statuses and listings

Each wrong bundle below is linger's with one field changed, the part a kill puts in place of
linger's. -/

/-- Wrong listings: `L`, but a sample counts each row's attention as its status says, so that a
live row whose daemon did not answer in time counts nothing, as though it no longer asked. The
headline that no verdict rests on a wait shorter than the hang bound rejects them. -/
@[expose]
def Listings.unheld (L : Listings) : Listings :=
  { L with
    held := fun status _ rows =>
      rows.map fun row => ((row.lookup "name").getD "", (status row).attention) }

/-- Wrong statuses: `S`, but every row classified idle with no attention. The headline that a
status is the classification the legend's predicates state is shown to reject them. -/
@[expose]
def Statuses.allIdle (S : Statuses) : Statuses :=
  { S with classify := fun _ => { attention := .none, state := .idle } }

/-- Wrong statuses: `S`, but a row classified as if no bell or notification had asked
(`Status.lumped`). The headline that a status is the classification the legend's predicates state
is shown to reject them. -/
@[expose]
def Statuses.lumped (S : Statuses) : Statuses := { S with classify := Status.lumped S.classify }

/-- Wrong statuses: `S`, but a row classified by the single glyph before a row had two columns
(`Status.single`). The headlines that a status is the classification the legend's predicates
state, and that each attention and state is the status of some observation, are shown to reject
them. -/
@[expose]
def Statuses.single (S : Statuses) : Statuses := { S with classify := Status.single S.classify }

/-- Wrong statuses: `S`, but `?` the icon of every state. The headline that each state has one
icon is shown to reject them. -/
@[expose]
def Statuses.unknownIcon (S : Statuses) : Statuses := { S with icon := fun _ => '?' }

/-- Wrong statuses: `S`, but each ending shown with the other's icon, a ballot X for a program that
exited 0 and a check mark for one that failed, under a legend that tells them so, each ending's
line its new icon with its own words: statuses consistent with themselves. The headline that a
state a convention gives a glyph has that icon is shown to reject them. -/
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

/-- Wrong statuses: `S`, but a legend that tells each ending's icon with the other's words, the
check mark as a failure and the ballot X as a success. The headline that the legend tells each
glyph with what it means is shown to reject them. -/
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

/-- Wrong statuses: `S`, but a legend that lists the states in the reverse of their order, no answer
first and an error a program declared last, each line its own icon with its own words, under the
`Attention` block as `S` shows it: statuses consistent with themselves, which list each glyph once.
The headline that the legend lists the states in the order `Status.State.listed` gives them is shown
to reject them. -/
@[expose]
def Statuses.legendReordered (S : Statuses) : Statuses :=
  { S with
    legend :=
      "Attention" ::
          [Status.Attention.asked, .unread].map (fun a => Status.legendLine (S.mark a) a.meaning) ++
        "State" ::
          (Status.State.listed.map fun x => Status.legendLine (S.icon x) x.meaning).reverse }

/-- Wrong statuses: `S`, but a summary that is the count of the attentions. The headline that the
summary counts the asks and the unread with their marks is shown to reject them. -/
@[expose]
def Statuses.counting (S : Statuses) : Statuses :=
  { S with summary := fun all => toString all.length }

/-- Wrong statuses: `S`, but one mark for anything since you looked, a bell marked with the dot of
new lines, under a legend and a summary that say so, the bell's line and its count with the dot:
statuses consistent with themselves. The headline that each attention has its own mark is shown to
reject them. -/
@[expose]
def Statuses.oneMark (S : Statuses) : Statuses :=
  { S with
    mark := fun a => if a = .asked then S.mark .unread else S.mark a
    legend :=
      S.legend.map fun line => line.map fun c => if c = S.mark .asked then S.mark .unread else c
    summary := fun attentions =>
      (S.summary attentions).map fun c => if c = S.mark .asked then S.mark .unread else c }

/-- Wrong statuses: `S`, but a session that runs and declares nothing shown with a blank state
column, as no news is a blank attention, under a legend whose line says so: statuses consistent
with themselves. The headline that no mark is an icon is shown to reject them. -/
@[expose]
def Statuses.blankIdle (S : Statuses) : Statuses :=
  { S with
    icon := fun x => if x = .idle then ' ' else S.icon x
    legend :=
      S.legend.map fun line =>
        if line = Status.legendLine (S.icon .idle) Status.State.idle.meaning then
          Status.legendLine ' ' Status.State.idle.meaning
        else line }

/-- Wrong statuses: `S`, but no news marked with a dash, a placeholder in the first column. The
headline that no news is a blank first column is shown to reject them. -/
@[expose]
def Statuses.dashNone (S : Statuses) : Statuses :=
  { S with mark := fun a => if a = .none then '-' else S.mark a }

/-- Wrong statuses: `S`, but porcelain's `paused` read back as no answer, as a reader written
before the paused state reads it. The headline that each state's word reads back as it is shown
to reject them. -/
@[expose]
def Statuses.pausedUnknown (S : Statuses) : Statuses :=
  { S with ofName := fun word => if word = S.name .paused then .unknown else S.ofName word }

/-- Wrong statuses: `S`, but porcelain's `unread` read back as no news, as a reader that knows only
the asks reads it. The headline that each attention's word reads back as it is shown to reject
them. -/
@[expose]
def Statuses.unreadNone (S : Statuses) : Statuses :=
  { S with
    ofAttentionName := fun word =>
      if word = S.attentionName .unread then .none else S.ofAttentionName word }

/-- Wrong listings: `L`, but every row shown unknown with no attention. The headline that a saved
session reads as its ending is shown to reject them. -/
@[expose]
def Listings.unknownRows (L : Listings) : Listings :=
  { L with rowStatus := fun _ => { attention := .none, state := .unknown } }

/-- Wrong listings: `L`, but every row shown idle with no attention. The headline that a daemon
that does not answer reads `?` is shown to reject them. -/
@[expose]
def Listings.idleRows (L : Listings) : Listings :=
  { L with rowStatus := fun _ => { attention := .none, state := .idle } }

/-- Wrong listings: `L`, but a saved session whose program ended read as one that exited 0,
whatever status its end record holds, as a reader that finds the record and reads no further does.
The headline that a saved session reads as its ending is shown to reject them. -/
@[expose]
def Listings.endedOk (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .ended _ => L.rowStatus (.ended 0)
      | row => L.rowStatus row }

/-- Wrong listings: `L`, but a session whose program ended and of which no checkpoint is kept read
as a saved one whose ending nobody saw, with news, though no session is left to look at. The
headline that a status is what its legend declares is shown to reject them. -/
@[expose]
def Listings.recordedUnread (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .recorded status => L.rowStatus (.ended status)
      | row => L.rowStatus row }

/-- Wrong listings: `L`, but a remote row read through its peer's words as a live one, whether or
not the peer lists the session live, so that a session saved on a host shows the state it last
ran in. The headline that a remote row the peer lists as saved reads as a session with no daemon
is shown to reject them. -/
@[expose]
def Listings.peerLive (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .remote _ attention status => L.rowStatus (.remote true attention status)
      | row => L.rowStatus row }

/-- Wrong listings: `L`, but every remote row the peer lists as saved read as one a resume runs
again, `~`, even one whose program the peer says ended. The headline that such a row reads as its
peer's status once the peer says its program ended is shown to reject them. -/
@[expose]
def Listings.remoteSaved (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .remote false attention status =>
        { L.rowStatus (.remote false attention status) with state := .resumable }
      | row => L.rowStatus row }

/-- Wrong listings: `L`, but a live row whose daemon says that a signal to it saved the session read
as a running one, as a listing that takes every answer for a running daemon's does, so that a
session its daemon stopped, to be resumed once the daemon exits, reads as live. The headline that a
row's status is the one its statuses give it is shown to reject them. -/
@[expose]
def Listings.savedRunning (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .live info => L.rowStatus (.live (info.filter fun field => field.1 != "saved"))
      | row => L.rowStatus row }

/-- Wrong listings: `L`, but the cells of a row an attach resumes read without how its program
ended, as a listing that takes every such row for one a reboot interrupted does, so that a session
whose program a signal ended reads `(resumable)` and nothing of the signal. The headline that a
row's cells are those its fields give is shown to reject them. -/
@[expose]
def Listings.endingUntold (L : Listings) : Listings :=
  { L with
    cells := fun info =>
      if info.lookup "state" == some "resumable" then
        L.cells (info.filter fun field => !["signal", "outcome", "exit"].contains field.1)
      else L.cells info }

/-- Wrong listings: `L`, but a row's fields the session's answer as it came. The headline that a
row's fields name its socket is shown to reject them. -/
@[expose]
def Listings.asReplied (L : Listings) : Listings := { L with rowFields := fun _ info => info }

/-- Wrong listings: `L`, but a row's fields its socket's name alone, whatever its session answered,
so that a row loses its title, its program and every other field. The headline that a row's fields
are its name and then its answer's other fields is shown to reject them. -/
@[expose]
def Listings.nameOnly (L : Listings) : Listings :=
  { L with rowFields := fun socketName _ => [("name", socketName)] }

/-- Wrong listings: `L`, but every row a daemon, a checkpoint or an end record speaks for shown
unknown with no attention, as a listing that reads no answer shows it, and only an ended or a
remote row as `L` shows it. The headline that a row's status is the one its statuses give it is
shown to reject them. -/
@[expose]
def Listings.unknownLive (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .ended status => L.rowStatus (.ended status)
      | .remote live attention status => L.rowStatus (.remote live attention status)
      | _ => { attention := .none, state := .unknown } }

/-- Wrong listings: `L`, but a remote row its peer lists live shown unknown, whatever state its
peer reports. The headline that a row's status is the one its statuses give it is shown to reject
them. -/
@[expose]
def Listings.peerUnknown (L : Listings) : Listings :=
  { L with
    rowStatus := fun row =>
      match row with
      | .remote true attention status =>
        { L.rowStatus (.remote true attention status) with state := .unknown }
      | row => L.rowStatus row }

/-- Wrong listings: `L`, but a row's text every value of its fields. The headline that a row's
text reads only the keys a listing shows is shown to reject them. -/
@[expose]
def Listings.everyField (L : Listings) : Listings :=
  { L with rowText := fun _ _ info => info.flatMap fun kv => kv.2.toList }

/-- Wrong listings: `L`, but a caption that is always the description. The headline that the
caption is the title, else the status text, else the description is shown to reject them. -/
@[expose]
def Listings.described (L : Listings) : Listings :=
  { L with caption := fun info => (info.lookup "description").getD "" }

/-- Wrong listings: `L`, but a caption and a program that skip the status text a program gives
through `sd_notify`, as a listing written before linger read it does: the title, else the
description. The headline that the caption is the status text when there is no title is shown to
reject them. -/
@[expose]
def Listings.unstatused (L : Listings) : Listings :=
  { L with
    caption := fun info => L.caption (info.filter fun field => field.1 != "status_text")
    program := fun info => L.program (info.filter fun field => field.1 != "status_text") }

/-- Wrong listings: `L`, but a caption and a program of only the program's words, the title and the
status text, which skip the description an older linger saved. The headline that the caption is
the description when the program gives no words is shown to reject them. -/
@[expose]
def Listings.undescribed (L : Listings) : Listings :=
  { L with
    caption := fun info => L.caption (info.filter fun field => field.1 != "description")
    program := fun info => L.program (info.filter fun field => field.1 != "description") }

/-- Wrong listings: `L`, but a program read without the caption, so that a row shows the
foreground program even when its caption already names it. The headline that a row never shows
its program's command twice is shown to reject them. -/
@[expose]
def Listings.repeatsProgram (L : Listings) : Listings :=
  { L with
    program := fun info =>
      L.program
        (info.filter fun field => !["title", "status_text", "description"].contains field.1) }

/-- Wrong listings: `L`, but a row's program is always empty. The headline that a row's program is
its foreground program unless its caption already names it is shown to reject them. -/
@[expose]
def Listings.programless (L : Listings) : Listings := { L with program := fun _ => "" }

/-- Wrong listings: `L`, but a row's text its columns before its name, by `S`'s glyphs, its name,
each of its characters as `textChar` shows it, and an ellipsis, whatever its width. The headline
that a row's text is no wider than its width is shown to reject them. -/
@[expose]
def Listings.overflowing (S : Statuses) (textChar : Char → Char) (L : Listings) : Listings :=
  { L with
    rowText := fun _ _ info =>
      S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
        ' ' ::
        S.icon (S.ofName ((info.lookup "status").getD "")) ::
        ' ' :: (((info.lookup "name").getD "").toList.map textChar ++ ['…', '…', '…']) }

/-- The columns a character takes alone, as linger draws it (`drawnChar`), as the terminal's
reference measures one character (`Terminal.Vt.Ref.width`): as linger measured a listing's text
before it measured a text as the reference types it, so that a VS16 counts no column and a flag
four. -/
@[expose]
def Listing.summedWidth (c : Char) : Nat := Terminal.Vt.Ref.width (drawnChar c)

/-- The longest start of `cs` that fits `room` columns, each character as wide as
`Listing.summedWidth` says. -/
@[expose]
def Listing.fitSummed : Nat → List Char → List Char
  | _, [] => []
  | room, c :: cs =>
    if Listing.summedWidth c ≤ room then c :: Listing.fitSummed (room - Listing.summedWidth c) cs
    else []

/-- `cs` cut to `room` columns as `Listing.clip` cuts it, but each character as wide as
`Listing.summedWidth` says, summed. -/
@[expose]
def Listing.clipSummed (room : Nat) (cs : List Char) : List Char :=
  if (cs.map Listing.summedWidth).sum ≤ room then cs
  else
    if room = 0 then []
    else ((Listing.fitSummed (room - 1) cs).reverse.dropWhile (· == ' ')).reverse ++ ['…']

/-- `cs` cut to `room` columns as `Listing.clip` cuts it, but at any character: the longest start
that fits as linger draws it (`drawnColumns`), a glyph parted from the characters that join it when
they would not fit, as a cut that never asks where a glyph ends. -/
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

/-- `L`, but a row's text within a width, after its name, cut by `clip` to the room the width
leaves, its name `measure` columns wide. -/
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

/-- Wrong listings: `L`, but a row's text within a width cut after its name, each character as
wide as `Listing.summedWidth` says, summed (`Listing.clipSummed`), as linger cut it before it
measured a text as the reference types it. The headline that a row's text within a width is no
wider than the width, or than its badges and name, is shown to reject them. -/
@[expose]
def Listings.summed (L : Listings) : Listings :=
  Listings.clippedBy Listing.clipSummed (fun cs => (cs.map Listing.summedWidth).sum) L

/-- Wrong listings: `L`, but a row's text within a width cut after its name at any character
(`Listing.clipParted`), a glyph parted from a VS16 or a mark after it. The headline that a row's
text within a width is its text cut after its name to the room the width leaves is shown to reject
them. -/
@[expose]
def Listings.parted (L : Listings) : Listings :=
  Listings.clippedBy Listing.clipParted drawnColumns L

/-- The layout of a view of `rows` as `Listing.Layout.of` lays it out, but each character as wide
as `Listing.summedWidth` says, summed, as linger laid a view out before it measured a text as the
reference types it. -/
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

/-- Wrong listings: `L`, but a row's text within a width cut to it as a whole, its badges and its
name too, as a terminal cuts a line at its edge (`Listing.fit`). The headline that a row's text
begins with its badges and its whole name at every width is shown to reject them. -/
@[expose]
def Listings.cutWhole (L : Listings) : Listings :=
  { L with
    rowText := fun width layout info =>
      match width with
      | some w => Listing.fit w (L.rowText none layout info)
      | none => L.rowText none layout info }

/-- A row's text without its cells: its attention's mark, a space, its state's icon, a space and
its name, by `S`'s glyphs, each of the name's characters as `textChar` shows it. -/
@[expose]
def Listing.bare (S : Statuses) (textChar : Char → Char) (info : List (String × String)) :
    List Char :=
  S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
    ' ' ::
    S.icon (S.ofName ((info.lookup "status").getD "")) ::
    ' ' :: ((info.lookup "name").getD "").toList.map textChar

/-- Wrong listings: `L`, but a row's text within a width only its glyphs and its name
(`Listing.bare`), and a terminal listing of a known width those texts, so that `ls` on a terminal
shows no cell. The headline that a row's text within a width is its text with what follows its
name cut to the room the width leaves is shown to reject them. -/
@[expose]
def Listings.widthBare (S : Statuses) (textChar : Char → Char) (L : Listings) : Listings :=
  { L with
    rowText := fun width layout info =>
      if width.isSome then Listing.bare S textChar info else L.rowText width layout info
    terminalListing := fun paint width rows =>
      if width.isSome then Listing.printed (Listing.bare S textChar) rows
      else L.terminalListing paint width rows }

/-- Wrong listings: `L`, but a row's values joined in one column. The headline that a row's
columns lay out its text is shown to reject them. -/
@[expose]
def Listings.joined (L : Listings) : Listings :=
  { L with columns := fun _ info => [(String.intercalate " " (info.map (·.2))).toList] }

/-- Wrong listings: `L`, but a row's columns with a name longer than its column cut to the column
(`Listing.fit`), while the row's text shows the whole name. The headline that a row's columns lay
out its text is shown to reject them. -/
@[expose]
def Listings.cutName (L : Listings) : Listings :=
  { L with
    columns := fun layout info =>
      (L.columns layout info).set 2
        (Listing.fit layout.nameCol ((L.columns layout info).getD 2 [])) }

/-- Wrong listings: `L`, but a row whose name is wider than its column as linger draws it
(`drawnColumns`) laid out as one column, as a view that gives up on its columns when a name
overflows. The headline that a row's first two columns are its mark and its icon is shown to
reject them. -/
@[expose]
def Listings.overflowJoined (L : Listings) : Listings :=
  { L with
    columns := fun layout info =>
      if drawnColumns ((info.lookup "name").getD "").toList ≤ layout.nameCol then
        L.columns layout info
      else [(L.columns layout info).flatten] }

/-- Wrong listings: `L`, but a row's values in one cell. The headline that a cell reads only its
sources is shown to reject them. -/
@[expose]
def Listings.oneCell (L : Listings) : Listings :=
  { L with cells := fun info => [String.join (info.map (·.2))] }

/-- Wrong listings: `L`, but each cell blanks as wide as it is as linger draws it (`drawnColumns`),
so that a view lays out its columns as before while its cells say nothing of what the columns show.
The headline that each column after the name is its cell, cut and padded to its width, is shown to
reject them. -/
@[expose]
def Listings.blankCells (L : Listings) : Listings :=
  { L with
    cells := fun info =>
      (L.cells info).map fun cell => String.ofList (List.replicate (drawnColumns cell.toList) ' ') }

/-- The fields of `info` but those `keys` names. -/
@[expose]
def Listing.dropKeys (keys : List String) (info : List (String × String)) :
    List (String × String) := info.filter fun field => !keys.contains field.1

/-- `L`, but each row read without the fields `keys` names, in its text, its columns, its cells and
a terminal listing alike, while its caption and its program are `L`'s. -/
@[expose]
def Listings.without (keys : List String) (L : Listings) : Listings :=
  { L with
    terminalListing := fun paint width rows =>
      L.terminalListing paint width (rows.map (Listing.dropKeys keys))
    rowText := fun width layout info => L.rowText width layout (Listing.dropKeys keys info)
    columns := fun layout info => L.columns layout (Listing.dropKeys keys info)
    cells := fun info => L.cells (Listing.dropKeys keys info) }

/-- Wrong listings: `L`, but a row never shows the text of its program's last notification while
the session asks, as a view that reads no `notice` shows it. The headline that a row's cells are
its caption cell, its program, its directory cell, its age cell and its watchers cell, each of its
own fields, is shown to reject them. -/
@[expose]
def Listings.unnoticed (L : Listings) : Listings := L.without ["notice"]

/-- Wrong listings: `L`, but a row never says that the listing's linger does not reach the session's
daemon, as a view that reads no `reach` shows it. The headline that a row's cells are its caption
cell, its program, its directory cell, its age cell and its watchers cell, each of its own fields,
is shown to reject them. -/
@[expose]
def Listings.unreached (L : Listings) : Listings := L.without ["reach"]

/-- Wrong listings: `L`, but a row never shows the program in its terminal's foreground that the
operating system reports, only a peer's command, as a view that reads no `fg` shows it. The
headline that a row's cells are its caption cell, its program, its directory cell, its age cell and
its watchers cell, each of its own fields, is shown to reject them. -/
@[expose]
def Listings.foregroundless (L : Listings) : Listings := L.without ["fg"]

/-- Wrong listings: `L`, but a row never shows its foreground program's directory, as a view that
reads no `fgdir` shows it. The headline that a row's cells are its caption cell, its program, its
directory cell, its age cell and its watchers cell, each of its own fields, is shown to reject
them. -/
@[expose]
def Listings.dirless (L : Listings) : Listings := L.without ["fgdir"]

/-- Wrong listings: `L`, but a row never shows how long ago its session last printed, as a view
that reads no `idle` shows it. The headline that a row's cells are its caption cell, its program,
its directory cell, its age cell and its watchers cell, each of its own fields, is shown to reject
them. -/
@[expose]
def Listings.ageless (L : Listings) : Listings := L.without ["idle"]

/-- Wrong listings: `L`, but a row never shows its watchers, as a view that reads no `clients` shows
it. The headline that a row's cells are its caption cell, its program, its directory cell, its age
cell and its watchers cell, each of its own fields, is shown to reject them. -/
@[expose]
def Listings.unwatched (L : Listings) : Listings := L.without ["clients"]

/-- Wrong listings: `L`, but a row's cells end with a sixth, empty one, which no view shows. The
headline that a row's cells are its caption cell, its program, its directory cell, its age cell and
its watchers cell is shown to reject them. -/
@[expose]
def Listings.extraCell (L : Listings) : Listings :=
  { L with cells := fun info => L.cells info ++ [""] }

/-- Wrong listings: `L`, but in a layout with no column after the name, a row's name column holds a
blank after a name wider than it as linger draws it (`drawnColumns`), which no view shows. The
headline that a row's name column is its name padded to the column's width is shown to reject
them. -/
@[expose]
def Listings.blankAfter (L : Listings) : Listings :=
  { L with
    columns := fun layout info =>
      if
          layout.widths = [] ∧
            layout.nameCol < drawnColumns ((info.lookup "name").getD "").toList then
        (L.columns layout info).set 2 ((L.columns layout info).getD 2 [] ++ [' '])
      else L.columns layout info }

/-- A row's text as its columns lay it out, the blanks that pad its last column kept: without a
width all of its columns, and within one the four before its name and the name, then what follows
them cut to the room the width leaves (`Listing.clip`). -/
@[expose]
def Listing.paddedText (columns : Listing.Layout → List (String × String) → List (List Char)) :
    Option Nat → Listing.Layout → List (String × String) → List Char
  | none, layout, info => (columns layout info).flatten
  | some w, layout, info =>
    (columns layout info).flatten.take (4 + ((info.lookup "name").getD "").length) ++
      Listing.clip (w - 4 - drawnColumns ((info.lookup "name").getD "").toList)
        ((columns layout info).flatten.drop (4 + ((info.lookup "name").getD "").length))

/-- Wrong listings: `L`, but a row's text keeps the blanks that pad its last column
(`Listing.paddedText`), and a terminal listing prints those texts (`Listing.printed`), in color or
not, so that each line `ls` prints and each row the chooser shows ends in blanks. The headline that
a row's text is its columns without the blanks at their end is shown to reject them. -/
@[expose]
def Listings.padded (L : Listings) : Listings :=
  { L with
    rowText := Listing.paddedText L.columns
    terminalListing := fun _ width rows =>
      Listing.printed
        (Listing.paddedText L.columns width (Listing.Layout.of L.cells rows width.isSome)) rows }

/-- Wrong listings: `L`, but porcelain as tab-separated values (`Listing.tsv`). The headline that
porcelain is the records, one JSON line each, is shown to reject them. -/
@[expose]
def Listings.tsv (L : Listings) : Listings := { L with porcelain := Listing.tsv }

/-- Wrong listings: `L`, but a row's text an escape. The headline that a row's text is printable
is shown to reject them. -/
@[expose]
def Listings.escapedRow (L : Listings) : Listings := { L with rowText := fun _ _ _ => ['\x1b'] }

/-- Wrong listings: `L`, but a row's text that begins with U+202E RIGHT-TO-LEFT OVERRIDE, which a
terminal that applies the bidirectional algorithm takes as an order to show the rest of the row
reversed. The headline that a row's text is drawable is shown to reject them. -/
@[expose]
def Listings.overridden (L : Listings) : Listings :=
  { L with rowText := fun width layout info => '\u202E' :: L.rowText width layout info }

/-- Wrong listings: `L`, but a terminal listing that resets the terminal. The headline that a
listing is clean is shown to reject them. -/
@[expose]
def Listings.resetting (L : Listings) : Listings :=
  { L with terminalListing := fun _ _ _ => [0x1B, 0x63] }

/-- Wrong listings: `L`, but a terminal listing that prints nothing, so that `ls` shows no session
while sessions run. The headline that a terminal listing prints each row's text, or `no sessions`,
is shown to reject them. -/
@[expose]
def Listings.silent (L : Listings) : Listings := { L with terminalListing := fun _ _ _ => [] }

/-- Wrong listings: `L`, but a terminal listing that prints nothing when it colors, so that `ls`
on a terminal shows no session. The headline that a listing in styles is the plain one with styles
among it is shown to reject them. -/
@[expose]
def Listings.silentInColor (L : Listings) : Listings :=
  { L with
    terminalListing := fun paint width rows =>
      if paint = .colors then [] else L.terminalListing paint width rows }

/-- Wrong listings: `L`, but a terminal listing that prints the plain listing whatever its paint,
so that `ls` on a terminal shows no status in its color. The headline that a listing styles each
row's mark and icon as its paint keeps their styles is shown to reject them. -/
@[expose]
def Listings.plainInColor (L : Listings) : Listings :=
  { L with terminalListing := fun _ width rows => L.terminalListing .plain width rows }

/-- Wrong listings: `L`, but a terminal listing that paints its styles' attributes alone as it
paints no style, so that `ls` under NO_COLOR leaves out the idle state's faint with the colours.
The headline that a listing styles each row's mark and icon as its paint keeps their styles is
shown to reject them. -/
@[expose]
def Listings.faintless (L : Listings) : Listings :=
  { L with
    terminalListing := fun paint =>
      L.terminalListing (if paint = .attributes then .plain else paint) }

/-- Wrong listings: `L`, but a notification that writes its notice as it came, with no OSC 9
around it and nothing taken out of it, so that a notice can reset the terminal. The headline that
a notification is clean is shown to reject them. -/
@[expose]
def Listings.rawNotice (L : Listings) : Listings :=
  { L with notification := fun _ notice => notice.toList.flatMap String.utf8EncodeChar }

/-- Wrong listings: `L`, but a notification that writes nothing, so that another session's ask
reaches no desktop. The headline that a notification is one OSC 9 of the session's name and its
notice is shown to reject them. -/
@[expose]
def Listings.silentNotice (L : Listings) : Listings := { L with notification := fun _ _ => [] }

/-- Wrong listings: `L`, but a notification whose text keeps a bidirectional control of the
session's name or its notice as it came, as a notification did before linger drew each as U+FFFD,
so that a notice's U+202E reverses what a desktop shows after it. The headline that a notification
is one OSC 9 of the session's name and its notice as a title shows text is shown to reject them. -/
@[expose]
def Listings.bidiNotice (L : Listings) : Listings :=
  { L with
    notification := fun name notice =>
      (Piece.notify
          (Terminal.Title.shown s!"{name}: {if notice.isEmpty then "bell" else notice}")).bytes }

/-- Wrong listings: `L`, but a notification whose text is cut at a character to
`Terminal.Title.cap` characters rather than between glyphs, as a notification was through step
563, so that a character may lose the VS16 that makes it an emoji. The headline that a
notification is one OSC 9 of the session's name and its notice as a title shows text is shown to
reject them. -/
@[expose]
def Listings.splitsNotices (L : Listings) : Listings :=
  { L with
    notification := fun name notice =>
      (Piece.notify
          (((s!"{name}: {if notice.isEmpty then "bell" else notice}").toList.take
                Terminal.Title.cap).map
            fun c => drawnChar (Terminal.Render.scrub c))).bytes }

/-- Wrong listings: `L`, but a title whose application's title is cut at a character rather than
between glyphs, as a title was through step 563, so that the first half of a flag may end it. The
headline that a title is its session's name, then its application's title, then its summary is
shown to reject them. -/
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

/-- Wrong listings: `L`, but a title that begins with the attention summary. The headline that a
title keeps its end for the summary is shown to reject them. -/
@[expose]
def Listings.summaryFirst (L : Listings) : Listings :=
  { L with compose := fun session application summary _ => summary ++ session ++ application }

/-- Wrong listings: `L`, but a title that is its attention summary's part alone, so that it names
neither its session nor its application. The headline that a title is its session's name, then its
application's title, then its summary is shown to reject them. -/
@[expose]
def Listings.titleless (L : Listings) : Listings :=
  { L with compose := fun _ _ summary _ => if summary.isEmpty then "" else " · " ++ summary }

/-- Wrong listings: `L`, but a title that shows a bidirectional control of its session's name or of
its application's title as it came, as a title did before linger drew each as `_` in a name and as
U+FFFD in an application's title, so that a program's U+202E reverses the rest of the title, its
attention summary among it. The headline that a title is its session's name, then its
application's title, then its summary is shown to reject them. -/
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

/-- Wrong listings: `L`, but a title's attention that is its attention summary alone, as linger's
titles were before an attached client heard its session's saves, so that a title says nothing of a
save that failed while the session's row says `(save failed)`. The headline that a title's
attention says of its session's saves what its row does is shown to reject them. -/
@[expose]
def Listings.savesUntitled (L : Listings) : Listings :=
  { L with attention := fun summary _ _ => summary }

/-- Wrong listings: `L`, but a title's attention that marks a save that failed or runs late with
the mark of a session that asks, `⚑`, after the summary, as a title that took a failing save for
an ask would, so that one mark means two things. The headline that a title's attention says of its
session's saves what its row does is shown to reject them. -/
@[expose]
def Listings.savesFlagged (L : Listings) : Listings :=
  { L with
    attention := fun summary failed late =>
      if failed || late then (if summary.isEmpty then "⚑" else summary ++ " ⚑") else summary }

/-- Wrong listings: `L`, but alerts in each sample for every session whose ask began after the
client attached (`Alert.everySample`). The headline that an alert fires once per ask is shown to
reject them. -/
@[expose]
def Listings.everySample (L : Listings) : Listings := { L with announce := Alert.everySample }

/-- Wrong listings: `L`, but alerts that name one's own session too (`Alert.withSelf`). The
headline that an alert never names one's own session is shown to reject them. -/
@[expose]
def Listings.withSelf (L : Listings) : Listings := { L with announce := Alert.withSelf }

/-- Wrong listings: `L`, but alerts that tell of the ask before an attach too
(`Alert.beforeAttach`). The headline that an alert never tells of an ask that began before the
client attached is shown to reject them. -/
@[expose]
def Listings.beforeAttach (L : Listings) : Listings := { L with announce := Alert.beforeAttach }

/-- Wrong listings: `L`, but alerts that name a session that asks anew twice, once for its ask and
once more for the ask known before it. The headline that an alert names each session once is
shown to reject them. -/
@[expose]
def Listings.anewTwice (L : Listings) : Listings :=
  { L with
    announce := fun since known current own =>
      L.announce since known current own ++
        (L.announce since known current own).filter fun name => known.any (·.1 == name) }

/-- Wrong listings: `L`, but alerts that name the sessions in the reverse of the listing's order.
The headline that an alert names the sessions in the listing's order is shown to reject them. -/
@[expose]
def Listings.alertsReversed (L : Listings) : Listings :=
  { L with announce := fun since known current own => (L.announce since known current own).reverse }

/-- Wrong listings: `L`, but rows as they arrived (`View.arrival`). The headline that a sort puts
the rows that need attention first is shown to reject them. -/
@[expose]
def Listings.arrival (L : Listings) : Listings := { L with sort := View.arrival }

/-- Wrong listings: `L`, but rows by activity, a working session's before a quiet one's
(`View.byActivity`). The headline that a sort keeps each row's place when no row's attention
changed and every live row stays live is shown to reject them. -/
@[expose]
def Listings.byActivity (L : Listings) : Listings := { L with sort := View.byActivity }

/-- Wrong listings: `L`, but rows that ended above the live ones of their attention
(`View.doneAboveLive`). The headline that no row that ended sits above a live one of its attention
is shown to reject them. -/
@[expose]
def Listings.doneAboveLive (L : Listings) : Listings := { L with sort := View.doneAboveLive }

/-- Wrong listings: `L`, but ended rows above those a resume runs again (`View.endedAboveSaved`).
The headline that a sort orders the rows by attention, then by lifecycle, is shown to reject
them. -/
@[expose]
def Listings.endedAboveSaved (L : Listings) : Listings := { L with sort := View.endedAboveSaved }

/-- Wrong listings: `L`, but a sort that leaves out the rows whose status is unknown, as a view
that hides the sessions whose daemon did not answer. The headline that a sort keeps the rows is
shown to reject them. -/
@[expose]
def Listings.dropsUnknown (L : Listings) : Listings :=
  { L with
    sort := fun {_} status rows =>
      L.sort status (rows.filter fun x => (status x).state != .unknown) }

/-- Wrong listings: `L`, but no name before another. The headline that names compare as a strict
total order is shown to reject them. -/
@[expose]
def Listings.unordered (L : Listings) : Listings := { L with before := fun _ _ => false }

/-- Wrong listings: `L`, but names compared character by character. The headline that names
compare reading numbers by value is shown to reject them. -/
@[expose]
def Listings.lexicographic (L : Listings) : Listings :=
  { L with before := fun a b => decide (a < b) }

/-- Wrong listings: `L`, but a name before itself, as `≤` written where `<` was meant. The headline
that no name comes before itself is shown to reject them. -/
@[expose]
def Listings.reflexiveBefore (L : Listings) : Listings :=
  { L with before := fun a b => a == b || L.before a b }

/-- Wrong listings: `L`, but a shorter name before a longer one, else as `L` orders them, the order
of names by length whose tie-break lost its guard of equal lengths. The headline that names compare
as a transitive order is shown to reject them. -/
@[expose]
def Listings.lengthFirst (L : Listings) : Listings :=
  { L with before := fun a b => decide (a.length < b.length) || L.before a b }

/-- Wrong listings: `L`, but names compared as `L` compares them with a letter after each, so that
a name comes after the longer names it begins: `w1` before `w`. The headline that names compare as
people read them is shown to reject them. -/
@[expose]
def Listings.suffixed (L : Listings) : Listings :=
  { L with before := fun a b => L.before (a ++ "x") (b ++ "x") }

/-- Wrong listings: `L`, but one target left out of any targets, under a count that names none.
The headline that the count of the targets left out is the sum of the counts it names is shown to
reject them. -/
@[expose]
def Listings.shortHidden (L : Listings) : Listings := { L with hidden := fun _ => (1, [("a", 0)]) }

end Linger.Display
