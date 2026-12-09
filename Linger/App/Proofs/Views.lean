module

public import Linger.App.CoreSpec
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Title
import Linger.Display.CoreCode.View
import Linger.Selector.CoreCode.Fetch
import Linger.Selector.CoreCode.Picker
import Linger.Session.CoreCode
import Linger.Selector.Proofs.Fetch
import Linger.Selector.Proofs.Repaint
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Title
import all Linger.Display.Proofs.View
import all Linger.Selector.Proofs.Picker
import all Linger.Session.Proofs.Session

/-! # Each view changes only when its meaning does

`views_stable` states once, as `Linger.App.ViewsStable`, when each view linger shows changes. The
headlines it took the place of are derived here of any parts that meet it, and it is proved of
linger's own. -/

public section

namespace Linger.App

variable {T Row S F : Type} {step : Selector.Picker.State → Selector.Key → Selector.Picker.Outcome}
  {enter :
    Selector.Picker.State →
      List String → Option String → List String → List (String × String) → Selector.Picker.State}
  {relist :
    Selector.Picker.State → Bool → List String → List (String × String) → Selector.Picker.State}
  {frame :
    Selector.Picker.State →
      Selector.Picker.Snapshot →
      (String → Display.Status.Status) → Bool → Bool → Bool → Option Nat → Nat → Nat → List UInt8}
  {frameRows :
    Selector.Picker.State →
      Selector.Picker.Snapshot →
      (String → Display.Status.Status) →
      Bool → Bool → Bool → Option Nat → Nat → Nat → List (List UInt8)}
  {update : List (List UInt8) → List (List UInt8) → List UInt8} {ready : T → Prop}
  {feed : T → List UInt8 → T} {getRow : T → Nat → Row} {colCount rowCount : T → Nat}
  {fetch : Bool → Selector.Picker.Event → Bool} {sessionStep : S → Session.Event → S × List F}
  {seen : S → Session.Seen} {compose : String → String → String → Nat → String}
  {announce :
    Option (List (String × Display.Status.Attention)) →
      List (String × Display.Status.Attention) → String → List String}
  {sort : {α : Type} → (α → Display.Status.Status) → List α → List α}
  {before : String → String → Bool} {allowCreate : Bool} {ops : List Selector.Picker.Op}
  {s : Selector.Picker.State}

/-- **`relist_keeps_rows`, which `views_stable` replaced**: of any views that change only when
their meaning does, at every state a visit reaches, a relisting keeps the order of the rows still
listed and adds the new ones after them, unless it resorts, keeps the query and takes the
descriptions it is given. -/
theorem ViewsStable.relist_keeps_rows
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (reached :
      Selector.Picker.visit step enter relist (Selector.Picker.opening allowCreate) ops = .stay s)
    (resort : Bool) (ordered : List String) (descriptions : List (String × String)) :
    (relist s resort ordered descriptions).candidates =
        (if resort then ordered
        else
          s.candidates.filter (fun t => ordered.contains t) ++
            ordered.filter fun t => !s.candidates.contains t) ∧
      (relist s resort ordered descriptions).query = s.query ∧
      (relist s resort ordered descriptions).descriptions = descriptions :=
  h.1 allowCreate ops s reached resort ordered descriptions

/-- **`enter_returns`, which `views_stable` replaced**: of any views that change only when their
meaning does, at every state a visit reaches, entering keeps the order shown, adds the new rows
after it and keeps the query, with the cursor on the focus when the query is empty and the focus is
listed, and on the first row otherwise. -/
theorem ViewsStable.enter_returns
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (reached :
      Selector.Picker.visit step enter relist (Selector.Picker.opening allowCreate) ops = .stay s)
    (shown : List String) (focus : Option String) (ordered : List String)
    (descriptions : List (String × String)) :
    (enter s shown focus ordered descriptions).candidates =
        shown.filter (fun t => ordered.contains t) ++ ordered.filter (fun t => !shown.contains t) ∧
      (enter s shown focus ordered descriptions).query = s.query ∧
      (∀ t,
        focus = some t →
          s.query = "" →
          t ∈ ordered →
          (enter s shown focus ordered
                  descriptions).candidates[(enter s shown focus ordered descriptions).cursor]? =
            some t) ∧
      ((∀ t, focus = some t → s.query = "" → t ∉ ordered) →
        (enter s shown focus ordered descriptions).cursor = 0) :=
  h.2.1 allowCreate ops s reached shown focus ordered descriptions

/-- **`picker_repaints_changes`, which `views_stable` replaced**: of any views that change only
when their meaning does, at every two states visits reach, written over the first state's frame on
a ready terminal, the update between their rows shows the second state's frame, leaves each row the
two frames share as it was, and costs, for each row that differs, a cursor move and the row. -/
theorem ViewsStable.picker_repaints_changes
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    {createA createB : Bool} {opsA opsB : List Selector.Picker.Op} {sa sb : Selector.Picker.State}
    (reachedA :
      Selector.Picker.visit step enter relist (Selector.Picker.opening createA) opsA = .stay sa)
    (reachedB :
      Selector.Picker.visit step enter relist (Selector.Picker.opening createB) opsB = .stay sb)
    (na nb : Selector.Picker.Snapshot) (fa fb : String → Display.Status.Status)
    (la ca ta lb cb tb : Bool) (aa ab : Option Nat) (v : T) (hv : ready v) :
    (∀ y < rowCount v,
        getRow
            (feed (feed v (frame sa na fa la ca ta aa (colCount v) (rowCount v)))
              (update (frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                (frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
            y =
          getRow (feed v (frame sb nb fb lb cb tb ab (colCount v) (rowCount v))) y) ∧
      (∀ y < rowCount v,
        (frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
            (frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? →
          getRow
              (feed v
                (update (frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                  (frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
              y =
            getRow v y) ∧
      (update (frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
            (frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))).length ≤
        ((List.range (frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v)).length).map fun y =>
            if
                (frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
                  (frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? then
              0
            else
              (Display.digits (y + 1)).length + 5 +
                ((frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]?.getD
                    []).length).sum :=
  h.2.2.1 createA opsA sa reachedA createB opsB sb reachedB na nb fa fb la ca ta lb cb tb aa ab v hv

/-- **`fetch_follows_events`, which `views_stable` replaced**: of any views that change only when
their meaning does, a listing the chooser starts after `events` queries remote hosts exactly when
no listing came before it, or a refresh key came after the last one. -/
theorem ViewsStable.fetch_follows_events
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (events : List Selector.Picker.Event) :
    Selector.Picker.due fetch events = true ↔
      (∀ e ∈ events, e.isKey = true) ∨
        Selector.Picker.Event.key .refresh ∈
          events.reverse.takeWhile Selector.Picker.Event.isKey := h.2.2.2.1 events

/-- **`status_clockless`, which `views_stable` replaced**: of any views that change only when
their meaning does, any run of ticks leaves the status a session has seen as it was. -/
theorem ViewsStable.status_clockless
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (s : S) (times : List Nat) :
    seen (Session.trace sessionStep s (times.map Session.Event.tick)).1 = seen s :=
  h.2.2.2.2.1 s times

/-- **`compose_attention_last`, which `views_stable` replaced**: of any views that change only
when their meaning does, a title is the session and application titles in the room the attention
summary leaves, then the summary. -/
theorem ViewsStable.compose_attention_last
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (session application summary : String) (capacity : Nat) :
    compose session application summary capacity =
      compose session application ""
          (capacity - (if summary.isEmpty then "" else " · " ++ summary).length) ++
        (if summary.isEmpty then "" else " · " ++ summary) :=
  h.2.2.2.2.2.1 session application summary capacity

/-- **`announce_changes`, which `views_stable` replaced**: of any views that change only when
their meaning does, an alert names nothing before there is an earlier listing, and then each
session other than one's own that came to ask since it, once. -/
theorem ViewsStable.announce_changes
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (previous current : List (String × Display.Status.Attention)) (own name : String) :
    announce none current own = [] ∧
      (name ∈ announce (some previous) current own ↔
        name ≠ own ∧
          (name, Display.Status.Attention.asked) ∈ current ∧
          (name, Display.Status.Attention.asked) ∉ previous) ∧
      ((current.map (·.1)).Nodup → (announce (some previous) current own).Nodup) :=
  h.2.2.2.2.2.2.1 previous current own name

/-- **`sort_attention_first`, which `views_stable` replaced**: of any views that change only when
their meaning does, a sort keeps the rows and puts those that need attention first. -/
theorem ViewsStable.sort_attention_first
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    {α : Type} (status : α → Display.Status.Status) (rows : List α) :
    (sort status rows).Perm rows ∧
      ∃ first rest,
        sort status rows = first ++ rest ∧
          (∀ x ∈ first, (status x).attention ≠ .none) ∧ ∀ x ∈ rest, (status x).attention = .none :=
  h.2.2.2.2.2.2.2.1 status rows

/-- **`sort_keeps_place`, which `views_stable` replaced**: of any views that change only when
their meaning does, a sort keeps each row's place when no row's attention changed and every row
that changed stays live. -/
theorem ViewsStable.sort_keeps_place
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    {α : Type} (status status' : α → Display.Status.Status) (rows : List α)
    (same :
      ∀ x ∈ rows,
        status x = status' x ∨
          (status x).attention = (status' x).attention ∧
            ((status x).state = .working ∨
              (status x).state = .paused ∨ (status x).state = .errored ∨ (status x).state = .idle) ∧
            ((status' x).state = .working ∨
              (status' x).state = .paused ∨
              (status' x).state = .errored ∨ (status' x).state = .idle)) :
    sort status rows = sort status' rows := h.2.2.2.2.2.2.2.2.1 status status' rows same

/-- **`sort_live_above_done`, which `views_stable` replaced**: of any views that change only when
their meaning does, a sort puts no row that ended or can only be resumed above a live one of its
attention. -/
theorem ViewsStable.sort_live_above_done
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    {α : Type} (status : α → Display.Status.Status) (rows first rest : List α)
    (split : sort status rows = first ++ rest) (x : α) (above : x ∈ first)
    (ended :
      (status x).state = .exitedOk ∨ (status x).state = .exitedBad ∨ (status x).state = .resumable)
    (y : α) (below : y ∈ rest) (same : (status y).attention = (status x).attention) :
    ¬((status y).state = .errored ∨
        (status y).state = .working ∨ (status y).state = .paused ∨ (status y).state = .idle) :=
  h.2.2.2.2.2.2.2.2.2.1 status rows first rest split x above ended y below same

/-- **`sort_two_keys`, which `views_stable` replaced**: of any views that change only when their
meaning does, a sort keeps the rows and orders them by attention, then lifecycle, then as they were
listed. -/
theorem ViewsStable.sort_two_keys
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    {α : Type} (status : α → Display.Status.Status) (earlier : α → α → Prop) (rows : List α)
    (listed : rows.Pairwise earlier) :
    (sort status rows).Perm rows ∧
      (sort status rows).Pairwise fun a b =>
        Display.View.needs (status a).attention < Display.View.needs (status b).attention ∨
          Display.View.needs (status a).attention = Display.View.needs (status b).attention ∧
            (Display.View.lifecycle (status a).state < Display.View.lifecycle (status b).state ∨
              Display.View.lifecycle (status a).state = Display.View.lifecycle (status b).state ∧
                earlier a b) := h.2.2.2.2.2.2.2.2.2.2.1 status earlier rows listed

/-- **`before_total`, which `views_stable` replaced**: of any views that change only when their
meaning does, names compare as a strict total order. -/
theorem ViewsStable.before_total
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (a b c : String) :
    before a a = false ∧
      (before a b = true → before b c = true → before a c = true) ∧
      (a ≠ b → before a b = true ∨ before b a = true) := h.2.2.2.2.2.2.2.2.2.2.2.1 a b c

/-- **`before_number`, which `views_stable` replaced**: of any views that change only when their
meaning does, names that differ only in a number compare by its value. -/
theorem ViewsStable.before_number
    (h :
      ViewsStable step enter relist frame frameRows update ready feed getRow colCount rowCount fetch
        sessionStep seen compose announce sort before)
    (p q : String) (n m : Nat) (smaller : n < m)
    (hp : ∀ c, p.toList.getLast? = some c → c.isDigit = false)
    (hq : ∀ c, q.toList.head? = some c → c.isDigit = false) :
    before (p ++ toString n ++ q) (p ++ toString m ++ q) = true :=
  h.2.2.2.2.2.2.2.2.2.2.2.2 p q n m smaller hp hq

end Linger.App

end

namespace Linger.App

/-- **Linger's views change only when their meaning does**: its parts meet `ViewsStable`, the
chooser's at every state, so at every state a visit reaches. -/
theorem views_stable_holds :
    ViewsStable Selector.Picker.step Selector.Picker.enter Selector.Picker.relist
      Selector.Picker.frame Selector.Picker.frameRows Selector.Picker.update
      (fun v : Terminal.Vt.Vt =>
        Terminal.Vt.Live Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
            Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable v ∧
          v.atBoundary = true ∧
          v.getModes.insert = false ∧
          v.getModes.wrap = true ∧
          v.getModes.origin = false ∧
          (Terminal.Vt.stick v).top = 0 ∧
          (Terminal.Vt.stick v).bot = v.rowCount - 1 ∧
          (Terminal.Vt.stick v).g0 = false ∧ (Terminal.Vt.stick v).g1 = false)
      Terminal.Vt.Vt.feed Terminal.Vt.Vt.getRow Terminal.Vt.Vt.colCount Terminal.Vt.Vt.rowCount
      Selector.Picker.fetch Session.step Session.State.seen Display.Title.compose
      Display.Alert.announce Display.View.sort Display.View.before :=
  ⟨fun _ _ s _ resort ordered descriptions =>
    Selector.Picker.relist_rows s resort ordered descriptions,
    fun _ _ s _ shown focus ordered descriptions =>
    Selector.Picker.enter_returns s shown focus ordered descriptions,
    fun _ _ sa _ _ _ sb _ na nb fa fb la ca ta lb cb tb aa ab v
      ⟨hv, between, replacing, wraps, absolute, top, bottom, ascii0, ascii1⟩ =>
    Selector.Picker.repaints_changes sa sb na nb fa fb la ca ta lb cb tb aa ab v hv between
      replacing wraps absolute top bottom ascii0 ascii1,
    Selector.Picker.due_fetch_iff, Session.trace_ticks_seen, Display.Title.compose_attention_last,
    fun previous current own name =>
    ⟨Display.Alert.announce_first current own, Display.Alert.mem_announce previous current own name,
      Display.Alert.announce_nodup previous current own⟩,
    fun status rows => by
    obtain ⟨first, rest, split, front, back⟩ := Display.View.sort_attention_first status rows
    exact ⟨Display.View.sort_perm status rows, first, rest, split, front, back⟩,
    Display.View.sort_keeps_place, Display.View.sort_live_above_done,
    fun status earlier rows listed =>
    ⟨Display.View.sort_perm status rows, Display.View.sort_two_keys status earlier rows listed⟩,
    Display.View.before_total, Display.View.before_number⟩

end Linger.App
