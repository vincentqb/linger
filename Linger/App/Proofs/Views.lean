module

public import Linger.App.CoreSpec
public import Linger.Session.WorldSpec
import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Title
import Linger.Display.CoreCode.View
import Linger.Selector.CoreCode.Picker
import Linger.Session.CoreCode
import Linger.Selector.Proofs.Fetch
import Linger.Selector.Proofs.Repaint
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Title
import all Linger.Display.Proofs.View
import all Linger.Selector.Proofs.Picker
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Status

public section

namespace Linger.App

variable {T Row S F : Type} {Sel : Selector.Machine} {ready : T → Prop} {feed : T → List UInt8 → T}
  {getRow : T → Nat → Row} {colCount rowCount : T → Nat}
  {sessionStep : S → Session.Event → S × List F} {seen : S → Session.Seen} {L : Display.Listings}
  {allowCreate : Bool} {ops : List Selector.Picker.Op} {s : Selector.Picker.State}

theorem ViewsStable.relist_keeps_rows
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (reached :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening allowCreate)
          ops =
        .stay s)
    (resort : Bool) (ordered : List String) (descriptions : List (String × String)) :
    (Sel.relist s resort ordered descriptions).candidates =
        (if resort then ordered
        else
          s.candidates.filter (fun t => ordered.contains t) ++
            ordered.filter fun t => !s.candidates.contains t) ∧
      (Sel.relist s resort ordered descriptions).query = s.query ∧
      (Sel.relist s resort ordered descriptions).descriptions = descriptions :=
  let kept := h.1 allowCreate ops s reached resort ordered descriptions
  ⟨kept.1, kept.2.1, kept.2.2.1⟩

theorem ViewsStable.relist_cursor
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (reached :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening allowCreate)
          ops =
        .stay s)
    (resort : Bool) (ordered : List String) (descriptions : List (String × String)) :
    (Sel.relist s resort ordered descriptions).cursor =
      ((Selector.Picker.rows (Sel.relist s resort ordered descriptions)).findIdx? fun item =>
            some item.target ==
              ((Selector.Picker.rows s)[s.cursor]?).map Selector.Picker.Item.target).getD
        (min s.cursor
          ((Selector.Picker.rows (Sel.relist s resort ordered descriptions)).length - 1)) :=
  (h.1 allowCreate ops s reached resort ordered descriptions).2.2.2.2

theorem ViewsStable.relist_allowCreate
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (reached :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening allowCreate)
          ops =
        .stay s)
    (resort : Bool) (ordered : List String) (descriptions : List (String × String)) :
    (Sel.relist s resort ordered descriptions).allowCreate = s.allowCreate :=
  (h.1 allowCreate ops s reached resort ordered descriptions).2.2.2.1

theorem ViewsStable.enter_returns
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (reached :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening allowCreate)
          ops =
        .stay s)
    (shown : List String) (focus : Option String) (ordered : List String)
    (descriptions : List (String × String)) :
    (Sel.enter s shown focus ordered descriptions).candidates =
        shown.filter (fun t => ordered.contains t) ++ ordered.filter (fun t => !shown.contains t) ∧
      (Sel.enter s shown focus ordered descriptions).query = s.query ∧
      (∀ t,
        focus = some t →
          s.query = "" →
          t ∈ ordered →
          (Sel.enter s shown focus ordered
                  descriptions).candidates[(Sel.enter s shown focus ordered descriptions).cursor]? =
            some t) ∧
      ((∀ t, focus = some t → s.query = "" → t ∉ ordered) →
        (Sel.enter s shown focus ordered descriptions).cursor = 0) :=
  let entered := h.2.1 allowCreate ops s reached shown focus ordered descriptions
  ⟨entered.1, entered.2.1, entered.2.2.2.2⟩

theorem ViewsStable.enter_keeps
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (reached :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening allowCreate)
          ops =
        .stay s)
    (shown : List String) (focus : Option String) (ordered : List String)
    (descriptions : List (String × String)) :
    (Sel.enter s shown focus ordered descriptions).descriptions = descriptions ∧
      (Sel.enter s shown focus ordered descriptions).allowCreate = s.allowCreate :=
  let entered := h.2.1 allowCreate ops s reached shown focus ordered descriptions
  ⟨entered.2.2.1, entered.2.2.2.1⟩

theorem ViewsStable.picker_repaints_changes
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    {createA createB : Bool} {opsA opsB : List Selector.Picker.Op} {sa sb : Selector.Picker.State}
    (reachedA :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening createA) opsA =
        .stay sa)
    (reachedB :
      Selector.Picker.visit Sel.step Sel.enter Sel.relist (Selector.Picker.opening createB) opsB =
        .stay sb)
    (na nb : Selector.Picker.Snapshot) (fa fb : String → Display.Status.Status) (la : Bool)
    (ca : Display.Listing.Paint) (ta lb : Bool) (cb : Display.Listing.Paint) (tb : Bool)
    (aa ab : Option Nat) (v : T) (hv : ready v) :
    (∀ y < rowCount v,
        getRow
            (feed (feed v (Sel.frame sa na fa la ca ta aa (colCount v) (rowCount v)))
              (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
            y =
          getRow (feed v (Sel.frame sb nb fb lb cb tb ab (colCount v) (rowCount v))) y) ∧
      (∀ y < rowCount v,
        (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
            (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? →
          getRow
              (feed v
                (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
                  (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))))
              y =
            getRow v y) ∧
      (Sel.update (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))
            (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))).length ≤
        ((List.range (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v)).length).map
            fun y =>
            if
                (Sel.frameRows sa na fa la ca ta aa (colCount v) (rowCount v))[y]? =
                  (Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]? then
              0
            else
              (Display.digits (y + 1)).length + 5 +
                ((Sel.frameRows sb nb fb lb cb tb ab (colCount v) (rowCount v))[y]?.getD
                    []).length).sum :=
  let repaints :=
    h.2.2.1 createA opsA sa reachedA createB opsB sb reachedB na nb fa fb la ca ta lb cb tb aa ab v
      hv
  ⟨repaints.1, repaints.2.1, repaints.2.2.1⟩

theorem ViewsStable.fetch_follows_events
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (events : List Selector.Picker.Event) :
    Selector.Picker.due Sel.fetch events = true ↔
      (∀ e ∈ events, e.isKey = true) ∨
        Selector.Picker.Event.key .refresh ∈
          events.reverse.takeWhile Selector.Picker.Event.isKey := h.2.2.2.1 events

theorem ViewsStable.status_clockless
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) (s : S)
    (times : List Nat) :
    seen (Session.trace sessionStep s (times.map Session.Event.tick)).1 = seen s :=
  h.2.2.2.2.1 s times

theorem ViewsStable.compose_attention_last
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (session application summary : String) (capacity : Nat) :
    L.compose session application summary capacity =
      L.compose session application ""
          (capacity - (if summary.isEmpty then "" else " · " ++ summary).length) ++
        (if summary.isEmpty then "" else " · " ++ summary) :=
  h.2.2.2.2.2.1 session application summary capacity

theorem ViewsStable.announce_changes
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) (since : Nat)
    (known : List (String × Nat)) (current : List (String × Option Nat)) (own name : String) :
    (name ∈ L.announce since known current own ↔
        name ≠ own ∧
          ∃ start,
            (name, some start) ∈ current ∧
              since < start ∧ ∀ before, (name, before) ∈ known → before < start) ∧
      ((current.map (·.1)).Nodup → (L.announce since known current own).Nodup) ∧
      (L.announce since known current own).Sublist (current.map (·.1)) :=
  h.2.2.2.2.2.2.1 since known current own name

theorem ViewsStable.before_attach_untold
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L)
    (read : Nat → Nat → Nat) (shared : Session.Clock.Shared read) (client attached : Nat)
    (known : List (String × Nat)) (current : List (String × Option Nat)) (own name : String)
    (dated :
      ∀ start,
        (name, some start) ∈ current →
          ∃ daemon asked, asked ≤ attached ∧ read daemon asked = start) :
    name ∉ L.announce (read client attached) known current own := by
  intro told
  obtain ⟨_, start, listed, after, _⟩ :=
    (h.announce_changes (read client attached) known current own name).1.1 told
  obtain ⟨daemon, asked, early, rfl⟩ := dated start listed
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le after (shared daemon client asked attached early))

theorem ViewsStable.sort_attention_first
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) {α : Type}
    (status : α → Display.Status.Status) (rows : List α) :
    (L.sort status rows).Perm rows ∧
      ∃ first rest,
        L.sort status rows = first ++ rest ∧
          (∀ x ∈ first, (status x).attention ≠ .none) ∧ ∀ x ∈ rest, (status x).attention = .none :=
  h.2.2.2.2.2.2.2.1 status rows

theorem ViewsStable.sort_keeps_place
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) {α : Type}
    (status status' : α → Display.Status.Status) (rows : List α)
    (same :
      ∀ x ∈ rows,
        status x = status' x ∨
          (status x).attention = (status' x).attention ∧
            ((status x).state = .working ∨
              (status x).state = .paused ∨ (status x).state = .errored ∨ (status x).state = .idle) ∧
            ((status' x).state = .working ∨
              (status' x).state = .paused ∨
              (status' x).state = .errored ∨ (status' x).state = .idle)) :
    L.sort status rows = L.sort status' rows := h.2.2.2.2.2.2.2.2.1 status status' rows same

theorem ViewsStable.sort_live_above_done
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) {α : Type}
    (status : α → Display.Status.Status) (rows first rest : List α)
    (split : L.sort status rows = first ++ rest) (x : α) (above : x ∈ first)
    (ended :
      (status x).state = .exitedOk ∨ (status x).state = .exitedBad ∨ (status x).state = .resumable)
    (y : α) (below : y ∈ rest) (same : (status y).attention = (status x).attention) :
    ¬((status y).state = .errored ∨
        (status y).state = .working ∨ (status y).state = .paused ∨ (status y).state = .idle) :=
  h.2.2.2.2.2.2.2.2.2.1 status rows first rest split x above ended y below same

theorem ViewsStable.sort_two_keys
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) {α : Type}
    (status : α → Display.Status.Status) (earlier : α → α → Prop) (rows : List α)
    (listed : rows.Pairwise earlier) :
    (L.sort status rows).Perm rows ∧
      (L.sort status rows).Pairwise fun a b =>
        Display.View.needs (status a).attention < Display.View.needs (status b).attention ∨
          Display.View.needs (status a).attention = Display.View.needs (status b).attention ∧
            (Display.View.lifecycle (status a).state < Display.View.lifecycle (status b).state ∨
              Display.View.lifecycle (status a).state = Display.View.lifecycle (status b).state ∧
                earlier a b) := h.2.2.2.2.2.2.2.2.2.2.1 status earlier rows listed

theorem ViewsStable.before_total
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) (a b c : String) :
    L.before a a = false ∧
      (L.before a b = true → L.before b c = true → L.before a c = true) ∧
      (a ≠ b → L.before a b = true ∨ L.before b a = true) := h.2.2.2.2.2.2.2.2.2.2.2.1 a b c

theorem ViewsStable.before_number
    (h : ViewsStable Sel ready feed getRow colCount rowCount sessionStep seen L) (p q : String)
    (n m : Nat) (smaller : n < m) (hp : ∀ c, p.toList.getLast? = some c → c.isDigit = false)
    (hq : ∀ c, q.toList.head? = some c → c.isDigit = false) :
    L.before (p ++ toString n ++ q) (p ++ toString m ++ q) = true :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 p q n m smaller hp hq

end Linger.App

end

namespace Linger.App

theorem views_stable_holds :
    ViewsStable Selector.impl
      (fun v : Terminal.Vt.Vt =>
        (Terminal.Vt.Live Terminal.Vt.Vt.init Terminal.Vt.Vt.feed Terminal.Vt.Vt.resize
              Terminal.Vt.Vt.quiesce Terminal.Vt.Vt.Decodable v ∧
            v.getModes.insert = false ∧ v.getModes.wrap = true) ∧
          v.atBoundary = true ∧
          (Terminal.Vt.stick v).top = 0 ∧
          (Terminal.Vt.stick v).bot = v.rowCount - 1 ∧
          (Terminal.Vt.stick v).g0 = false ∧ (Terminal.Vt.stick v).g1 = false)
      Terminal.Vt.Vt.feed Terminal.Vt.Vt.getRow Terminal.Vt.Vt.colCount Terminal.Vt.Vt.rowCount
      Session.step Session.State.seen Display.listing :=
  ⟨fun _ _ s _ resort ordered descriptions =>
    let kept := Selector.Picker.relist_rows s resort ordered descriptions
    ⟨kept.1, kept.2.1, kept.2.2, Selector.Picker.relist_allowCreate s resort ordered descriptions,
      Selector.Picker.relist_cursor s resort ordered descriptions⟩,
    fun _ _ s _ shown focus ordered descriptions =>
    let returned := Selector.Picker.enter_returns s shown focus ordered descriptions
    let keeps := Selector.Picker.enter_keeps s shown focus ordered descriptions
    ⟨returned.1, returned.2.1, keeps.1, keeps.2, returned.2.2⟩,
    fun _ _ sa _ _ _ sb _ na nb fa fb la ca ta lb cb tb aa ab v
      ⟨⟨hv, replacing, wraps⟩, between, top, bottom, ascii0, ascii1⟩ =>
    let repaints :=
      Selector.Picker.repaints_changes sa sb na nb fa fb la ca ta lb cb tb aa ab v hv between
        replacing wraps top bottom ascii0 ascii1
    ⟨repaints.1, repaints.2.1, repaints.2.2,
      Selector.Picker.frame_rows sb nb fb lb cb tb ab v.colCount v.rowCount⟩,
    Selector.Picker.due_fetch_iff, Session.trace_ticks_seen, Display.Title.compose_attention_last,
    fun since known current own name =>
    ⟨Display.Alert.mem_announce since known current own name,
      Display.Alert.announce_nodup since known current own,
      Display.Alert.announce_sublist since known current own⟩,
    fun status rows => by
    obtain ⟨first, rest, split, front, back⟩ := Display.View.sort_attention_first status rows
    exact ⟨Display.View.sort_perm status rows, first, rest, split, front, back⟩,
    Display.View.sort_keeps_place, Display.View.sort_live_above_done,
    fun status earlier rows listed =>
    ⟨Display.View.sort_perm status rows, Display.View.sort_two_keys status earlier rows listed⟩,
    Display.View.before_total, Display.View.before_number, Selector.Picker.hold_keeps,
    Display.Alert.notification_eq, Display.Title.compose_eq, fun _ _ _ => rfl, rfl⟩

end Linger.App
