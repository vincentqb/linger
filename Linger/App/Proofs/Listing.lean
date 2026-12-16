module

public import Linger.App.CoreSpec
import all Linger.App.CoreCode.Serve
import Linger.Display.CoreCode.Listing
import Linger.Display.CoreCode.Status
import all Linger.Import.CoreCode.Resurrect
import Linger.Selector.CoreCode.Picker
import Linger.Target.CoreCode.Remote
import Terminal.CoreCode.Render
import Terminal.CoreCode.Vt
import Linger.Display.Proofs.Clean
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Porcelain
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json

/-! # Each listing shows exactly its records' fields

`listing_exact` states once, as `Linger.App.ListingExact`, what each listing shows. The headlines it
took the place of are derived here of any parts that meet it, and it is proved of linger's own. -/

public section

namespace Linger.App

variable {V : Type} {L : Display.Listings} {S : Display.Statuses} {textChar : Char → Char}
  {charWidth : Char → Nat} {J : Serve.Json} {encodeLines : Array Serve.Record → String}
  {Sel : Selector.Machine} {T : Target.Targets} {I : Import.Importer V}

/-- **`rowFields_name`, which `listing_exact` replaced**: of any parts whose listings are exact, a
row's fields name its socket. -/
theorem ListingExact.rowFields_name (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (socketName : String) (info : List (String × String)) :
    (L.rowFields socketName info).lookup "name" = some socketName := by
  rw [h.1 socketName info]
  simp

/-- **`rowText_sources`, which `listing_exact` replaced**: of any parts whose listings are exact, a
row's text reads only the keys a listing shows. -/
theorem ListingExact.rowText_sources (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (width : Option Nat) (layout : Display.Listing.Layout) (info info' : List (String × String))
    (same : ∀ key ∈ Display.Listing.sources, info.lookup key = info'.lookup key) :
    L.rowText width layout info = L.rowText width layout info' := h.2.1 width layout info info' same

/-- **`caption_precedence`, which `listing_exact` replaced**: of any parts whose listings are exact,
the caption is the title, else the status text, else the description, and never holds the
program's command. -/
theorem ListingExact.caption_precedence
    (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (info : List (String × String)) :
    ((info.lookup "title").getD "" ≠ "" → L.caption info = (info.lookup "title").getD "") ∧
      ((info.lookup "title").getD "" = "" →
        (info.lookup "status_text").getD "" ≠ "" →
        L.caption info = (info.lookup "status_text").getD "") ∧
      ((info.lookup "title").getD "" = "" →
        (info.lookup "status_text").getD "" = "" →
        L.caption info = (info.lookup "description").getD "") ∧
      (L.program info = "" ∨
        ¬(Display.Listing.command (L.program info)).toList <:+: (L.caption info).toList) := by
  obtain ⟨caption, program⟩ := h.2.2.1 info
  obtain ⟨titled, statused, described, -⟩ := Display.Listing.caption_precedence info
  refine ⟨?_, ?_, ?_, program⟩ <;> rw [caption]
  · exact titled
  · exact statused
  · exact described

/-- **`rowText_fits`, which `listing_exact` replaced**: of any parts whose listings are exact, a
row's text begins with its mark, its icon and its name, and is no wider than its width, or the four
columns before its name and the name. -/
theorem ListingExact.rowText_fits (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (width : Option Nat) (layout : Display.Listing.Layout) (info : List (String × String)) :
    (S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
          ' ' ::
          S.icon (S.ofName ((info.lookup "status").getD "")) ::
          ' ' :: ((info.lookup "name").getD "").toList.map (Display.drawnText textChar) <+:
        L.rowText width layout info) ∧
      ∀ w,
        width = some w →
          ((L.rowText width layout info).map (Display.drawnWidth charWidth)).sum ≤
            max w
              (4 +
                (((info.lookup "name").getD "").toList.map (Display.drawnWidth charWidth)).sum) :=
  h.2.2.2.1 width layout info

/-- **`columns_aligned`, which `listing_exact` replaced**: of any parts whose listings are exact, a
row's columns lay out its text, padded with blanks, each as wide as its span when the name fits its
column. -/
theorem ListingExact.columns_aligned (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (layout : Display.Listing.Layout) (info : List (String × String)) :
    (∃ blanks : List Char,
        (∀ c ∈ blanks, c = ' ') ∧
          (L.columns layout info).flatten = L.rowText none layout info ++ blanks) ∧
      ((((info.lookup "name").getD "").toList.map (Display.drawnWidth charWidth)).sum ≤
          layout.nameCol →
        (L.columns layout info).map (fun part => (part.map (Display.drawnWidth charWidth)).sum) =
          layout.spans) := h.2.2.2.2.1 layout info

/-- **`cells_sources`, which `listing_exact` replaced**: of any parts whose listings are exact, a cell
reads only its sources. -/
theorem ListingExact.cells_sources (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (i : Nat) (info info' : List (String × String))
    (same : ∀ key ∈ Display.Listing.cellSources.getD i [], info.lookup key = info'.lookup key) :
    (L.cells info)[i]? = (L.cells info')[i]? := h.2.2.2.2.2.1 i info info' same

/-- **`porcelain_records`, which `listing_exact` replaced**: of any parts whose listings are exact,
`serve`'s records are the rows' fields, each character as a listing shows it, and porcelain is
those records, one JSON line each. -/
theorem ListingExact.porcelain_records
    (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (rows : List (List (String × String))) :
    J.records rows =
        rows.map
          (fun row =>
            Display.Listing.Record.ofRow
              (row.map fun field => (field.1.map textChar, field.2.map textChar))) ∧
      L.porcelain rows = encodeLines (J.records rows).toArray := h.2.2.2.2.2.2.1 rows

/-- **`chooser_same_list`, which `listing_exact` replaced**: of any parts whose listings are exact,
the chooser reads from porcelain the targets of the records and each one's fields, when each
record's key is a target and no two are the same. -/
theorem ListingExact.chooser_same_list
    (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (rows : List (List (String × String)))
    (named : ∀ record ∈ J.records rows, T.targetValid (Serve.Record.key record) = true)
    (distinct : ((J.records rows).map Serve.Record.key).Nodup) :
    ∃ snapshot,
      Sel.parseSnapshot (L.porcelain rows) = .ok snapshot ∧
        snapshot.candidates = (J.records rows).map Serve.Record.key ∧
        ∀ record ∈ J.records rows,
          Sel.row snapshot (Serve.Record.key record) = Display.Listing.Record.fields record :=
  h.2.2.2.2.2.2.2.1 rows named distinct

/-- **`dismiss_hides`, which `listing_exact` replaced**: of any parts whose listings are exact, a
pane's dismissal records the pane's end and touches no socket or checkpoint, and a later listing
that keeps that end does not show the pane. -/
theorem ListingExact.dismiss_hides (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (saved later : Session.Records) (pane : Import.Resurrect.Pane)
    (panes : List Import.Resurrect.Pane)
    (kept : ∀ name ∈ (I.dismiss saved pane.name).endings, name ∈ later.endings) :
    (I.dismiss saved pane.name).sockets = saved.sockets ∧
      (I.dismiss saved pane.name).checkpoints = saved.checkpoints ∧
      (∀ name,
        name ∈ (I.dismiss saved pane.name).endings ↔ name = pane.name ∨ name ∈ saved.endings) ∧
      pane ∉ I.listed later panes := by
  obtain ⟨sockets, checkpoints, -, -, endings, unlisted⟩ :=
    h.2.2.2.2.2.2.2.2.1 saved later pane panes kept
  exact ⟨sockets, checkpoints, endings, unlisted⟩

/-- **`row_pair`, which `listing_exact` replaced**: of any parts whose listings are exact, each
attention and state is the status of some observation, and a row's first two columns are its mark
and its icon, each with a blank. -/
theorem ListingExact.row_pair (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (layout : Display.Listing.Layout) (info : List (String × String)) :
    (∀ a s, ∃ o, S.classify o = { attention := a, state := s }) ∧
      (L.columns layout info).take 2 =
        [[S.mark (S.ofAttentionName ((info.lookup "attention").getD "")), ' '],
          [S.icon (S.ofName ((info.lookup "status").getD "")), ' ']] :=
  ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1 layout info⟩

/-- Of any parts whose listings are exact, a row's status is the one its statuses give it, by where
it came from. -/
theorem ListingExact.rowStatus_ofRow (h : ListingExact L S textChar charWidth J encodeLines Sel T I)
    (row : Display.Listing.Row) : L.rowStatus row = S.ofRow row := h.2.2.2.2.2.2.2.2.2.2.2.1 row

/-- Of any parts whose listings are exact, a plain terminal listing prints each row's text in the
view's layout, on a line of its own, or `no sessions` when there is no row. -/
theorem ListingExact.terminalListing_printed
    (h : ListingExact L S textChar charWidth J encodeLines Sel T I) (width : Option Nat)
    (rows : List (List (String × String))) :
    L.terminalListing .plain width rows =
      Display.Listing.printed
        (L.rowText width
          (Display.Listing.Layout.of (Display.drawnWidth charWidth) L.cells rows width.isSome))
        rows := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 width rows).1

/-- Of any parts whose listings are exact, a terminal listing in any paint, without its styles, is
the plain listing. -/
theorem ListingExact.terminalListing_unstyled
    (h : ListingExact L S textChar charWidth J encodeLines Sel T I) (paint : Display.Listing.Paint)
    (width : Option Nat) (rows : List (List (String × String))) :
    Display.unstyled (L.terminalListing paint width rows) = L.terminalListing .plain width rows :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.1 width rows).2 paint

end Linger.App

end

namespace Linger.App

/-- **Each listing shows exactly its records' fields**: linger's listing parts and its chooser,
`Selector.impl`, meet `ListingExact`. -/
theorem listing_exact_holds :
    ListingExact Display.listing Display.status Terminal.Render.textChar Terminal.Vt.charWidth
      Serve.json ExactJSON.encodeLines Selector.impl Target.impl Import.impl := by
  rw [ListingExact, Serve.json_records]
  exact
    ⟨Display.Listing.rowFields_eq, Display.Listing.rowText_sources, fun info =>
      ⟨rfl, (Display.Listing.caption_precedence info).2.2.2⟩, fun width layout info =>
      ⟨Display.Listing.rowText_head width layout info, fun w chosen =>
        chosen ▸ Display.Listing.rowText_width w layout info⟩,
      Display.Listing.columns_aligned, Display.Listing.cells_sources, fun _ => ⟨rfl, rfl⟩,
      Selector.Picker.porcelain_read, fun saved later pane panes kept => by
      obtain ⟨sockets, checkpoints, endings, unlisted⟩ :=
        Import.Resurrect.dismiss_hides saved later pane panes kept
      exact ⟨sockets, checkpoints, rfl, rfl, endings, unlisted⟩, Display.Status.reachable,
      fun _ _ => rfl, Display.Listing.rowStatus_ofRow, fun width rows =>
      ⟨Display.terminalListing_printed width rows, fun paint =>
        Display.terminalListing_unstyled paint width rows⟩,
      fun _ => rfl, Display.Listing.rowText_within, Display.Listing.columns_cells, fun _ => rfl,
      fun _ _ => rfl, Display.Listing.rowText_columns, Display.terminalListing_styled⟩

end Linger.App
