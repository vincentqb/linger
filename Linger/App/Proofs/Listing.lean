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
import Linger.Display.Proofs.Record
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Porcelain
import Linger.App.CoreCode.Json
import all Linger.App.Proofs.Json

public section

namespace Linger.App

variable {V : Type} {L : Display.Listings} {S : Display.Statuses} {textChar : Char → Char}
  {J : Serve.Json} {Sel : Selector.Machine} {T : Target.Targets} {I : Import.Importer V}

theorem ListingExact.rowFields_name (h : ListingExact L S textChar J Sel T I) (socketName : String)
    (info : List (String × String)) :
    (L.rowFields socketName info).lookup "name" = some socketName := by
  rw [h.1 socketName info]
  simp

theorem ListingExact.rowText_sources (h : ListingExact L S textChar J Sel T I) (width : Option Nat)
    (layout : Display.Listing.Layout) (info info' : List (String × String))
    (same : ∀ key ∈ Display.Listing.sources, info.lookup key = info'.lookup key) :
    L.rowText width layout info = L.rowText width layout info' := h.2.1 width layout info info' same

theorem ListingExact.caption_precedence (h : ListingExact L S textChar J Sel T I)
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

theorem ListingExact.rowText_fits (h : ListingExact L S textChar J Sel T I) (width : Option Nat)
    (layout : Display.Listing.Layout) (info : List (String × String)) :
    (S.mark (S.ofAttentionName ((info.lookup "attention").getD "")) ::
          ' ' ::
          S.icon (S.ofName ((info.lookup "status").getD "")) ::
          ' ' :: ((info.lookup "name").getD "").toList.map (Display.drawnText textChar) <+:
        L.rowText width layout info) ∧
      ∀ w,
        width = some w →
          Display.drawnColumns (L.rowText width layout info) ≤
            max w (4 + Display.drawnColumns ((info.lookup "name").getD "").toList) :=
  h.2.2.2.1 width layout info

theorem ListingExact.columns_aligned (h : ListingExact L S textChar J Sel T I)
    (layout : Display.Listing.Layout) (info : List (String × String)) :
    (∃ blanks : List Char,
        (∀ c ∈ blanks, c = ' ') ∧
          (L.columns layout info).flatten = L.rowText none layout info ++ blanks) ∧
      (Display.drawnColumns ((info.lookup "name").getD "").toList ≤ layout.nameCol →
        ∀ k,
          Display.drawnColumns ((L.columns layout info).take k).flatten =
            (layout.spans.take k).sum) := h.2.2.2.2.1 layout info

theorem ListingExact.cells_sources (h : ListingExact L S textChar J Sel T I) (i : Nat)
    (info info' : List (String × String))
    (same : ∀ key ∈ Display.Listing.cellSources.getD i [], info.lookup key = info'.lookup key) :
    (L.cells info)[i]? = (L.cells info')[i]? := h.2.2.2.2.2.1 i info info' same

theorem ListingExact.porcelain_records (h : ListingExact L S textChar J Sel T I)
    (rows : List (List (String × String))) :
    J.records rows =
        rows.map
          (fun row =>
            Display.Listing.Record.ofRow
              (row.map fun field => (field.1.map textChar, field.2.map textChar))) ∧
      L.porcelain rows =
        String.join
          ((J.records rows).map fun record =>
            ExactJSON.write (ExactJSON.toValue record) ++ "\n") := h.2.2.2.2.2.2.1 rows

theorem ListingExact.chooser_same_list (h : ListingExact L S textChar J Sel T I)
    (rows : List (List (String × String)))
    (named : ∀ record ∈ J.records rows, T.targetValid (Serve.Record.key record) = true)
    (distinct : ((J.records rows).map Serve.Record.key).Nodup) :
    ∃ snapshot,
      Sel.parseSnapshot (L.porcelain rows) = .ok snapshot ∧
        snapshot.candidates = (J.records rows).map Serve.Record.key ∧
        ∀ record ∈ J.records rows,
          Sel.row snapshot (Serve.Record.key record) = Display.Listing.Record.fields record :=
  h.2.2.2.2.2.2.2.1 rows named distinct

theorem ListingExact.dismiss_hides (h : ListingExact L S textChar J Sel T I)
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

theorem ListingExact.row_pair (h : ListingExact L S textChar J Sel T I)
    (layout : Display.Listing.Layout) (info : List (String × String)) :
    (∀ a s, ∃ o, S.classify o = { attention := a, state := s }) ∧
      (L.columns layout info).take 2 =
        [[S.mark (S.ofAttentionName ((info.lookup "attention").getD "")), ' '],
          [S.icon (S.ofName ((info.lookup "status").getD "")), ' ']] :=
  ⟨h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1 layout info⟩

theorem ListingExact.rowStatus_ofRow (h : ListingExact L S textChar J Sel T I)
    (row : Display.Listing.Row) : L.rowStatus row = S.ofRow row := h.2.2.2.2.2.2.2.2.2.2.2.1 row

theorem ListingExact.terminalListing_printed (h : ListingExact L S textChar J Sel T I)
    (width : Option Nat) (rows : List (List (String × String))) :
    L.terminalListing .plain width rows =
      Display.Listing.printed
        (L.rowText width (Display.Listing.Layout.of L.cells rows width.isSome))
        rows := (h.2.2.2.2.2.2.2.2.2.2.2.2.1 width rows).1

theorem ListingExact.terminalListing_unstyled (h : ListingExact L S textChar J Sel T I)
    (paint : Display.Listing.Paint) (width : Option Nat) (rows : List (List (String × String))) :
    Display.unstyled (L.terminalListing paint width rows) = L.terminalListing .plain width rows :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.1 width rows).2 paint

end Linger.App

end

namespace Linger.App

theorem listing_exact_holds :
    ListingExact Display.listing Display.status Terminal.Render.textChar Serve.json Selector.impl
      Target.impl Import.impl := by
  rw [ListingExact, Serve.json_records]
  exact
    ⟨Display.Listing.rowFields_eq, Display.Listing.rowText_sources, fun info =>
      ⟨rfl, (Display.Listing.caption_precedence info).2.2.2⟩, fun width layout info =>
      ⟨Display.Listing.rowText_head width layout info, fun w chosen =>
        chosen ▸ Display.Listing.rowText_width w layout info⟩,
      Display.Listing.columns_aligned, Display.Listing.cells_sources, fun rows =>
      ⟨rfl, Display.Listing.jsonLines_eq _⟩, Selector.Picker.porcelain_read,
      fun saved later pane panes kept => by
      obtain ⟨sockets, checkpoints, endings, unlisted⟩ :=
        Import.Resurrect.dismiss_hides saved later pane panes kept
      exact ⟨sockets, checkpoints, rfl, rfl, endings, unlisted⟩, Display.Status.reachable,
      fun _ _ => rfl, Display.Listing.rowStatus_ofRow, fun width rows =>
      ⟨Display.terminalListing_printed width rows, fun paint =>
        Display.terminalListing_unstyled paint width rows⟩,
      fun _ => rfl, Display.Listing.rowText_within, Display.Listing.columns_cells, fun _ => rfl,
      fun _ _ => rfl, Display.Listing.rowText_columns, Display.terminalListing_styled⟩

end Linger.App
