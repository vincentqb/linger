module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.Wrong.Serve
import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Screen
import all Linger.App.CoreCode.Serve
import all Linger.App.CoreCode.Screener
import all Linger.App.CoreCode.RemoteClient
import all Linger.App.CoreCode.Codec
import all Linger.App.Proofs.Screener
import all Linger.App.Proofs.RemoteClient
import all Linger.App.Proofs.RemoteTable
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Table
import all Linger.App.Proofs.Hosts
import all Linger.App.Proofs.Stream
import all Linger.App.Proofs.Codec
import all Linger.App.Proofs.Request
import all Linger.App.Proofs.Subscriptions
import Linger.App.Proofs.Readers
import all Terminal.CoreCode.Vt
import all Terminal.CoreCode.Render
import all Linger.Display.CoreCode.Listing

/-! # Subscriptions are exact: what a screener and a remote client get wrong

The refutations behind the kills of `subscriptions_exact` whose wrong part is what `serve` shows of
a terminal (`Screener`) or what linger relays of a host's attach and writes of the keys typed into
it and takes of a host's table (`RemoteClient`), each of the wrong part wrapped around linger's own
and at the input its kill gives: a line of a screen and a run or a frame of a table, at a fresh
terminal of a cell or two, or one fed a sequence; an update of a screen's table and a table's
frame, at the state a clean handshake reaches, of any screener (`SubscriptionsExact.changes_exact`,
`SubscriptionsExact.follows_ready`); a log, of one entry and a cap of none; a remote attach, of a
stream of one update or of none; and a remote table, of an update of a blank frame or of one of
1001 rows, or of a refused answer of its request (`Remote.tables`). -/

namespace Linger.App.Serve

open ExactJSON (Value)
open Terminal

/-- linger's connection is ready, in the protocol version it speaks, once a clean handshake
ends. -/
theorem ready_cleanHandshake :
    impl.phase (reach impl.init impl.step cleanHandshake) = .ready protocolVersion := by
  show State.phase (reach State.init step cleanHandshake) = _
  rw [reach_cleanHandshake]
  rfl

section

variable {V : Type} {live : V → Prop} {screenText : V → List UInt8} {rowCount : V → Nat}
  {getRow : V → Nat → Vt.Row} {cursorPos : V → Nat × Nat} {getModes : V → Vt.Modes}
  {windowTitle : V → String} {textChar : Char → Char} {rowText : Vt.Row → List UInt8} {J : Json}
  {C : Cli} {Sc : Screener V} {R : RemoteClient} {colCount : V → Nat}
  {utf8s : List Char → List UInt8} {trim : List Char → List Char} {P : Table.Peer.Machine}
  {fields : Linger.Session.Ending → List (String × String)}

/-- Of any parts whose subscriptions are exact with linger's connection, every update a screen's
table sends is exact, from any screen to any other, as it is at the state a clean handshake
reaches. -/
theorem SubscriptionsExact.changes_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText impl J C Sc R colCount utf8s trim P fields)
    (told latest : Screen) : Screen.Exact told latest (Sc.changes told latest) :=
  (h.screen_table_exact cleanHandshake protocolVersion (.integer 1) told latest latest {} .done {}
      ready_cleanHandshake).2.2

/-- Of any parts whose subscriptions are exact with linger's connection, a table follows its screen
at the state a clean handshake reaches. -/
theorem SubscriptionsExact.follows_ready
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText impl J C Sc R colCount utf8s trim P fields) :
    TableFollows State.watching step J.result C.answer C.code textChar J.records fields Sc.frames
      Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored
      (reach State.init step cleanHandshake) :=
  h.table_follows cleanHandshake protocolVersion ready_cleanHandshake

end

/-! ## A screen's lines -/

/-- A screen rendered without its last line holds none of a fresh terminal's one row. -/
theorem Screen.rejects_bottomless :
    (Screen.bottomless Screen.render (Vt.Vt.init 1 1)).lines ≠
      (List.range (Vt.Vt.init 1 1).rowCount).map fun y => Line.of ((Vt.Vt.init 1 1).getRow y) := by
  decide +kernel

/-- A line whose text ends with a line feed is not an empty row as `capture` prints it. -/
theorem Line.rejects_newlined : (Line.newlined Line.of #[]).text ≠ Render.rowText #[] := by
  decide +kernel

/-- A line whose runs carry on over the blanks that end its row covers a blank cell drawn with the
default pen, which `Line.pens` leaves out. -/
theorem Line.rejects_trailingPens :
    Span.expand (Line.trailingPens Line.of #[{}]).spans ≠ Line.pens #[{}] := by decide +kernel

/-- A line whose runs are led by one of no characters holds a run that covers none. -/
theorem Line.rejects_emptyRun : ¬∀ s ∈ (Line.emptyRun Line.of #[]).spans, 0 < s.length :=
  fun long => Nat.lt_irrefl 0 (long _ List.mem_cons_self)

/-- A line with a run of each character holds two runs in turn of one pen, of a row of two
characters drawn with the default pen. -/
theorem Line.rejects_unmerged :
    ¬∀
        pair ∈
          (Line.unmerged Line.of #[{ base := 'a' }, { base := 'a' }]).spans.zip
            (Line.unmerged Line.of #[{ base := 'a' }, { base := 'a' }]).spans.tail,
        pair.1.pen ≠ pair.2.pen := by
  decide +kernel

/-- A screen whose cursor counts from 1 places it past where the terminal has it, of any
terminal. -/
theorem Screen.rejects_oneBased (v : Vt.Vt) :
    (Screen.oneBased Screen.render v).cursor ≠
      { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible } := by
  simp [Screen.oneBased, Screen.render_cursor]

/-- A screen with no window title is not one of a terminal whose program titled it `x`. -/
theorem Screen.rejects_untitled :
    (Screen.untitled Screen.render
          ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07])).title ≠
      ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]).windowTitle.map
        Render.textChar := by
  intro same
  have titled : ((Vt.Vt.init 1 1).feed [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07]).windowTitle = "x" := by
    decide +kernel
  rw [titled] at same
  exact absurd (String.map_eq_empty.mp same.symm) (by decide)

/-! ## A table's runs and frames -/

/-- A grid whose rows and columns are swapped has two rows, of a fresh terminal of two columns and
one row. -/
theorem Table.rejects_transposed :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row
        (Table.transposed Table.render) Table.changes := by
  intro h
  exact
    absurd (congrArg Table.Grid.rows (h (Vt.Vt.init 2 1) #[] 0 none (.init 2 1)).1)
      (by decide +kernel)

/-- Runs that draw every cell with the default pen give a bold cell the default pen. -/
theorem Table.rejects_penless :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.penless
        Table.render Table.changes := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) #[{ pen := { bold := true } }] 0 none (.init 1 1)).2.2.1
      (by decide +kernel)

/-- Runs led by one of no cells hold a run of no cells. -/
theorem Table.rejects_emptySpan :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render
        (Table.emptySpan Table.row) Table.render Table.changes := by
  intro h
  exact (h (Vt.Vt.init 1 1) #[] 0 none (.init 1 1)).2.2.2.1.1 _ List.mem_cons_self rfl

/-- Runs of one cell each hold two runs in turn of one pen, of a row of two characters drawn with
the default pen. -/
theorem Table.rejects_cellRuns :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.cellRuns
        Table.render Table.changes := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) #[{ base := 'a' }, { base := 'a' }] 0 none (.init 1 1)).2.2.2.1.2
      (by decide +kernel)

/-- Runs that draw no pen's blink give a blinking cell a pen without it. -/
theorem Table.rejects_blinkless :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render
        (Table.blinkless Table.row) Table.render Table.changes := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) #[{ pen := { blink := true } }] 0 none (.init 1 1)).2.2.1
      (by decide +kernel)

/-- Grids that hold the modes a terminal starts with lose the application cursor keys of a
terminal fed `ESC [ ? 1 h`. -/
theorem Table.rejects_modeless :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row
        (fun v => { Table.render v with modes := {} }) Table.changes := by
  intro h
  exact
    absurd
      (congrArg (fun g : Table.Grid => g.modes.appCursor)
        (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x3F, 0x31, 0x68]) #[] 0 none
            (.feed (.init 1 1) _)).1)
      (by decide +kernel)

/-- Frames that keep the size of the grid a pane holds have 1001 rows, from a grid that has
them. -/
theorem Table.rejects_heldSize :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row Table.render
        (Table.heldSize Table.changes) := by
  intro h
  have :=
    (h (Vt.Vt.init 1 1) #[] 0
        (some { rows := 1001, cols := 1, lines := [], cursor := ⟨0, 0, true⟩, title := "" })
        (.init 1 1)).2.2.2.2.2.1
  simp [Table.heldSize] at this

/-- Frames with one more column have 1001, of a fresh terminal of 1000. -/
theorem Table.rejects_cursorRoom :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row Table.render
        (Table.cursorRoom Table.changes) := by
  intro h
  exact absurd (h (Vt.Vt.init 1000 1) #[] 0 none (.init 1000 1)).2.2.2.2.2.2.1 (by decide +kernel)

/-- Frames that blank the rows a pane holds below their last carry a row past theirs, from a grid of
two rows to a fresh terminal of one. -/
theorem Table.rejects_clearsBelow :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row Table.render
        (Table.clearsBelow Table.changes) := by
  intro h
  have below :=
    (h (Vt.Vt.init 1 1) #[] 0
          (some { rows := 2, cols := 1, lines := [[], []], cursor := ⟨0, 0, true⟩, title := "" })
          (.init 1 1)).2.2.2.2.2.2.2.1
      (1, []) (by decide +kernel)
  exact absurd below.1 (by decide +kernel)

/-- Frames that write each pen's attributes a bit up write a blinking cell's with a bit serve-table
2 has no attribute for, of a fresh terminal of one cell fed `ESC [ 5 m A`. -/
theorem Table.rejects_shiftedBits :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row Table.render
        (Table.shiftedBits Table.changes) := by
  intro h
  have blinking :=
    (h ((Vt.Vt.init 1 1).feed [0x1B, 0x5B, 0x35, 0x6D, 0x41]) #[] 0 none
          (.feed (.init 1 1) _)).2.2.2.2.2.2.2.1
      (0, [{ pen := ⟨.own, .own, 128⟩, cells := [⟨1, ['A']⟩] }]) (by decide +kernel)
  exact absurd (blinking.2 _ (List.mem_singleton_self _)).1 (by decide)

/-- Frames that write a blank cell with no scalar write a fresh terminal's blank so, a cell
serve-table 2 does not admit. -/
theorem Table.rejects_bareBlanks :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row Table.render
        (Table.bareBlanks Table.changes) := by
  intro h
  have blank :=
    (h (Vt.Vt.init 1 1) #[] 0 none (.init 1 1)).2.2.2.2.2.2.2.1
      (0, [{ pen := ⟨.own, .own, 0⟩, cells := [⟨1, []⟩] }]) (by decide +kernel)
  have := (blank.2 _ (List.mem_singleton_self _)).2 _ (List.mem_singleton_self _)
  simp [Table.Cell.Admitted] at this

/-- Frames numbered one less than asked are not numbered as asked, at any state. -/
theorem table_follows_rejects_zeroBased (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields (Table.zeroBased Table.changes)
        Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored s := by
  intro h
  have :=
    (h (.integer 1) false 0 none
        { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "" } {}
        { grid := { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "" } } .done
        {} none {} (.near {}) [] ⟨"", none⟩).2.2.2.1
  simp [Table.zeroBased] at this

/-- Frames with no window title bring a pane from no grid to one with none, where the latest is
titled `x`, at any state. -/
theorem table_follows_rejects_untitled (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields (Table.untitled Table.changes) Session.Wire.Decoder.feed
        {} Session.Wire.Decoder.errored s := by
  intro h
  have exact :=
    (h (.integer 1) false 0 none
          { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "x" } {}
          { grid := { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "x" } }
          .done {} none {} (.near {}) [] ⟨"", none⟩).2.2.2.2
      rfl (fun _ none_eq => by cases none_eq)
  have := congrArg Table.Grid.title exact.1
  simp [Table.untitled, Table.Grid.apply] at this

/-- Frames that carry each row they replace twice name a row twice, from no grid to one of one row,
at any state. -/
theorem table_follows_rejects_rowsTwice (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields (Table.rowsTwice Table.changes)
        Session.Wire.Decoder.feed {} Session.Wire.Decoder.errored s := by
  intro h
  have exact :=
    (h (.integer 1) false 0 none
          { rows := 1, cols := 1, lines := [[{ pen := ⟨.own, .own, 0⟩, cells := [⟨1, ['a']⟩] }]],
            cursor := ⟨0, 0, true⟩, title := "" }
          {}
          {
            grid :=
              { rows := 1, cols := 1,
                lines := [[{ pen := ⟨.own, .own, 0⟩, cells := [⟨1, ['a']⟩] }]],
                cursor := ⟨0, 0, true⟩, title := "" } }
          .done {} none {} (.near {}) [] ⟨"", none⟩).2.2.2.2
      rfl (fun _ none_eq => by cases none_eq)
  exact absurd exact.2.2 (by decide +kernel)

/-! ## A screen's updates -/

/-- Updates that carry each changed line twice name a line twice, from a screen of no line to one
of one. -/
theorem Screen.rejects_addedTwice :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.addedTwice Screen.changes told latest) :=
  fun h =>
  absurd (h ⟨[], ⟨0, 0, true⟩, ""⟩ ⟨[⟨[0x41], []⟩], ⟨0, 0, true⟩, ""⟩).2.2.2.2.1 (by decide +kernel)

/-- Updates that never name a line that went keep the line a screen lost, from a screen of one line
to one of none. -/
theorem Screen.rejects_neverRemoves :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.neverRemoves Screen.changes told latest) := by
  intro h
  have :=
    ((h ⟨[⟨[0x41], []⟩], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.1 0).mpr (by decide)
  simp [Screen.neverRemoves] at this

/-- Updates that name each line that went twice name a line twice, from a screen of one line to one
of none. -/
theorem Screen.rejects_removedTwice :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.removedTwice Screen.changes told latest) :=
  fun h =>
  absurd (h ⟨[⟨[0x41], []⟩], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.2.1
    (by decide +kernel)

/-- Updates that carry the cursor whether or not it moved carry it when it did not. -/
theorem Screen.rejects_alwaysCursor :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.alwaysCursor Screen.changes told latest) := by
  intro h
  have := (h ⟨[], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.2.2.1
  simp [Screen.alwaysCursor] at this

/-- Updates that carry the title whether or not it changed carry it when it did not. -/
theorem Screen.rejects_alwaysTitle :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.alwaysTitle Screen.changes told latest) := by
  intro h
  have := (h ⟨[], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.2.2.2
  simp [Screen.alwaysTitle] at this

/-! ## A remote attach -/

/-- A relay that writes the bytes of an update in one output writes one too long for a frame, of an
update that carries more bytes than a frame holds. -/
theorem Remote.unsplit_overfull {id : Id} {bytes : List UInt8} {update : Value}
    (carried : Carries id bytes update) (long : Session.Wire.maxPayload < bytes.length) :
    ∃ m ∈ Remote.unsplit Remote.relay id (Remote.output update), ¬m.Fits := by
  have shown : Session.Wire.shown (Remote.relay id (Remote.output update)) ≠ [] := by
    rw [relay_output carried, shown_outputFrames]
    intro empty
    rw [List.append_eq_nil_iff] at empty
    rw [empty.1] at long
    simp at long
  refine ⟨.output (Session.Wire.shown (Remote.relay id (Remote.output update))), ?_, ?_⟩
  · simp [Remote.unsplit, shown]
  · rw [relay_output carried, shown_outputFrames]
    simp only [Session.Wire.Msg.Fits, List.length_append]
    omega

/-- A relay that writes the bytes of an update in one output relays one that does not fit a frame,
of a stream of one update of a byte more than a frame holds. -/
theorem Remote.relays_rejects_unsplit :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays (Remote.unsplit Remote.relay) Remote.keys id stream typed := by
  intro h
  obtain ⟨bytes, long⟩ : ∃ bytes : List UInt8, Session.Wire.maxPayload < bytes.length :=
    ⟨List.replicate (Session.Wire.maxPayload + 1) 0, by simp⟩
  have carried := (Remote.relays (.integer 2) [] bytes).2.2.2
  have fits :=
    ((h (.integer 2) [(Remote.keys (.integer 2) bytes, bytes)] []).1
        (fun update member => by
          rw [List.mem_singleton] at member
          subst member
          exact carried)
        (by simp)).1
  obtain ⟨m, member, unfit⟩ := Remote.unsplit_overfull carried long
  exact unfit (fits m (by simpa using member))

/-- A relay that relays no message that ends an attach does not end one whose update carries
`closed`. -/
theorem Remote.relays_rejects_endless :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays (Remote.endless Remote.relay) Remote.keys id stream typed := by
  intro h
  obtain ⟨m, member, ends⟩ :=
    (h (.integer 2) [] []).2.1 (.tableOf [("closed", .null), ("subscription", .integer 2)])
      (by simp [member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.value])
      (by simp [member?_tableOf, List.lookup])
  simp [Remote.endless, List.mem_filter, ends] at member

/-- Keys written for a null subscription do not name the attach they were typed into. -/
theorem Remote.relays_rejects_unnamed :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays Remote.relay (Remote.unnamed Remote.keys) id stream typed := by
  intro h
  have := (h (.integer 2) [] []).2.2.2.1
  simp [Remote.unnamed, Remote.keys, Keys.json, member?_tableOf, List.lookup,
    ExactJSON.RPC.RequestId.value] at this

/-- Keys written as text, a character of each byte, carry no base64 of the key `a`. -/
theorem Remote.relays_rejects_textKeys :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays Remote.relay Remote.textKeys id stream typed := by
  intro h
  obtain ⟨text, data, decoded⟩ := (h (.integer 2) [] [0x61]).2.2.2.2
  simp [Remote.textKeys, Keys.json, member?_tableOf, List.lookup] at data
  subst data
  revert decoded
  decide

/-! ## A remote table -/

/-- A blank frame of one cell, the first of its table, admitted. -/
theorem Remote.blank : Table.Admits ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩ := by
  unfold Table.Admits
  simp [Terminal.Vt.Ref.Tracking]

/-- The params of an update of the table 2 whose frame has 1001 rows hold no frame serve-table 2
admits: each frame written in them has as many rows. -/
theorem Remote.big_unadmitted :
    ∀ f : Table.Frame,
      Table.Admits f →
        ¬f.WrittenIn
            (Table.update (.integer 2) ⟨1, 1001, 0, [], ⟨0, 0, false⟩, "", {}, {}⟩ none) := by
  intro f admits written
  have size :=
    written ("size", .array #[.integer f.rows, .integer f.cols]) (by simp [Table.Frame.head])
  rw [Table.update_writtenIn (.integer 2) ⟨1, 1001, 0, [], ⟨0, 0, false⟩, "", {}, {}⟩ none
      ("size", .array #[.integer 1001, .integer 0]) (by simp [Table.Frame.head])] at size
  simp at size
  have := admits.1
  omega

/-- A remote client that takes nothing of a host's table gives no grid of its first frame. -/
theorem Remote.tables_rejects_tableless :
    ¬Remote.Tables (RemoteClient.tableless remote).tableRelay (RemoteClient.tableless remote).relay
        (.integer 2) := by
  intro h
  have wrong :=
    h.1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.blank
      (Table.update_writtenIn (.integer 2) _ none)
  simp [RemoteClient.tableless] at wrong

/-- A remote client that applies each frame to no grid loses the row a grid of one cell holds,
which a frame of the grid's size that carries no row keeps. -/
theorem Remote.tables_rejects_freshGrids :
    ¬Remote.Tables (RemoteClient.freshGrids remote).tableRelay
        (RemoteClient.freshGrids remote).relay (.integer 2) := by
  intro h
  have wrong :=
    h.1 (some ⟨1, 1, [[⟨⟨.own, .own, 0⟩, [⟨1, ['a']⟩]⟩]], ⟨0, 0, false⟩, "", {}⟩) _ _ _
      (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.blank
      (Table.update_writtenIn (.integer 2) _ none)
  have right :=
    (Remote.tables (.integer 2)).1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.blank
      (Table.update_writtenIn (.integer 2) _ none)
  simp only [RemoteClient.freshGrids, remote_tableRelay, remote_relay, right] at wrong
  simp [Table.Grid.apply, Table.Grid.base] at wrong

/-- A remote client that reads a frame of more than 1000 rows as one of 1000 gives a grid of a frame
of 1001 rows, which serve-table 2 does not admit. -/
theorem Remote.tables_rejects_uncappedFrames :
    ¬Remote.Tables (RemoteClient.uncappedFrames remote).tableRelay
        (RemoteClient.uncappedFrames remote).relay (.integer 2) := by
  intro h
  have wrong :=
    h.2.1 none _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.big_unadmitted
  have capped :
    Remote.withMember "params" (Remote.withMember "size" Remote.cappedSize)
        (ExactJSON.RPC.notification "session/table/changed"
          (Table.update (.integer 2) ⟨1, 1001, 0, [], ⟨0, 0, false⟩, "", {}, {}⟩ none)) =
      ExactJSON.RPC.notification "session/table/changed"
        (Table.update (.integer 2) ⟨1, 1000, 0, [], ⟨0, 0, false⟩, "", {}, {}⟩ none) := by
    simp [withMember_tableOf, ExactJSON.RPC.notification, Table.update, Table.Frame.lead,
      Table.Frame.head, Table.Frame.tail, optional, cappedSize_pair, Int.min_def]
  have right :=
    (Remote.tables (.integer 2)).1 none _ _ ⟨1, 1000, 0, [], ⟨0, 0, false⟩, "", {}, {}⟩
      (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none)
      (by
        unfold Table.Admits; simp [Terminal.Vt.Ref.Tracking])
      (Table.update_writtenIn (.integer 2) _ none)
  simp only [RemoteClient.uncappedFrames, remote_tableRelay, capped, right] at wrong
  simp at wrong

/-- A remote client that reads past a frame serve-table 2 does not admit relays nothing of a frame
of 1001 rows, which ends the table. -/
theorem Remote.tables_rejects_quietFrames :
    ¬Remote.Tables (RemoteClient.quietFrames remote).tableRelay
        (RemoteClient.quietFrames remote).relay (.integer 2) := by
  intro h
  have wrong :=
    h.2.1 none _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.big_unadmitted
  have right :=
    (Remote.tables (.integer 2)).2.1 none _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.big_unadmitted
  simp only [RemoteClient.quietFrames, remote_tableRelay, Table.update_method, ↓reduceIte,
    right] at wrong
  simp at wrong

/-- A remote client that takes an update of any table for its own gives a grid of an update of the
table 3 to the table 2. -/
theorem Remote.tables_rejects_anyTable :
    ¬Remote.Tables (RemoteClient.anyTable remote).tableRelay (RemoteClient.anyTable remote).relay
        (.integer 2) := by
  intro h
  have wrong :=
    h.2.2.1 none _ _
      (Table.update_notification (.integer 3) ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩ none)
      (by
        rw [Table.update_subscription]; decide)
  have named :
    Remote.withMember "params"
        (Remote.withMember "subscription" fun _ => (ExactJSON.RPC.RequestId.integer 2).value)
        (ExactJSON.RPC.notification "session/table/changed"
          (Table.update (.integer 3) ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩ none)) =
      ExactJSON.RPC.notification "session/table/changed"
        (Table.update (.integer 2) ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩ none) := by
    simp [withMember_tableOf, ExactJSON.RPC.notification, Table.update, Table.Frame.lead,
      Table.Frame.head, Table.Frame.tail, optional]
  have right :=
    (Remote.tables (.integer 2)).1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.blank
      (Table.update_writtenIn (.integer 2) _ none)
  simp only [RemoteClient.anyTable, remote_tableRelay, named, right] at wrong
  simp at wrong

/-- A remote client that takes no update for its table's last does not end the table at an update
that carries `closed`. -/
theorem Remote.tables_rejects_endlessTable :
    ¬Remote.Tables (RemoteClient.endlessTable remote).tableRelay
        (RemoteClient.endlessTable remote).relay (.integer 2) := by
  intro h
  have wrong :=
    h.1 none _ _ _ (Table.update_notification (.integer 2) _ (some ⟨{}, "done", 0⟩))
      (Table.update_subscription (.integer 2) _ _) Remote.blank
      (Table.update_writtenIn (.integer 2) _ _)
  have unclosed :
    Table.Peer.unclosed
        (ExactJSON.RPC.notification "session/table/changed"
          (Table.update (.integer 2) ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩
            (some ⟨{}, "done", 0⟩))) =
      ExactJSON.RPC.notification "session/table/changed"
        (Table.update (.integer 2) ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩ none) := by
    simp [Table.Peer.unclosed_tableOf, Table.update, Table.Frame.lead, Table.Frame.head,
      Table.Frame.tail, optional]
  have right :=
    (Remote.tables (.integer 2)).1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.blank
      (Table.update_writtenIn (.integer 2) _ none)
  simp only [RemoteClient.endlessTable, remote_tableRelay, remote_relay, unclosed, right,
    Remote.tableEnd_relay, Table.update_closed] at wrong
  simp at wrong

/-- A frame of one cell, the first of its table, at which the history was erased, admitted. -/
theorem Remote.erased :
    Table.Admits ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, { history := { erase := true } }⟩ := by
  unfold Table.Admits
  simp [Terminal.Vt.Ref.Tracking]

/-- A remote client that takes of each frame of a host's table the grid alone takes nothing of
what passed at a frame at which the history was erased. -/
theorem Remote.tables_rejects_passless :
    ¬Remote.Tables (RemoteClient.passless remote).tableRelay (RemoteClient.passless remote).relay
        (.integer 2) := by
  intro h
  have wrong :=
    h.1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.erased
      (Table.update_writtenIn (.integer 2) _ none)
  have right :=
    (Remote.tables (.integer 2)).1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.erased
      (Table.update_writtenIn (.integer 2) _ none)
  simp only [RemoteClient.passless, remote_tableRelay, remote_relay, right] at wrong
  simp at wrong

/-- A remote client that relays nothing of a line that is no update of its table does not refuse
the table when the host refuses its request. -/
theorem Remote.tables_rejects_tableOnly :
    ¬Remote.Tables (RemoteClient.tableOnly remote).tableRelay (RemoteClient.tableOnly remote).relay
        (.integer 2) := by
  intro h
  have wrong :=
    h.2.2.2 none
      (ExactJSON.RPC.response (.integer 2)
        (.ok (.tableOf [("answer", .string "refused"), ("code", .integer 5)])))
      (fun params given => by
        rw [notification?_response] at given; cases given)
  have noMethod :
    member? "method"
        (ExactJSON.RPC.response (.integer 2)
          (.ok (.tableOf [("answer", .string "refused"), ("code", .integer 5)]))) =
      none := by
    simp [ExactJSON.RPC.response, member?_tableOf, List.lookup]
  simp only [RemoteClient.tableOnly, remote_tableRelay, remote_relay, noMethod, reduceCtorEq,
    ↓reduceIte] at wrong
  have := congrArg (fun r => r.2.length) wrong
  simp [Remote.relay, notification?_response, response?_response, member?_tableOf,
    Remote.text?] at this

/-! ## A log -/

/-- A log that counts none of the entries it drops counts none of the one it drops with a cap of
none. -/
theorem Log.rejects_uncounted :
    (([()] : List Unit).foldl (Log.uncounted 0) {}).dropped ≠ [()].length - 0 := by decide

end Linger.App.Serve
