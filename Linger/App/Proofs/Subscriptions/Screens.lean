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

namespace Linger.App.Serve

open ExactJSON (Value)
open Terminal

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

theorem SubscriptionsExact.changes_exact
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText impl J C Sc R colCount utf8s trim P fields)
    (told latest : Screen) : Screen.Exact told latest (Sc.changes told latest) :=
  (h.screen_table_exact cleanHandshake protocolVersion (.integer 1) told latest latest {} .done {}
      ready_cleanHandshake).2.2

theorem SubscriptionsExact.follows_ready
    (h :
      SubscriptionsExact live screenText rowCount getRow cursorPos getModes windowTitle textChar
        rowText impl J C Sc R colCount utf8s trim P fields) :
    TableFollows State.watching step J.result C.answer C.code textChar J.records fields Sc.frames
      (reach State.init step cleanHandshake) :=
  h.table_follows cleanHandshake protocolVersion ready_cleanHandshake

end

theorem Screen.rejects_bottomless :
    (Screen.bottomless Screen.render (Vt.Vt.init 1 1)).lines ≠
      (List.range (Vt.Vt.init 1 1).rowCount).map fun y => Line.of ((Vt.Vt.init 1 1).getRow y) := by
  decide +kernel

theorem Line.rejects_newlined : (Line.newlined Line.of #[]).text ≠ Render.rowText #[] := by
  decide +kernel

theorem Line.rejects_trailingPens :
    Span.expand (Line.trailingPens Line.of #[{}]).spans ≠ Line.pens #[{}] := by decide +kernel

theorem Line.rejects_emptyRun : ¬∀ s ∈ (Line.emptyRun Line.of #[]).spans, 0 < s.length :=
  fun long => Nat.lt_irrefl 0 (long _ List.mem_cons_self)

theorem Line.rejects_unmerged :
    ¬∀
        pair ∈
          (Line.unmerged Line.of #[{ base := 'a' }, { base := 'a' }]).spans.zip
            (Line.unmerged Line.of #[{ base := 'a' }, { base := 'a' }]).spans.tail,
        pair.1.pen ≠ pair.2.pen := by
  decide +kernel

theorem Screen.rejects_oneBased (v : Vt.Vt) :
    (Screen.oneBased Screen.render v).cursor ≠
      { x := v.cursorPos.1, y := v.cursorPos.2, visible := v.getModes.cursorVisible } := by
  simp [Screen.oneBased, Screen.render_cursor]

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

theorem Table.rejects_transposed :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row
        (Table.transposed Table.render) Table.changes := by
  intro h
  exact
    absurd (congrArg Table.Grid.rows (h (Vt.Vt.init 2 1) #[] 0 none (.init 2 1)).1)
      (by decide +kernel)

theorem Table.rejects_penless :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.penless
        Table.render Table.changes := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) #[{ pen := { bold := true } }] 0 none (.init 1 1)).2.2.1
      (by decide +kernel)

theorem Table.rejects_emptySpan :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render
        (Table.emptySpan Table.row) Table.render Table.changes := by
  intro h
  exact (h (Vt.Vt.init 1 1) #[] 0 none (.init 1 1)).2.2.2.1.1 _ List.mem_cons_self rfl

theorem Table.rejects_cellRuns :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.cellRuns
        Table.render Table.changes := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) #[{ base := 'a' }, { base := 'a' }] 0 none (.init 1 1)).2.2.2.1.2
      (by decide +kernel)

theorem Table.rejects_blinkless :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render
        (Table.blinkless Table.row) Table.render Table.changes := by
  intro h
  exact
    absurd (h (Vt.Vt.init 1 1) #[{ pen := { blink := true } }] 0 none (.init 1 1)).2.2.1
      (by decide +kernel)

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

theorem Table.rejects_cursorRoom :
    ¬Table.OneRenderer Vt.LiveReachableVt Vt.Vt.rowCount Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.getModes
        Render.utf8s Render.dropTrailingBlanks Render.rowText Screen.render Table.row Table.render
        (Table.cursorRoom Table.changes) := by
  intro h
  exact absurd (h (Vt.Vt.init 1000 1) #[] 0 none (.init 1000 1)).2.2.2.2.2.2.1 (by decide +kernel)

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

theorem table_follows_rejects_zeroBased (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields (Table.zeroBased Table.changes) s := by
  intro h
  have :=
    (h (.integer 1) false 0 none
        { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "" } {}
        { grid := { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "" } } .done
        {} none {} ⟨"", none⟩).2.2.2.1
  simp [Table.zeroBased] at this

theorem table_follows_rejects_untitled (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields (Table.untitled Table.changes) s := by
  intro h
  have exact :=
    (h (.integer 1) false 0 none
          { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "x" } {}
          { grid := { rows := 0, cols := 0, lines := [], cursor := ⟨0, 0, true⟩, title := "x" } }
          .done {} none {} ⟨"", none⟩).2.2.2.2
      rfl (fun _ none_eq => by cases none_eq)
  have := congrArg Table.Grid.title exact.1
  simp [Table.untitled, Table.Grid.apply] at this

theorem table_follows_rejects_rowsTwice (s : State) :
    ¬TableFollows State.watching step result Api.answer Os.Answer.code Terminal.Render.textChar
        records Linger.Session.endingFields (Table.rowsTwice Table.changes) s := by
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
          .done {} none {} ⟨"", none⟩).2.2.2.2
      rfl (fun _ none_eq => by cases none_eq)
  exact absurd exact.2.2 (by decide +kernel)

theorem Screen.rejects_addedTwice :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.addedTwice Screen.changes told latest) :=
  fun h =>
  absurd (h ⟨[], ⟨0, 0, true⟩, ""⟩ ⟨[⟨[0x41], []⟩], ⟨0, 0, true⟩, ""⟩).2.2.2.2.1 (by decide +kernel)

theorem Screen.rejects_neverRemoves :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.neverRemoves Screen.changes told latest) := by
  intro h
  have :=
    ((h ⟨[⟨[0x41], []⟩], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.1 0).mpr (by decide)
  simp [Screen.neverRemoves] at this

theorem Screen.rejects_removedTwice :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.removedTwice Screen.changes told latest) :=
  fun h =>
  absurd (h ⟨[⟨[0x41], []⟩], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.2.1
    (by decide +kernel)

theorem Screen.rejects_alwaysCursor :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.alwaysCursor Screen.changes told latest) := by
  intro h
  have := (h ⟨[], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.2.2.1
  simp [Screen.alwaysCursor] at this

theorem Screen.rejects_alwaysTitle :
    ¬∀ told latest : Screen,
        Screen.Exact told latest (Screen.alwaysTitle Screen.changes told latest) := by
  intro h
  have := (h ⟨[], ⟨0, 0, true⟩, ""⟩ ⟨[], ⟨0, 0, true⟩, ""⟩).2.2.2.2.2.2.2.2
  simp [Screen.alwaysTitle] at this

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

theorem Remote.relays_rejects_endless :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays (Remote.endless Remote.relay) Remote.keys id stream typed := by
  intro h
  obtain ⟨m, member, ends⟩ :=
    (h (.integer 2) [] []).2.1 (.tableOf [("closed", .null), ("subscription", .integer 2)])
      (by simp [member?_tableOf, List.lookup, ExactJSON.RPC.RequestId.value])
      (by simp [member?_tableOf, List.lookup])
  simp [Remote.endless, List.mem_filter, ends] at member

theorem Remote.relays_rejects_unnamed :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays Remote.relay (Remote.unnamed Remote.keys) id stream typed := by
  intro h
  have := (h (.integer 2) [] []).2.2.2.1
  simp [Remote.unnamed, Remote.keys, Keys.json, member?_tableOf, List.lookup,
    ExactJSON.RPC.RequestId.value] at this

theorem Remote.relays_rejects_textKeys :
    ¬∀ (id : Id) (stream : List (Value × List UInt8)) (typed : List UInt8),
        Remote.Relays Remote.relay Remote.textKeys id stream typed := by
  intro h
  obtain ⟨text, data, decoded⟩ := (h (.integer 2) [] [0x61]).2.2.2.2
  simp [Remote.textKeys, Keys.json, member?_tableOf, List.lookup] at data
  subst data
  revert decoded
  decide

theorem Remote.blank : Table.Admits ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, {}⟩ := by
  unfold Table.Admits
  simp [Terminal.Vt.Ref.Tracking]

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

theorem Remote.tables_rejects_tableless :
    ¬Remote.Tables (RemoteClient.tableless remote).tableRelay (RemoteClient.tableless remote).relay
        (.integer 2) := by
  intro h
  have wrong :=
    h.1 none _ _ _ (Table.update_notification (.integer 2) _ none)
      (Table.update_subscription (.integer 2) _ none) Remote.blank
      (Table.update_writtenIn (.integer 2) _ none)
  simp [RemoteClient.tableless] at wrong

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

theorem Remote.erased :
    Table.Admits ⟨1, 1, 1, [], ⟨0, 0, false⟩, "", {}, { history := { erase := true } }⟩ := by
  unfold Table.Admits
  simp [Terminal.Vt.Ref.Tracking]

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

theorem Log.rejects_uncounted :
    (([()] : List Unit).foldl (Log.uncounted 0) {}).dropped ≠ [()].length - 0 := by decide

end Linger.App.Serve
