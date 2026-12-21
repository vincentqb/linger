module

import Terminal.Proofs.Title
import Terminal.Proofs.Replay
import Terminal.CoreCode.Ops

/-! Ordinary imports expose reusable operations and their public contracts
without granting access to sealed VT or replay representation. The toolkit's bundle of
operations, `Terminal.ops`, is its parts. -/

open Terminal Terminal.Vt

example : Vt → Replay.Plan := Replay.start

example : Nat → Replay.Plan → Option (Render.Bytes × Replay.Plan) := Replay.next

example (budget : Nat) (p q : Replay.Plan) (bytes : Render.Bytes)
    (step : Replay.next budget p = some (bytes, q)) : bytes.length ≤ budget :=
  Replay.next_bounded step

example (budget : Nat) (positive : 0 < budget) (v : Vt) :
    Replay.drain budget positive (Replay.start v) = Render.synced v :=
  Replay.drain_start budget positive v

example (v : Parser) (title : String) : Title.update v title ≠ [] ↔ v.atBoundary = true :=
  Title.update_nonempty_iff v title

example (title : String) (c : Char) (h : c ∈ Title.payload title) :
    0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0) :=
  Title.payload_safe title c h

example (v : Vt) (a b : List UInt8) :
    v.observe (a ++ b) = (v.observe a).observe b := Terminal.Vt.observe_append v a b

example :
    Terminal.ops =
      { init := Vt.init, feed := Vt.feed, resize := Vt.resize, quiesce := Vt.quiesce,
        Decodable := Vt.Decodable, colCount := Vt.colCount, rowCount := Vt.rowCount,
        getRow := Vt.getRow, cursorPos := Vt.cursorPos, getModes := Vt.getModes, stick := stick,
        windowTitle := Vt.windowTitle, atBoundary := Vt.atBoundary, scrollback := Vt.scrollback,
        pushes := Vt.pushes, takes := Vt.takes, erases := Vt.erases,
        screenText := Render.screenText, textChar := Render.textChar, rowText := Render.rowText,
        utf8s := Render.utf8s, trim := Render.dropTrailingBlanks } := rfl

/-- Unknown constant `Terminal.Replay.Plan.mk` -/
#guard_msgs (error, substring := true) in
#check Replay.Plan.mk

/-- Unknown constant `_private.Terminal.CoreCode.Vt.0.Terminal.Vt.VtRec.pstate` -/
#guard_msgs (error, substring := true) in
#check (Vt.init 2 1).pstate
