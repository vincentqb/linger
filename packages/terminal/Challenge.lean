module

public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes
public import Terminal.CoreSpec.Controls
public import Terminal.CoreSpec.Keys
public import Terminal.CoreSpec.Modes
public import Terminal.CoreSpec.Wrong
meta import SoftwareChallenge

public section

open Terminal

def Terminal.Vt.Vt : Type := sorry

def Terminal.Vt.Vt.init : (cols rows : Nat) → Vt.Vt := sorry

def Terminal.Vt.Vt.feed : Vt.Vt → List UInt8 → Vt.Vt := sorry

def Terminal.Vt.Vt.resize : Vt.Vt → (cols rows : Nat) → Vt.Vt := sorry

def Terminal.Vt.Vt.quiesce : Vt.Vt → Vt.Vt := sorry

def Terminal.Vt.Vt.fit : Vt.Vt → Vt.Vt := sorry

def Terminal.Vt.Vt.Decodable : Vt.Vt → Prop := sorry

def Terminal.Vt.Vt.colCount : Vt.Vt → Nat := sorry

def Terminal.Vt.Vt.rowCount : Vt.Vt → Nat := sorry

def Terminal.Vt.Vt.getRow : Vt.Vt → Nat → Vt.Row := sorry

def Terminal.Vt.Vt.rowEnd : Vt.Vt → Nat → Vt.End := sorry

def Terminal.Vt.Vt.cursorPos : Vt.Vt → Nat × Nat := sorry

def Terminal.Vt.Vt.cursorWaits : Vt.Vt → Bool := sorry

def Terminal.Vt.Vt.cursorHolds : Vt.Vt → Bool := sorry

def Terminal.Vt.Vt.getModes : Vt.Vt → Vt.Modes := sorry

def Terminal.Vt.Vt.getSlots : Vt.Vt → Vt.Slots := sorry

def Terminal.Vt.Vt.getPen : Vt.Vt → Vt.Pen := sorry

def Terminal.Vt.Vt.scrollback : Vt.Vt → List Vt.Row := sorry

def Terminal.Vt.Vt.historyEnds : Vt.Vt → List Vt.End := sorry

def Terminal.Vt.Vt.pushes : Vt.Vt → Nat := sorry

def Terminal.Vt.Vt.takes : Vt.Vt → Nat := sorry

def Terminal.Vt.Vt.erases : Vt.Vt → Nat := sorry

def Terminal.Vt.stick : Vt.Vt → Vt.Sticky := sorry

def Terminal.Vt.Vt.windowTitle : Vt.Vt → String := sorry

def Terminal.Vt.Vt.repeats : Vt.Vt → Option Char := sorry

def Terminal.Vt.Vt.atBoundary : Vt.Vt → Bool := sorry

def Terminal.Vt.Vt.savedCursor : Vt.Vt → Vt.Ref.Saved := sorry

def Terminal.Vt.Vt.stashedCursor : Vt.Vt → Option Vt.Ref.Saved := sorry

def Terminal.Vt.Vt.withShape : Vt.Vt → Fin 7 → Vt.Vt := sorry

def Terminal.Vt.Vt.withSavedOrigin : Vt.Vt → Bool → Vt.Vt := sorry

def Terminal.Vt.Vt.withTitle : Vt.Vt → String → Vt.Vt := sorry

def Terminal.Vt.sbCap : Nat := sorry

def Terminal.Vt.Vt.repeatAtMost : Vt.Vt → (cap count : Nat) → (Vt.Vt → Vt.Vt) → Vt.Vt := sorry

def Terminal.Render.sbRows : Vt.Vt → Array Vt.Row := sorry

def Terminal.Render.rowAnsi : Vt.Row → Vt.Pen → Render.Bytes × Vt.Pen := sorry

def Terminal.Render.rowPaint : Vt.Row → Vt.Pen → Render.Bytes × Vt.Pen := sorry

def Terminal.Render.screenText : Vt.Vt → Render.Bytes := sorry

def Terminal.Render.history : Vt.Vt → Render.Bytes := sorry

def Terminal.Render.leaveAnsi : Nat → Render.Bytes := sorry

def Terminal.Render.leaveFrom : Bool → Nat → Render.Bytes := sorry

def Terminal.Vt.Parser : Type := sorry

def Terminal.Vt.Parser.of : Vt.Vt → Vt.Parser := sorry

def Terminal.Vt.Parser.feed : Vt.Parser → List UInt8 → Vt.Parser := sorry

def Terminal.Vt.Parser.atBoundary : Vt.Parser → Bool := sorry

def Terminal.Vt.Parser.windowTitle : Vt.Parser → String := sorry

def Terminal.Vt.Parser.keyModes : Vt.Parser → Vt.Modes := sorry

def Terminal.Title.ansi : String → Render.Bytes := sorry

def Terminal.Title.update : Vt.Parser → String → Render.Bytes := sorry

def Terminal.Mediation.feed :
    Vt.Vt → Mediation.Scan → Render.Bytes → Mediation.Result Vt.Vt := sorry

def Terminal.Mediation.versionNumber : String := sorry

def Terminal.Replay.Plan : Type := sorry

def Terminal.Replay.start : Vt.Vt → Replay.Plan := sorry

def Terminal.Replay.next :
    (budget : Nat) → Replay.Plan → Option (Render.Bytes × Replay.Plan) := sorry

def Terminal.Replay.Cache : Type := sorry

def Terminal.Replay.nextWith :
    Replay.Cache → (budget : Nat) → Replay.Plan → Option (Render.Bytes × Replay.Plan) := sorry

namespace Terminal

theorem replay_restores (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (rearms :
      Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
        Vt.Vt.atBoundary Vt.Vt.stashedCursor v) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        Vt.Restores (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
          Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen
          Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats v w
          (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_resaved :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x37])) v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_unreversed :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x5B, 0x3F, 0x35, 0x6C])) v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_steady :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x5B, 0x3F, 0x31, 0x32, 0x6C]))
                      v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_x10_dropped :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) => Replay.start (v.feed [0x1B, 0x5B, 0x3F, 0x39, 0x6C])) v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_saving :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits (Replay.trailed [0x1B, 0x5B, 0x3F, 0x37, 0x73] Replay.next) budget
                    (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_mid_character :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
                      (fun (v : Vt.Vt) => Vt.Vt.Decodable (v.feed [0x7F])))
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_kept_erased :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) =>
                        Replay.start
                          (v.feed
                            [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x5B, 0x32, 0x4A, 0x1B, 0x5B,
                              0x3F, 0x34, 0x37, 0x6C]))
                      v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_kept_resaved :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget
                    ((fun (v : Vt.Vt) =>
                        Replay.start
                          (v.feed
                            [0x1B, 0x5B, 0x3F, 0x34, 0x37, 0x68, 0x1B, 0x37, 0x1B, 0x5B, 0x3F, 0x34,
                              0x37, 0x6C]))
                      v)
                    bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_neverWaits :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Ref.neverWaits
                Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_neverStashed :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
                Vt.Vt.atBoundary Vt.Ref.neverStashed v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable)
                    Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                    Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.atBoundary
                    Vt.Vt.repeats v w (w.feed bytes) := by
  sorry

@[kills replay_restores]
theorem replay_restores_rejects_ris_keeps_slots :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt),
            Vt.Rearms (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.colCount Vt.Vt.getRow
                Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.atBoundary Vt.Vt.stashedCursor v →
              ∃ bytes,
                Replay.Emits Replay.next budget (Replay.start v) bytes ∧
                  Vt.Restores
                    (Vt.Live Vt.Vt.init (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.resize
                      Vt.Vt.quiesce Vt.Vt.Decodable)
                    (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.colCount Vt.Vt.rowCount
                    Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick
                    Vt.Vt.atBoundary Vt.Vt.repeats v w
                    ((Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) w bytes) := by
  sorry

@[witness replay_restores]
theorem replay_restores_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (_ : Vt.Vt),
      Vt.Rearms Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.cursorHolds
        Vt.Vt.atBoundary Vt.Vt.stashedCursor v := by
  sorry

theorem replay_history (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt)
    (above : keeps (Stream.Csi.read [0x31]) = false)
    (saved : keeps (Stream.Csi.read [0x33]) = false)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w)
    (hcols : w.colCount = v.colCount) (hrows : w.rowCount = v.rowCount)
    (retained : (Render.sbRows v).isEmpty = false) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
        Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
        (w.atBoundary = true →
          (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
            (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
              w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_silence :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (fun _ _ => none) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_cleared :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.clearingHistory Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_alt :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.erasingOnAlt Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_erased_twice :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.erasingTwice Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_unerased :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.unerasing Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_doubled :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.doublingHistory Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_rewritten :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.rewritingHistory Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[kills replay_history]
theorem replay_history_rejects_scrolled :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              keeps (Stream.Csi.read [0x33]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = false →
              ∃ bytes,
                Replay.Emits (Replay.scrollingFirst Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = (Render.sbRows v).toList ∧
                  Vt.altErases (fun u => (Vt.stick u).alt) Vt.Vt.feed w bytes = false ∧
                  (w.atBoundary = true →
                    (Vt.keeping keeps keep Vt.Vt.feed w bytes).erases = w.erases + 1 ∧
                      (Vt.keeping keeps keep Vt.Vt.feed w bytes).pushes =
                        w.pushes + (Render.sbRows v).size) := by
  sorry

@[witness replay_history]
theorem replay_history_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (w : Vt.Vt) (keeps : Stream.Csi → Bool) (_ :
      Vt.Vt → Vt.Vt) (_ : keeps (Stream.Csi.read [0x31]) = false) (_ :
      keeps (Stream.Csi.read [0x33]) = false) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w) (_ :
      w.colCount = v.colCount) (_ : w.rowCount = v.rowCount),
      (Render.sbRows v).isEmpty = false := by
  sorry

theorem replay_trims (budget : Nat) (positive : 0 < budget) (v : Vt.Vt)
    (retained : (Render.sbRows v).isEmpty = false) (bytes : Render.Bytes)
    (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
        (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
        Render.historyLines Render.rowPaint
          ((Render.sbRows v).toList.zip (Vt.newest (Render.sbRows v).size v.historyEnds)) {} <+:
      bytes := by
  sorry

@[kills replay_trims]
theorem replay_trims_rejects_whole :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            (Render.sbRows v).isEmpty = false →
              ∀ (bytes : Render.Bytes),
                Replay.Emits Replay.next budget (Replay.start v) bytes →
                  Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
                      (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
                      Render.historyLines Render.rowPaint
                        ((Render.sbRows v).toList.zip
                          (Vt.newest (Render.sbRows v).size
                            (Vt.Ref.endsAs .hard .soft Vt.Vt.historyEnds v)))
                        {} <+:
                    bytes := by
  sorry

@[kills replay_trims]
theorem replay_trims_rejects_trimmed_wraps :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            (Render.sbRows v).isEmpty = false →
              ∀ (bytes : Render.Bytes),
                Replay.Emits Replay.next budget (Replay.start v) bytes →
                  Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
                      (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
                      Render.historyLines Render.rowPaint
                        ((Render.sbRows v).toList.zip
                          (Vt.newest (Render.sbRows v).size
                            (Vt.Ref.endsAs .soft .hard Vt.Vt.historyEnds v)))
                        {} <+:
                    bytes := by
  sorry

@[kills replay_trims]
theorem replay_trims_rejects_trimmed_pads :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            (Render.sbRows v).isEmpty = false →
              ∀ (bytes : Render.Bytes),
                Replay.Emits Replay.next budget (Replay.start v) bytes →
                  Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes ++
                      (Render.historyHead v.rowCount).flatMap Render.Write.bytes ++
                      Render.historyLines Render.rowPaint
                        ((Render.sbRows v).toList.zip
                          (Vt.newest (Render.sbRows v).size
                            (Vt.Ref.endsAs .padded .hard Vt.Vt.historyEnds v)))
                        {} <+:
                    bytes := by
  sorry

@[witness replay_trims]
theorem replay_trims_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (_ : (Render.sbRows v).isEmpty = false) (bytes :
      Render.Bytes), Replay.Emits Replay.next budget (Replay.start v) bytes := by
  sorry

theorem replay_keeps (budget : Nat) (positive : 0 < budget) (v w : Vt.Vt)
    (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt)
    (above : keeps (Stream.Csi.read [0x31]) = false)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w)
    (between : w.atBoundary = true) (hcols : w.colCount = v.colCount)
    (hrows : w.rowCount = v.rowCount) (empty : (Render.sbRows v).isEmpty = true) :
    ∃ bytes,
      Replay.Emits Replay.next budget (Replay.start v) bytes ∧
        (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = w.scrollback ∧
        (w.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback = [] := by
  sorry

@[kills replay_keeps]
theorem replay_keeps_rejects_whole :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt),
            keeps (Stream.Csi.read [0x31]) = false →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w →
              w.atBoundary = true →
              w.colCount = v.colCount →
              w.rowCount = v.rowCount →
              (Render.sbRows v).isEmpty = true →
              ∃ bytes,
                Replay.Emits (Replay.erasingWhole Replay.next) budget (Replay.start v) bytes ∧
                  (Vt.keeping keeps keep Vt.Vt.feed w bytes).scrollback = w.scrollback ∧
                  (w.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback = [] := by
  sorry

@[witness replay_keeps]
theorem replay_keeps_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (w : Vt.Vt) (keeps : Stream.Csi → Bool) (_ :
      Vt.Vt → Vt.Vt) (_ : keeps (Stream.Csi.read [0x31]) = false) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w) (_ :
      w.atBoundary = true) (_ : w.colCount = v.colCount) (_ : w.rowCount = v.rowCount),
      (Render.sbRows v).isEmpty = true := by
  sorry

theorem replay_synchronized (budget : Nat) (positive : 0 < budget) (v : Vt.Vt)
    (bytes : Render.Bytes) (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    ∃ body,
      bytes = Render.syncBegin ++ body ++ Render.syncEnd ∧
        ¬Render.syncBegin <:+: body ∧ ¬Render.syncEnd <:+: body := by
  sorry

@[kills replay_synchronized]
theorem replay_synchronized_rejects_bare :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits Replay.next budget (Replay.unbracketed Replay.start Replay.next v)
                  bytes →
                ∃ body,
                  bytes = Render.syncBegin ++ body ++ Render.syncEnd ∧
                    ¬Render.syncBegin <:+: body ∧ ¬Render.syncEnd <:+: body := by
  sorry

@[witness replay_synchronized]
theorem replay_synchronized_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := by
  sorry

theorem replay_leads (budget : Nat) (positive : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes)
    (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by sorry

@[kills replay_leads]
theorem replay_leads_rejects_without_st :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .stringEnd) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  sorry

@[kills replay_leads]
theorem replay_leads_rejects_without_margins :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .margins) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  sorry

@[kills replay_leads]
theorem replay_leads_rejects_without_main_screen :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .mainScreen) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  sorry

@[kills replay_leads]
theorem replay_leads_rejects_without_unlink :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .link) Replay.next) budget
                  (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  sorry

@[kills replay_leads]
theorem replay_leads_rejects_link_first :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadMoved .link .mainScreen) Replay.next)
                  budget (Replay.start v) bytes →
                Render.syncBegin ++ Render.lead.flatMap Render.Write.bytes <+: bytes := by
  sorry

@[witness replay_leads]
theorem replay_leads_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := by
  sorry

theorem replay_keys (budget : Nat) (positive : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes)
    (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Keys.QuietsOn (Vt.stick v).alt bytes := by sorry

@[kills replay_keys]
theorem replay_keys_rejects_without_reset :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .keysReset) Replay.next) budget
                  (Replay.start v) bytes →
                Keys.QuietsOn (Vt.stick v).alt bytes := by
  sorry

@[kills replay_keys]
theorem replay_keys_rejects_without_pop :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.releading (Render.leadWithout .keysPop) Replay.next) budget
                  (Replay.start v) bytes →
                Keys.QuietsOn (Vt.stick v).alt bytes := by
  sorry

@[kills replay_keys]
theorem replay_keys_rejects_unpopped :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.unpopping Replay.next) budget (Replay.start v) bytes →
                Keys.QuietsOn (Vt.stick v).alt bytes := by
  sorry

@[witness replay_keys]
theorem replay_keys_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := by
  sorry

theorem replay_marks_joined (budget : Nat) (positive : 0 < budget) (v : Vt.Vt)
    (bytes : Render.Bytes) (emits : Replay.Emits Replay.next budget (Replay.start v) bytes) :
    Render.MarksJoined bytes := by sorry

@[kills replay_marks_joined]
theorem replay_marks_joined_rejects_cha :
    ¬∀ (budget : Nat),
        0 < budget →
          ∀ (v : Vt.Vt),
            ∀ (bytes : Render.Bytes),
              Replay.Emits (Replay.chaPaired Replay.next) budget (Replay.start v) bytes →
                Render.MarksJoined bytes := by
  sorry

@[witness replay_marks_joined]
theorem replay_marks_joined_applies :
    ∃ (budget : Nat) (_ : 0 < budget) (v : Vt.Vt) (bytes : Render.Bytes),
      Replay.Emits Replay.next budget (Replay.start v) bytes := by
  sorry

theorem rows_marks_joined (row : Vt.Row) (pen : Vt.Pen) :
    Render.MarksJoined (Render.rowAnsi row pen).1 := by sorry

@[kills rows_marks_joined]
theorem rows_marks_joined_rejects_cha :
    ¬∀ (row : Vt.Row) (pen : Vt.Pen),
        Render.MarksJoined (Render.chaPair Render.rowAnsi row pen).1 := by
  sorry

theorem history_kept (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    (∀ bytes : List UInt8,
        v.atBoundary = true →
          Vt.mayErase bytes = false →
          ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
      (∀ cols rows : Nat,
        Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
          Vt.Vt.scrollback Vt.stick v (v.resize cols rows)) ∧
      ∀ (c : Char) (cols rows : Nat),
        Render.Printable c →
          Vt.Ref.width c = 1 →
          v.atBoundary = true →
          ((v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c))).resize
                cols rows).cursorPos.1 =
            if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  sorry

@[kills history_kept]
theorem history_kept_rejects_lost :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added,
                  ((fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) v bytes).scrollback =
                    Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v (v.resize cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (((fun (_ : Vt.Vt) (_ : List UInt8) => Vt.Vt.init 1 1) v
                          (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++
                            Vt.Ref.Seq.bytes (.print c))).resize
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  sorry

@[kills history_kept]
theorem history_kept_rejects_resize_erases :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize v cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.resizeErases Vt.Vt.feed Vt.Vt.resize
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  sorry

@[kills history_kept]
theorem history_kept_rejects_bottom_kept :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed
            (Vt.bottomKept Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v
                (Vt.bottomKept Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos v cols
                  rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.bottomKept Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  sorry

@[kills history_kept]
theorem history_kept_rejects_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed
            (Vt.padded Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback)
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v
                (Vt.padded Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback v
                  cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.padded Vt.Vt.feed Vt.Vt.resize Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  sorry

@[kills history_kept]
theorem history_kept_rejects_wrap_dropped :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (Vt.wrapDropped Vt.Vt.feed Vt.Vt.resize Vt.Vt.cursorPos)
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          (∀ bytes : List UInt8,
              v.atBoundary = true →
                Vt.mayErase bytes = false →
                ∃ added, (v.feed bytes).scrollback = Vt.newest Vt.sbCap (v.scrollback ++ added)) ∧
            (∀ cols rows : Nat,
              Vt.Resized Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                Vt.Vt.scrollback Vt.stick v
                (Vt.wrapDropped Vt.Vt.feed Vt.Vt.resize Vt.Vt.cursorPos v cols rows)) ∧
            ∀ (c : Char) (cols rows : Nat),
              Render.Printable c →
                Vt.Ref.width c = 1 →
                v.atBoundary = true →
                (Vt.wrapDropped Vt.Vt.feed Vt.Vt.resize Vt.Vt.cursorPos
                      (v.feed (Vt.Ref.Seq.bytes (.cup 1 v.colCount) ++ Vt.Ref.Seq.bytes (.print c)))
                      cols rows).cursorPos.1 =
                  if v.colCount < Vt.clampDim cols then v.colCount else Vt.clampDim cols - 1 := by
  sorry

@[witness history_kept]
theorem history_kept_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem history_counted (v w : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (hw : Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w) :
    Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes Vt.Vt.takes Vt.Vt.erases v w ∧
      Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback Vt.stick
        Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.pushes
        Vt.Vt.takes Vt.Vt.erases v := by
  sorry

@[kills history_counted]
theorem history_counted_rejects_pushless :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback (fun (_ : Vt.Vt) => 0) Vt.Vt.takes Vt.Vt.erases v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              (fun (_ : Vt.Vt) => 0) Vt.Vt.takes Vt.Vt.erases v := by
  sorry

@[kills history_counted]
theorem history_counted_rejects_takeless :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes (fun (_ : Vt.Vt) => 0) Vt.Vt.erases v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              Vt.Vt.pushes (fun (_ : Vt.Vt) => 0) Vt.Vt.erases v := by
  sorry

@[kills history_counted]
theorem history_counted_rejects_eraseless :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes Vt.Vt.takes (fun (_ : Vt.Vt) => 0) v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              Vt.Vt.pushes Vt.Vt.takes (fun (_ : Vt.Vt) => 0) v := by
  sorry

@[kills history_counted]
theorem history_counted_rejects_reset :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback
              (fun (v : Vt.Vt) => if v.scrollback.isEmpty then 0 else v.pushes) Vt.Vt.takes
              Vt.Vt.erases v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              (fun (v : Vt.Vt) => if v.scrollback.isEmpty then 0 else v.pushes) Vt.Vt.takes
              Vt.Vt.erases v := by
  sorry

@[kills history_counted]
theorem history_counted_rejects_erase_per_push :
    ¬∀ (v w : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w →
          Vt.Counted Vt.Vt.scrollback Vt.Vt.pushes Vt.Vt.takes
              (fun (v : Vt.Vt) => v.erases + v.pushes) v w ∧
            Vt.Recounted Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.scrollback
              Vt.stick Vt.Vt.atBoundary Vt.Vt.repeats Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
              Vt.Vt.pushes Vt.Vt.takes (fun (v : Vt.Vt) => v.erases + v.pushes) v := by
  sorry

@[witness history_counted]
theorem history_counted_applies :
    ∃ (v : Vt.Vt) (w : Vt.Vt) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      Vt.Steps Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce v w := by
  sorry

theorem resize_ends (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (cols rows : Nat) :
    Vt.ResizedEnds Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.rowEnd
      Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick v (v.resize cols rows) := by
  sorry

@[kills resize_ends]
theorem resize_ends_rejects_newest_kept :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          ∀ (cols rows : Nat),
            Vt.ResizedEnds Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
              Vt.Vt.rowEnd Vt.Vt.scrollback
              (Vt.Ref.newestKept Vt.Vt.colCount Vt.Vt.scrollback Vt.Vt.historyEnds) Vt.stick v
              (v.resize cols rows) := by
  sorry

@[kills resize_ends]
theorem resize_ends_rejects_all_hardened :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          ∀ (cols rows : Nat),
            Vt.ResizedEnds Vt.sbCap Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
              Vt.Vt.rowEnd Vt.Vt.scrollback
              (Vt.Ref.hardenedAtWidth Vt.Vt.colCount Vt.Vt.scrollback Vt.Vt.historyEnds) Vt.stick v
              (v.resize cols rows) := by
  sorry

@[witness resize_ends]
theorem resize_ends_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem live_shape (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    1 ≤ v.colCount ∧
      v.colCount ≤ 1000 ∧
      1 ≤ v.rowCount ∧
      v.rowCount ≤ 1000 ∧
      (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
      v.cursorPos.1 < v.colCount ∧
      v.cursorPos.2 < v.rowCount ∧
      v.scrollback.length ≤ Vt.sbCap ∧
      (∀ cols rows : Nat,
        (v.resize cols rows).colCount = Vt.clampDim cols ∧
          (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
      ∀ cols rows : Nat,
        (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
          (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
          (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧ (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_empty :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount,
              ((fun (_ : Vt.Vt) (_ : Nat) => (#[] : Vt.Row)) v y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_extra_column :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ Vt.onePast Vt.Vt.colCount v ∧
            Vt.onePast Vt.Vt.colCount v ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = Vt.onePast Vt.Vt.colCount v) ∧
            v.cursorPos.1 < Vt.onePast Vt.Vt.colCount v ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              Vt.onePast Vt.Vt.colCount (v.resize cols rows) = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              Vt.onePast Vt.Vt.colCount (Vt.Vt.init cols rows) = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_extra_row :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ Vt.onePast Vt.Vt.rowCount v ∧
            Vt.onePast Vt.Vt.rowCount v ≤ 1000 ∧
            (∀ y < Vt.onePast Vt.Vt.rowCount v, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < Vt.onePast Vt.Vt.rowCount v ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                Vt.onePast Vt.Vt.rowCount (v.resize cols rows) = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                Vt.onePast Vt.Vt.rowCount (Vt.Vt.init cols rows) = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_column_from_one :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            (Vt.fromOne .column Vt.Vt.cursorPos v).1 < v.colCount ∧
            (Vt.fromOne .column Vt.Vt.cursorPos v).2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                Vt.fromOne .column Vt.Vt.cursorPos (Vt.Vt.init cols rows) = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_row_from_one :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            (Vt.fromOne .row Vt.Vt.cursorPos v).1 < v.colCount ∧
            (Vt.fromOne .row Vt.Vt.cursorPos v).2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                Vt.fromOne .row Vt.Vt.cursorPos (Vt.Vt.init cols rows) = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_historyless :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.historyless ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_unresized :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed (fun (w : Vt.Vt) (_ : Nat) (_ : Nat) => w) Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              ((fun (w : Vt.Vt) (_ : Nat) (_ : Nat) => w) v cols rows).colCount = Vt.clampDim cols ∧
                ((fun (w : Vt.Vt) (_ : Nat) (_ : Nat) => w) v cols rows).rowCount =
                  Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              (Vt.Vt.init cols rows).colCount = Vt.clampDim cols ∧
                (Vt.Vt.init cols rows).rowCount = Vt.clampDim rows ∧
                (Vt.Vt.init cols rows).cursorPos = (0, 0) ∧
                (Vt.Vt.init cols rows).scrollback = [] := by
  sorry

@[kills live_shape]
theorem live_shape_rejects_one_cell :
    ¬∀ (v : Vt.Vt),
        Vt.Live (fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          1 ≤ v.colCount ∧
            v.colCount ≤ 1000 ∧
            1 ≤ v.rowCount ∧
            v.rowCount ≤ 1000 ∧
            (∀ y < v.rowCount, (v.getRow y).size = v.colCount) ∧
            v.cursorPos.1 < v.colCount ∧
            v.cursorPos.2 < v.rowCount ∧
            v.scrollback.length ≤ Vt.sbCap ∧
            (∀ cols rows : Nat,
              (v.resize cols rows).colCount = Vt.clampDim cols ∧
                (v.resize cols rows).rowCount = Vt.clampDim rows) ∧
            ∀ cols rows : Nat,
              ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).colCount = Vt.clampDim cols ∧
                ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).rowCount =
                  Vt.clampDim rows ∧
                ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).cursorPos = (0, 0) ∧
                ((fun (_ : Nat) (_ : Nat) => Vt.Vt.init 1 1) cols rows).scrollback = [] := by
  sorry

@[witness live_shape]
theorem live_shape_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem live_mouse (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.Ref.Tracking v.getModes.mouse ∧
      Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  sorry

@[kills live_mouse]
theorem live_mouse_rejects_any_protocol :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) => Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.set (.mouse 1000) false).bytes))
            v →
          Vt.Ref.Tracking v.getModes.mouse ∧
            Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  sorry

@[kills live_mouse]
theorem live_mouse_rejects_any_x10_slot :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) => Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.save [9]).bytes)) v →
          Vt.Ref.Tracking v.getModes.mouse ∧
            Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  sorry

@[kills live_mouse]
theorem live_mouse_rejects_any_mouse_slot :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) => Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.save [1000]).bytes)) v →
          Vt.Ref.Tracking v.getModes.mouse ∧
            Vt.Ref.Tracking v.getSlots.x10 ∧ Vt.Ref.Tracking v.getSlots.mouse := by
  sorry

@[witness live_mouse]
theorem live_mouse_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem live_title (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.Ref.Titled v.windowTitle := by sorry

@[kills live_title]
theorem live_title_rejects_any_length :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) =>
              (∀ c ∈ w.windowTitle.toList, Vt.Ref.titleStop c = false) ∧
                Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.title false "").bytes))
            v →
          Vt.Ref.Titled v.windowTitle := by
  sorry

@[kills live_title]
theorem live_title_rejects_any_control :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce
            (fun (w : Vt.Vt) =>
              w.windowTitle.utf8ByteSize ≤ Vt.Ref.titleCap ∧
                Vt.Vt.Decodable (w.feed (Vt.Ref.Seq.title false "").bytes))
            v →
          Vt.Ref.Titled v.windowTitle := by
  sorry

@[witness live_title]
theorem live_title_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem quiesce_forgets (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    (Vt.Vt.quiesce v).atBoundary = true ∧
      Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (Vt.Vt.quiesce v) ∧
      (Vt.Vt.quiesce v).getPen = v.getPen ∧
      (Vt.Vt.quiesce v).getModes = v.getModes ∧
      (Vt.Vt.quiesce v).scrollback = v.scrollback ∧
      (Vt.Vt.quiesce v).windowTitle = v.windowTitle ∧
      (Vt.Vt.quiesce v).repeats = v.repeats ∧ Vt.Vt.Decodable (Vt.Vt.quiesce v) := by
  sorry

@[kills quiesce_forgets]
theorem quiesce_forgets_rejects_keeps :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (fun (w : Vt.Vt) => w) Vt.Vt.Decodable v →
          ((fun (w : Vt.Vt) => w) v).atBoundary = true ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((fun (w : Vt.Vt) => w) v) ∧
            ((fun (w : Vt.Vt) => w) v).getPen = v.getPen ∧
            ((fun (w : Vt.Vt) => w) v).getModes = v.getModes ∧
            ((fun (w : Vt.Vt) => w) v).scrollback = v.scrollback ∧
            ((fun (w : Vt.Vt) => w) v).windowTitle = v.windowTitle ∧
            ((fun (w : Vt.Vt) => w) v).repeats = v.repeats ∧
            Vt.Vt.Decodable ((fun (w : Vt.Vt) => w) v) := by
  sorry

@[kills quiesce_forgets]
theorem quiesce_forgets_rejects_undecodable :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (fun (_ : Vt.Vt) => False) v →
          (Vt.Vt.quiesce v).atBoundary = true ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Vt.quiesce v) ∧
            (Vt.Vt.quiesce v).getPen = v.getPen ∧
            (Vt.Vt.quiesce v).getModes = v.getModes ∧
            (Vt.Vt.quiesce v).scrollback = v.scrollback ∧
            (Vt.Vt.quiesce v).windowTitle = v.windowTitle ∧
            (Vt.Vt.quiesce v).repeats = v.repeats ∧
            (fun (_ : Vt.Vt) => False) (Vt.Vt.quiesce v) := by
  sorry

@[kills quiesce_forgets]
theorem quiesce_forgets_rejects_repeatless :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce)
            Vt.Vt.Decodable v →
          (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).atBoundary = true ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v) ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).getPen = v.getPen ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).getModes = v.getModes ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).scrollback = v.scrollback ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).windowTitle = v.windowTitle ∧
            (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v).repeats = v.repeats ∧
            Vt.Vt.Decodable (Vt.Ref.repeatless Vt.Vt.feed Vt.Vt.quiesce v) := by
  sorry

theorem quiesce_keeps (v : Vt.Vt) (pre : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (unfinished : Vt.Unfinished pre) :
    Vt.Vt.quiesce (v.feed pre) = v := by sorry

@[kills quiesce_keeps]
theorem quiesce_keeps_rejects_keeps :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (fun (w : Vt.Vt) => w) Vt.Vt.Decodable v →
          v.atBoundary = true → Vt.Unfinished pre → (fun (w : Vt.Vt) => w) (v.feed pre) = v := by
  sorry

@[kills quiesce_keeps]
theorem quiesce_keeps_rejects_tabless :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (Vt.Ref.tabless Vt.Vt.feed Vt.Vt.quiesce)
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Unfinished pre → Vt.Ref.tabless Vt.Vt.feed Vt.Vt.quiesce (v.feed pre) = v := by
  sorry

@[kills quiesce_keeps]
theorem quiesce_keeps_rejects_resaves :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.quiesce)
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Unfinished pre → Vt.Ref.resaves Vt.Vt.feed Vt.Vt.quiesce (v.feed pre) = v := by
  sorry

@[witness quiesce_keeps]
theorem quiesce_keeps_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := by
  sorry

@[witness quiesce_forgets]
theorem quiesce_forgets_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem fit_keeps (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    v.fit = v := by sorry

@[kills fit_keeps]
theorem fit_keeps_rejects_resets :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.resets Vt.Vt.feed v = v := by
  sorry

@[witness fit_keeps]
theorem fit_keeps_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem fit_relays (v : Vt.Vt) :
    Vt.Relayed Vt.sbCap Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd
        Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds
        Vt.stick Vt.Vt.getModes Vt.Vt.atBoundary v ∧
      v.fit.getPen = v.getPen ∧
      v.fit.getModes = v.getModes ∧
      v.fit.getSlots = v.getSlots ∧
      v.fit.windowTitle = v.windowTitle ∧
      v.fit.repeats = v.repeats ∧ v.fit.atBoundary = v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_unfitted :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed Vt.Ref.unfitted Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
            Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.unfitted v).getPen = v.getPen ∧
          (Vt.Ref.unfitted v).getModes = v.getModes ∧
          (Vt.Ref.unfitted v).getSlots = v.getSlots ∧
          (Vt.Ref.unfitted v).windowTitle = v.windowTitle ∧
          (Vt.Ref.unfitted v).repeats = v.repeats ∧
          (Vt.Ref.unfitted v).atBoundary = v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_resets :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.colCount Vt.Vt.rowCount
            Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds Vt.Vt.cursorWaits
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.resets Vt.Vt.feed v).getPen = v.getPen ∧
          (Vt.Ref.resets Vt.Vt.feed v).getModes = v.getModes ∧
          (Vt.Ref.resets Vt.Vt.feed v).getSlots = v.getSlots ∧
          (Vt.Ref.resets Vt.Vt.feed v).windowTitle = v.windowTitle ∧
          (Vt.Ref.resets Vt.Vt.feed v).repeats = v.repeats ∧
          (Vt.Ref.resets Vt.Vt.feed v).atBoundary = v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_altKept :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed (Vt.Ref.altKept Vt.Vt.fit Vt.stick) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).getPen = v.getPen ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).getModes = v.getModes ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).getSlots = v.getSlots ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).windowTitle = v.windowTitle ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).repeats = v.repeats ∧
          (Vt.Ref.altKept Vt.Vt.fit Vt.stick v).atBoundary = v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_cramped :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).getPen =
            v.getPen ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).getModes =
            v.getModes ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).getSlots =
            v.getSlots ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).repeats =
            v.repeats ∧
          (Vt.Ref.cramped Vt.Vt.resize Vt.Vt.fit Vt.Vt.colCount Vt.Vt.rowCount v).atBoundary =
            v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_unpends :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
              Vt.Vt.atBoundary)
            Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick
            Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).getPen =
            v.getPen ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).getModes =
            v.getModes ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).getSlots =
            v.getSlots ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).repeats =
            v.repeats ∧
          (Vt.Ref.unpends Vt.Vt.feed Vt.Vt.fit Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.repeats
                Vt.Vt.atBoundary v).atBoundary =
            v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_keepsPending :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats
              Vt.Vt.atBoundary)
            Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick
            Vt.Vt.getModes Vt.Vt.atBoundary v ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).getPen =
            v.getPen ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).getModes =
            v.getModes ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).getSlots =
            v.getSlots ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).repeats =
            v.repeats ∧
          (Vt.Ref.keepsPending Vt.Vt.feed Vt.Vt.fit Vt.Vt.cursorWaits Vt.Vt.repeats Vt.Vt.atBoundary
                v).atBoundary =
            v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_resaves :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).getPen = v.getPen ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).getModes = v.getModes ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).getSlots = v.getSlots ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).windowTitle = v.windowTitle ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).repeats = v.repeats ∧
          (Vt.Ref.resaves Vt.Vt.feed Vt.Vt.fit v).atBoundary = v.atBoundary := by
  sorry

@[kills fit_relays]
theorem fit_relays_rejects_untabs :
    ¬∀ (v : Vt.Vt),
        Vt.Relayed Vt.sbCap Vt.Vt.feed
            (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary) Vt.Vt.colCount
            Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos Vt.Vt.cursorHolds
            Vt.Vt.cursorWaits Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick Vt.Vt.getModes
            Vt.Vt.atBoundary v ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).getPen = v.getPen ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).getModes =
            v.getModes ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).getSlots =
            v.getSlots ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).windowTitle =
            v.windowTitle ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).repeats =
            v.repeats ∧
          (Vt.Ref.untabs Vt.Vt.feed Vt.Vt.fit Vt.Vt.repeats Vt.Vt.atBoundary v).atBoundary =
            v.atBoundary := by
  sorry

theorem cursorWaits_print (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (wide : 2 ≤ v.colCount) :
    v.cursorWaits = Vt.Ref.pends Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getRow v := by
  sorry

@[kills cursorWaits_print]
theorem cursorWaits_print_rejects_neverWaits :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          2 ≤ v.colCount →
          Vt.Ref.neverWaits v =
            Vt.Ref.pends Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getRow v := by
  sorry

@[witness cursorWaits_print]
theorem cursorWaits_print_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
      (_ : v.atBoundary = true), 2 ≤ v.colCount := by
  sorry

theorem cursorWaits_last (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (waits : v.cursorWaits = true) : v.cursorPos.1 + 1 = v.colCount := by sorry

@[kills cursorWaits_last]
theorem cursorWaits_last_rejects_alwaysWaits :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.alwaysWaits v = true → v.cursorPos.1 + 1 = v.colCount := by
  sorry

@[witness cursorWaits_last]
theorem cursorWaits_last_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.cursorWaits = true := by
  sorry

theorem cursorHolds_saved (v : Vt.Vt) (between : v.atBoundary = true) :
    v.cursorHolds = (v.feed (Vt.Ref.Seq.bytes .decsc)).savedCursor.pending := by sorry

@[kills cursorHolds_saved]
theorem cursorHolds_saved_rejects_neverWaits :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Ref.neverWaits v = (v.feed (Vt.Ref.Seq.bytes .decsc)).savedCursor.pending := by
  sorry

@[kills cursorHolds_saved]
theorem cursorHolds_saved_rejects_alwaysWaits :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Ref.alwaysWaits v = (v.feed (Vt.Ref.Seq.bytes .decsc)).savedCursor.pending := by
  sorry

@[witness cursorHolds_saved]
theorem cursorHolds_saved_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem cursorHolds_last (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (holds : v.cursorHolds = true) : v.cursorPos.1 + 1 = v.colCount := by sorry

@[kills cursorHolds_last]
theorem cursorHolds_last_rejects_alwaysWaits :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.Ref.alwaysWaits v = true → v.cursorPos.1 + 1 = v.colCount := by
  sorry

@[witness cursorHolds_last]
theorem cursorHolds_last_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.cursorHolds = true := by
  sorry

theorem feed_inert (v : Vt.Vt) (bytes : List UInt8) (between : v.atBoundary = true)
    (nonempty : bytes ≠ [])
    (inert : ∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) :
    v.feed bytes = v.feed [0x7F] := by sorry

@[kills feed_inert]
theorem feed_inert_rejects_print :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        v.atBoundary = true →
          bytes ≠ [] →
          (∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
          (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x7F then 0x3F else b))
              v bytes =
            (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x7F then 0x3F else b))
              v [0x7F] := by
  sorry

@[kills feed_inert]
theorem feed_inert_rejects_sub :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        v.atBoundary = true →
          bytes ≠ [] →
          (∀ b ∈ bytes, b = 0x7F ∨ b < 0x07 ∨ 0x0F < b ∧ b < 0x20 ∧ b ≠ 0x1B ∧ b ≠ 0x1A) →
          (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x18 then 0x1A else b))
              v bytes =
            (fun (v : Vt.Vt) (bytes : List UInt8) =>
                v.feed (bytes.map fun b => if b = 0x18 then 0x1A else b))
              v [0x7F] := by
  sorry

@[witness feed_inert]
theorem feed_inert_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := by sorry

theorem del_forgets (v : Vt.Vt) (between : v.atBoundary = true) :
    (v.feed [0x7F]).repeats = none ∧
      Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (v.feed [0x7F]) ∧
      (v.feed [0x7F]).getPen = v.getPen ∧
      (v.feed [0x7F]).getModes = v.getModes ∧
      (v.feed [0x7F]).scrollback = v.scrollback ∧
      (v.feed [0x7F]).windowTitle = v.windowTitle ∧
      (v.feed [0x7F]).atBoundary = true ∧
      (v.repeats = none → v.feed [0x7F] = v) ∧
      ∀ b : UInt8, b < 0x80 → b ≠ 0x1B → (v.feed [0x7F]).feed [b] = v.feed [b] := by
  sorry

@[kills del_forgets]
theorem del_forgets_rejects_kept :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).repeats = none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]) ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).getPen = v.getPen ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).getModes = v.getModes ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).scrollback = v.scrollback ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).windowTitle = v.windowTitle ∧
            (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F]).atBoundary = true ∧
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F] = v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed (Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [0x7F])
                    [b] =
                  Vt.Ref.readsAs [0x7F] [] Vt.Vt.feed v [b] := by
  sorry

@[kills del_forgets]
theorem del_forgets_rejects_backspace :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).repeats = none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]) ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).getPen = v.getPen ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).getModes = v.getModes ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).scrollback = v.scrollback ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).windowTitle = v.windowTitle ∧
            (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]).atBoundary = true ∧
            (v.repeats = none → Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F] = v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed
                    (Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [0x7F]) [b] =
                  Vt.Ref.readsAs [0x7F] [0x08] Vt.Vt.feed v [b] := by
  sorry

@[kills del_forgets]
theorem del_forgets_rejects_tabless :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).repeats =
              none ∧
            Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                [0x7F]) ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).getPen =
              v.getPen ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).getModes =
              v.getModes ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).scrollback =
              v.scrollback ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).windowTitle =
              v.windowTitle ∧
            (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F]).atBoundary =
              true ∧
            (v.repeats = none →
              Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                  [0x7F] =
                v) ∧
            ∀ b : UInt8,
              b < 0x80 →
                b ≠ 0x1B →
                Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats
                      v [0x7F])
                    [b] =
                  Vt.Ref.whileHeld [0x7F] [0x7F, 0x1B, 0x5B, 0x33, 0x67] Vt.Vt.feed Vt.Vt.repeats v
                    [b] := by
  sorry

@[witness del_forgets]
theorem del_forgets_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem unimplemented_keeps (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8)
    (between : v.atBoundary = true) (unimplemented : Vt.Unimplemented marker params final) :
    v.feed (Stream.Token.csi marker params final).bytes = v.feed [0x7F] := by sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_unmarked :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.markerless Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.markerless Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_graphics_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
              (Vt.Ref.csi [1, 1, 0] 0x53) Vt.Vt.feed v
              (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [1, 1, 0] 0x53).bytes
              (Vt.Ref.csi [1, 1, 0] 0x53) Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_title_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x54).bytes (Vt.Ref.csi [] 0x54)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x54).bytes (Vt.Ref.csi [] 0x54)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_cursor_save :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [1] 0x73).bytes (Vt.Ref.csi [] 0x73)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [1] 0x73).bytes (Vt.Ref.csi [] 0x73)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_margins_down :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x65).bytes (Vt.Ref.csi [] 0x65)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x65).bytes (Vt.Ref.csi [] 0x65)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_format_home :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x66).bytes (Vt.Ref.csi [] 0x66)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [] 0x66).bytes (Vt.Ref.csi [] 0x66)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_format_tabs :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [3] 0x67).bytes (Vt.Ref.csi [3] 0x67)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [3] 0x67).bytes (Vt.Ref.csi [3] 0x67)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_marked_erase :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [2] 0x4A).bytes (Vt.Ref.csi [2] 0x4A)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [2] 0x4A).bytes (Vt.Ref.csi [2] 0x4A)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_marked_insert :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [4] 0x68).bytes (Vt.Ref.csi [4] 0x68)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3E) [4] 0x68).bytes (Vt.Ref.csi [4] 0x68)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[kills unimplemented_keeps]
theorem unimplemented_keeps_rejects_mouse_scroll :
    ¬∀ (v : Vt.Vt) (marker : Option UInt8) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          Vt.Unimplemented marker params final →
          Vt.Ref.readsAs (Stream.Token.csi none [1, 1, 1, 1, 2] 0x54).bytes (Vt.Ref.csi [1] 0x54)
              Vt.Vt.feed v (Stream.Token.csi marker params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi none [1, 1, 1, 1, 2] 0x54).bytes (Vt.Ref.csi [1] 0x54)
              Vt.Vt.feed v [0x7F] := by
  sorry

@[witness unimplemented_keeps]
theorem unimplemented_keeps_applies :
    ∃ (v : Vt.Vt) (_ : Option UInt8) (_ : List Nat) (_ : UInt8), v.atBoundary = true := by sorry

theorem selective_erase (v : Vt.Vt) (params : List Nat) (final : UInt8)
    (between : v.atBoundary = true) (erases : final = 0x4A ∨ final = 0x4B) :
    v.feed (Stream.Token.csi (some 0x3F) params final).bytes =
      v.feed (Stream.Token.csi none params final).bytes := by
  sorry

@[kills selective_erase]
theorem selective_erase_rejects_decsed_ignored :
    ¬∀ (v : Vt.Vt) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          (final = 0x4A ∨ final = 0x4B) →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4A).bytes [] Vt.Vt.feed v
              (Stream.Token.csi (some 0x3F) params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4A).bytes [] Vt.Vt.feed v
              (Stream.Token.csi none params final).bytes := by
  sorry

@[kills selective_erase]
theorem selective_erase_rejects_decsel_ignored :
    ¬∀ (v : Vt.Vt) (params : List Nat) (final : UInt8),
        v.atBoundary = true →
          (final = 0x4A ∨ final = 0x4B) →
          Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4B).bytes [] Vt.Vt.feed v
              (Stream.Token.csi (some 0x3F) params final).bytes =
            Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2] 0x4B).bytes [] Vt.Vt.feed v
              (Stream.Token.csi none params final).bytes := by
  sorry

@[witness selective_erase]
theorem selective_erase_applies :
    ∃ (v : Vt.Vt) (_ : List Nat) (_ : UInt8), v.atBoundary = true := by sorry

theorem late_marker_keeps (v : Vt.Vt) (body : List UInt8) (final : UInt8)
    (between : v.atBoundary = true) (late : Vt.LateMarked body)
    (ends : 0x40 ≤ final ∧ final ≤ 0x7E) :
    v.feed ([0x1B, 0x5B] ++ body ++ [final]) = v.feed [0x7F] := by sorry

@[kills late_marker_keeps]
theorem late_marker_keeps_rejects_remarked :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (final : UInt8),
        v.atBoundary = true →
          Vt.LateMarked body →
          0x40 ≤ final ∧ final ≤ 0x7E →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x3E, 0x31, 0x3F, 0x68] [0x1B, 0x5B, 0x3F, 0x31, 0x68]
              Vt.Vt.feed v ([0x1B, 0x5B] ++ body ++ [final]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x3E, 0x31, 0x3F, 0x68] [0x1B, 0x5B, 0x3F, 0x31, 0x68]
              Vt.Vt.feed v [0x7F] := by
  sorry

@[witness late_marker_keeps]
theorem late_marker_keeps_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by sorry

theorem feed_cancels (v : Vt.Vt) (pre : List UInt8) (k : UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre) (escaped : pre.head? = some 0x1B)
    (cancels : k = 0x18 ∨ k = 0x1A) : v.feed (pre ++ [k]) = v.feed [k] := by sorry

@[kills feed_cancels]
theorem feed_cancels_rejects_csi_kept :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x18] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x18] [0x1B, 0x5B] Vt.Vt.feed v [k] := by
  sorry

@[kills feed_cancels]
theorem feed_cancels_rejects_osc_kept :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x1A] [0x1B, 0x5D] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x1A] [0x1B, 0x5D] Vt.Vt.feed v [k] := by
  sorry

@[kills feed_cancels]
theorem feed_cancels_rejects_printed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (k : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          pre.head? = some 0x1B →
          (k = 0x18 ∨ k = 0x1A) →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x18] [0x5B, 0x31] Vt.Vt.feed v (pre ++ [k]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x18] [0x5B, 0x31] Vt.Vt.feed v [k] := by
  sorry

@[witness feed_cancels]
theorem feed_cancels_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by
  sorry

theorem c1_ignored (v : Vt.Vt) (c : Char)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (c1 : 0x80 ≤ c.toNat ∧ c.toNat < 0xA0) :
    v.feed (String.utf8EncodeChar c) = v.feed [0x7F] := by sorry

@[kills c1_ignored]
theorem c1_ignored_rejects_replaced :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x9B] [0xEF, 0xBF, 0xBD] Vt.Vt.feed v [0x7F] := by
  sorry

@[kills c1_ignored]
theorem c1_ignored_rejects_executed :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x85] [0x1B, 0x45] Vt.Vt.feed v [0x7F] := by
  sorry

@[kills c1_ignored]
theorem c1_ignored_rejects_skipped :
    ¬∀ (v : Vt.Vt) (c : Char),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          0x80 ≤ c.toNat ∧ c.toNat < 0xA0 →
          Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed v (String.utf8EncodeChar c) =
            Vt.Ref.readsAs [0xC2, 0x80] [] Vt.Vt.feed v [0x7F] := by
  sorry

@[witness c1_ignored]
theorem c1_ignored_applies :
    ∃ (v : Vt.Vt) (_ : Char) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := by
  sorry

theorem high_folded (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) (high : 0xA0 ≤ b ∧ b < 0xFF) :
    v.feed (pre ++ [b]) = v.feed (pre ++ [b - 0x80]) := by sorry

@[kills high_folded]
theorem high_folded_rejects_csi_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  sorry

@[kills high_folded]
theorem high_folded_rejects_csi_cancelled :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B, 0x18] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0xC2] [0x1B, 0x5B, 0x18] Vt.Vt.feed v
              (pre ++ [b - 0x80]) := by
  sorry

@[kills high_folded]
theorem high_folded_rejects_esc_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0xC2] [0x1B] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0xC2] [0x1B] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  sorry

@[kills high_folded]
theorem high_folded_rejects_inter_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0xA0 ≤ b ∧ b < 0xFF →
          Vt.Ref.readsAs [0x1B, 0x28, 0xB0] [0x1B, 0x28] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0x1B, 0x28, 0xB0] [0x1B, 0x28] Vt.Vt.feed v (pre ++ [b - 0x80]) := by
  sorry

@[witness high_folded]
theorem high_folded_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by
  sorry

theorem c1_inside (v : Vt.Vt) (pre : List UInt8) (c b : UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) (c1 : 0x80 ≤ c ∧ c < 0xA0) :
    (0x21 ≤ b ∧ b ≤ 0x7F → v.feed (pre ++ [c, b]) = v.feed (pre ++ [b])) ∧
      (¬(0x21 ≤ b ∧ b ≤ 0x7F) → v.feed (pre ++ [c, b]) = v.feed [b]) ∧
      v.feed (pre ++ [0xFF]) = v.feed [0x7F] := by
  sorry

@[kills c1_inside]
theorem c1_inside_rejects_aborted :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x6D] [0x6D] Vt.Vt.feed v [0x7F] := by
  sorry

@[kills c1_inside]
theorem c1_inside_rejects_resumed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                  (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v
                (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0x9B, 0x20] [0x1B, 0x5B, 0x20] Vt.Vt.feed v [0x7F] := by
  sorry

@[kills c1_inside]
theorem c1_inside_rejects_ff_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c b : UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          0x80 ≤ c ∧ c < 0xA0 →
          (0x21 ≤ b ∧ b ≤ 0x7F →
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [b])) ∧
            (¬(0x21 ≤ b ∧ b ≤ 0x7F) →
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c, b]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v [b]) ∧
            Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0xFF]) =
              Vt.Ref.readsAs [0x1B, 0x5B, 0xFF] [0x1B, 0x5B] Vt.Vt.feed v [0x7F] := by
  sorry

@[witness c1_inside]
theorem c1_inside_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ : UInt8), v.atBoundary = true := by sorry

theorem escape_ends (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (inside : Vt.OpenString pre) (escape : 0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C) :
    v.feed (pre ++ [0x1B, b]) = v.feed [0x1B, b] := by sorry

@[kills escape_ends]
theorem escape_ends_rejects_absorbed :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x37] [0x1B, 0x5D] Vt.Vt.feed v (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x37] [0x1B, 0x5D] Vt.Vt.feed v [0x1B, b] := by
  sorry

@[kills escape_ends]
theorem escape_ends_rejects_terminated :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x37]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07, 0x1B, 0x37] Vt.Vt.feed v (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x37]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x07, 0x1B, 0x37] Vt.Vt.feed v [0x1B, b] := by
  sorry

@[kills escape_ends]
theorem escape_ends_rejects_sos_rings :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.OpenString pre →
          0x20 ≤ b ∧ b ≤ 0x7E ∧ b ≠ 0x5C →
          Vt.Ref.readsAs [0x1B, 0x58, 0x07, 0x1B, 0x37] [0x07, 0x1B, 0x58, 0x1B, 0x37] Vt.Vt.feed v
              (pre ++ [0x1B, b]) =
            Vt.Ref.readsAs [0x1B, 0x58, 0x07, 0x1B, 0x37] [0x07, 0x1B, 0x58, 0x1B, 0x37] Vt.Vt.feed
              v [0x1B, b] := by
  sorry

@[witness escape_ends]
theorem escape_ends_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by
  sorry

theorem controls_kept (v : Vt.Vt) (body : List UInt8) (c f : UInt8) (between : v.atBoundary = true)
    (control : c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) :
    ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
        0x30 ≤ f ∧ f ≤ 0x7E →
        Vt.Ref.Ends body f → v.feed (0x1B :: body ++ [c, f]) = v.feed (c :: 0x1B :: body ++ [f])) ∧
      ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
        0x40 ≤ f ∧ f ≤ 0x7E →
        f ≠ 0x62 →
        v.feed (0x1B :: 0x5B :: body ++ [c, f]) = v.feed (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  sorry

@[kills controls_kept]
theorem controls_kept_rejects_dropped :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v (0x1B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x1B, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  sorry

@[kills controls_kept]
theorem controls_kept_rejects_aborted :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v (0x1B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.readsAs [0x1B, 0x0D, 0x37] [0x0D, 0x37] Vt.Vt.feed v
                  (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  sorry

@[kills controls_kept]
theorem controls_kept_rejects_lost_parameter :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x08, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  sorry

@[kills controls_kept]
theorem controls_kept_rejects_dropped_inside :
    ¬∀ (v : Vt.Vt) (body : List UInt8) (c f : UInt8),
        v.atBoundary = true →
          c < 0x20 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A →
          ((∀ i ∈ body, 0x20 ≤ i ∧ i ≤ 0x2F) →
              0x30 ≤ f ∧ f ≤ 0x7E →
              Vt.Ref.Ends body f →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: body ++ [f])) ∧
            ((∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) →
              0x40 ≤ f ∧ f ≤ 0x7E →
              f ≠ 0x62 →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (0x1B :: 0x5B :: body ++ [c, f]) =
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08, 0x43] [0x1B, 0x5B, 0x32, 0x43] Vt.Vt.feed
                  Vt.Vt.repeats v (c :: 0x1B :: 0x5B :: body ++ [f])) := by
  sorry

@[witness controls_kept]
theorem controls_kept_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ : UInt8), v.atBoundary = true := by sorry

theorem resize_amid (v : Vt.Vt) (pre : List UInt8) (cols rows : Nat) (between : v.atBoundary = true)
    (held : Vt.Unfinished pre) : (v.feed pre).resize cols rows = (v.resize cols rows).feed pre := by
  sorry

@[kills resize_amid]
theorem resize_amid_rejects_reset :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (cols rows : Nat),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.resetsParser Vt.Vt.resize Vt.Vt.quiesce (v.feed pre) cols rows =
            (Vt.resetsParser Vt.Vt.resize Vt.Vt.quiesce v cols rows).feed pre := by
  sorry

@[witness resize_amid]
theorem resize_amid_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : Nat) (_ : Nat), v.atBoundary = true := by sorry

theorem string_controls (v : Vt.Vt) (pre data : List UInt8) (c : UInt8)
    (between : v.atBoundary = true) :
    (Vt.OpenString pre →
        (c < 0x20 ∨ c = 0x7F) →
        c ≠ 0x18 →
        c ≠ 0x1A →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        v.feed (pre ++ [0x1B, c, 0x5C]) = v.feed (c :: pre ++ [0x1B, 0x5C])) ∧
      (Vt.OpenCommand pre →
        (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
        v.feed (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
          v.feed (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  sorry

@[kills string_controls]
theorem string_controls_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5F, 0x1B, 0x0D, 0x5C] [0x1B, 0x5F, 0x1B, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  sorry

@[kills string_controls]
theorem string_controls_rejects_cancelled :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x0D, 0x5C]
                  [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x18, 0x0D, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  sorry

@[kills string_controls]
theorem string_controls_rejects_silent_bell :
    ¬∀ (v : Vt.Vt) (pre data : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenString pre →
              (c < 0x20 ∨ c = 0x7F) →
              c ≠ 0x18 →
              c ≠ 0x1A →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ [0x1B, c, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (c :: pre ++ [0x1B, 0x5C])) ∧
            (Vt.OpenCommand pre →
              (∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
              Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (pre ++ 0x07 :: data ++ [0x1B, 0x5C]) =
                Vt.Ref.readsAs [0x1B, 0x50, 0x07, 0x1B, 0x5C] [0x1B, 0x50, 0x1B, 0x5C] Vt.Vt.feed v
                  (0x07 :: pre ++ data ++ [0x1B, 0x5C])) := by
  sorry

@[witness string_controls]
theorem string_controls_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by sorry

theorem osc_escape_bell (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (inside : Vt.OpenOsc pre) : v.feed (pre ++ [0x1B, 0x07]) = v.feed (pre ++ [0x1B, 0x5C]) := by
  sorry

@[kills osc_escape_bell]
theorem osc_escape_bell_rejects_open :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.OpenOsc pre →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x07]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x5C]) := by
  sorry

@[kills osc_escape_bell]
theorem osc_escape_bell_rejects_rung :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.OpenOsc pre →
          Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x5C, 0x07] Vt.Vt.feed v (pre ++ [0x1B, 0x07]) =
            Vt.Ref.readsAs [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x07]
              [0x1B, 0x5D, 0x32, 0x3B, 0x78, 0x1B, 0x5C, 0x07] Vt.Vt.feed v
              (pre ++ [0x1B, 0x5C]) := by
  sorry

@[witness osc_escape_bell]
theorem osc_escape_bell_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := by sorry

theorem escape_inside (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true) :
    (Vt.OpenSequence pre → v.feed (pre ++ [0x1B]) = v.feed [0x1B]) ∧
      (Vt.OpenString pre → v.feed (pre ++ [0x1B, 0x1B]) = v.feed (pre ++ [0x1B])) := by
  sorry

@[kills escape_inside]
theorem escape_inside_rejects_ignored :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v [0x1B]) ∧
            (Vt.OpenString pre →
              Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B, 0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x1B] [0x1B, 0x5B, 0x31] Vt.Vt.feed v
                  (pre ++ [0x1B])) := by
  sorry

@[kills escape_inside]
theorem escape_inside_rejects_abandoned :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v [0x1B]) ∧
            (Vt.OpenString pre →
              Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B, 0x1B]) =
                Vt.Ref.readsAs [0x1B, 0x5D, 0x1B, 0x1B] [0x1B] Vt.Vt.feed v (pre ++ [0x1B])) := by
  sorry

@[witness escape_inside]
theorem escape_inside_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := by sorry

theorem del_inside (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (opening : Vt.Ref.Opening pre) : v.feed (pre ++ [0x7F]) = v.feed pre := by sorry

@[kills del_inside]
theorem del_inside_rejects_ended :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.Ref.Opening pre →
          Vt.Ref.readsAs [0x1B, 0x5B, 0x7F] [0x7F] Vt.Vt.feed v (pre ++ [0x7F]) =
            Vt.Ref.readsAs [0x1B, 0x5B, 0x7F] [0x7F] Vt.Vt.feed v pre := by
  sorry

@[witness del_inside]
theorem del_inside_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := by sorry

theorem controls_inside (v : Vt.Vt) (pre : List UInt8) (c : UInt8) (between : v.atBoundary = true) :
    (Vt.OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (v.feed (pre ++ [c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [c]) = v.feed (c :: pre))) ∧
      (Vt.OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        (v.feed (pre ++ [0x1B, c])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x1B, c]) = v.feed (c :: pre ++ [0x1B]))) ∧
      (Vt.OpenCommand pre →
        (v.feed (pre ++ [0x07])).repeats = v.repeats ∧
          (v.repeats = none → v.feed (pre ++ [0x07]) = v.feed (0x07 :: pre))) := by
  sorry

@[kills controls_inside]
theorem controls_inside_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x07] [0x1B, 0x5B] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  sorry

@[kills controls_inside]
theorem controls_inside_rejects_escape_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x1B, 0x07] [0x1B, 0x50, 0x1B] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  sorry

@[kills controls_inside]
theorem controls_inside_rejects_silent_bell :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x50, 0x07] [0x1B, 0x50] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  sorry

@[kills controls_inside]
theorem controls_inside_rejects_repeatless :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (c :: pre))) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x1B, c])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x1B, c]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (c :: pre ++ [0x1B]))) ∧
            (Vt.OpenCommand pre →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x07])).repeats =
                  v.repeats ∧
                (v.repeats = none →
                  Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (pre ++ [0x07]) =
                    Vt.Ref.readsAs [0x1B, 0x5B, 0x0A] [0x7F, 0x1B, 0x5B, 0x0A] Vt.Vt.feed v
                      (0x07 :: pre))) := by
  sorry

@[witness controls_inside]
theorem controls_inside_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by sorry

theorem controls_between (v : Vt.Vt) (pre : List UInt8) (c : UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) :
    (Vt.OpenSequence pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.Vt.quiesce (v.feed (pre ++ [c]))).feed [0x7F] = v.feed [c] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [c]))).feed pre = v.feed (pre ++ [c])) ∧
      (Vt.OpenString pre →
        c < 0x20 →
        c ≠ 0x18 →
        c ≠ 0x1A →
        c ≠ 0x1B →
        (Vt.OpenOsc pre → c ≠ 0x07) →
        (Vt.Vt.quiesce (v.feed (pre ++ [0x1B, c]))).feed [0x7F] = v.feed [c] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [0x1B, c]))).feed (pre ++ [0x1B]) =
            v.feed (pre ++ [0x1B, c])) ∧
      (Vt.OpenCommand pre →
        (Vt.Vt.quiesce (v.feed (pre ++ [0x07]))).feed [0x7F] = v.feed [0x07] ∧
          (Vt.Vt.quiesce (v.feed (pre ++ [0x07]))).feed pre = v.feed (pre ++ [0x07])) := by
  sorry

@[kills controls_between]
theorem controls_between_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [c])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [c])) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x1B, c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x1B, c])))
                    (pre ++ [0x1B]) =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [0x1B, c])) ∧
            (Vt.OpenCommand pre →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x07])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    [0x07] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                        (pre ++ [0x07])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v
                    (pre ++ [0x07])) := by
  sorry

@[kills controls_between]
theorem controls_between_rejects_lost_parameter :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (c : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (Vt.OpenSequence pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [c])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [c])) ∧
            (Vt.OpenString pre →
              c < 0x20 →
              c ≠ 0x18 →
              c ≠ 0x1A →
              c ≠ 0x1B →
              (Vt.OpenOsc pre → c ≠ 0x07) →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x1B, c])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [c] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x1B, c])))
                    (pre ++ [0x1B]) =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [0x1B, c])) ∧
            (Vt.OpenCommand pre →
              Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x07])))
                    [0x7F] =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v [0x07] ∧
                Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats
                    (Vt.Vt.quiesce
                      (Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                        Vt.Vt.repeats v (pre ++ [0x07])))
                    pre =
                  Vt.Ref.whileHeld [0x1B, 0x5B, 0x32, 0x08] [0x1B, 0x5B, 0x08] Vt.Vt.feed
                    Vt.Vt.repeats v (pre ++ [0x07])) := by
  sorry

@[witness controls_between]
theorem controls_between_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := by
  sorry

theorem feed_decodes (v : Vt.Vt) (bytes : List UInt8) (b : UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (high : ∀ x ∈ bytes, 0x80 ≤ x) (ascii : b < 0x80) :
    v.feed (bytes ++ [b]) =
      v.feed ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  sorry

@[kills feed_decodes]
theorem feed_decodes_rejects_overlong :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0xC1, 0x81, 0x41] [0x41, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  sorry

@[kills feed_decodes]
theorem feed_decodes_rejects_truncated_dropped :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0xE2, 0x82, 0x41] [0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  sorry

@[kills feed_decodes]
theorem feed_decodes_rejects_continuations_merged :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v (bytes ++ [b]) =
            Vt.Ref.readsAs [0x80, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  sorry

@[kills feed_decodes]
theorem feed_decodes_rejects_surrogate_merged :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8) (b : UInt8),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          (∀ x ∈ bytes, 0x80 ≤ x) →
          b < 0x80 →
          Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              (bytes ++ [b]) =
            Vt.Ref.readsAs [0xED, 0xA0, 0x80, 0x41] [0xEF, 0xBF, 0xBD, 0x41] Vt.Vt.feed v
              ((Vt.Ref.decode bytes).flatMap String.utf8EncodeChar ++ [b]) := by
  sorry

@[witness feed_decodes]
theorem feed_decodes_applies :
    ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := by
  sorry

theorem char_cut (v : Vt.Vt) (pre : List UInt8) (b : UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre)
    (cut : Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b]) :
    v.feed (pre ++ [b]) = v.feed [0xEF, 0xBF, 0xBD, b] := by sorry

@[kills char_cut]
theorem char_cut_rejects_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b] →
          Vt.Ref.readsAs [0xC2, 0x41] [0x41] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0xC2, 0x41] [0x41] Vt.Vt.feed v [0xEF, 0xBF, 0xBD, b] := by
  sorry

@[kills char_cut]
theorem char_cut_rejects_lead_dropped :
    ¬∀ (v : Vt.Vt) (pre : List UInt8) (b : UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.decode (pre ++ [b]) = '\uFFFD' :: Vt.Ref.decode [b] →
          Vt.Ref.readsAs [0xC2, 0xC2] [0xC2] Vt.Vt.feed v (pre ++ [b]) =
            Vt.Ref.readsAs [0xC2, 0xC2] [0xC2] Vt.Vt.feed v [0xEF, 0xBF, 0xBD, b] := by
  sorry

@[witness char_cut]
theorem char_cut_applies : ∃ (v : Vt.Vt) (_ : List UInt8) (_ : UInt8), v.atBoundary = true := by
  sorry

theorem vt_holds (v : Vt.Vt) (pre : List UInt8) (between : v.atBoundary = true)
    (unfinished : Vt.Unfinished pre) : v.feed pre = v.feed (Vt.Ref.held pre) := by sorry

@[kills vt_holds]
theorem vt_holds_rejects_newest :
    ¬∀ (v : Vt.Vt) (pre : List UInt8),
        v.atBoundary = true →
          Vt.Unfinished pre →
          Vt.Ref.oscNewest Vt.Vt.feed v pre = Vt.Ref.oscNewest Vt.Vt.feed v (Vt.Ref.held pre) := by
  sorry

@[witness vt_holds]
theorem vt_holds_applies : ∃ (v : Vt.Vt) (_ : List UInt8), v.atBoundary = true := by sorry

theorem repeatAtMost_eq_repeat (v : Vt.Vt) (cap count : Nat) (f : Vt.Vt → Vt.Vt) :
    v.repeatAtMost cap count f = Nat.repeat f (min count cap) v := by sorry

@[kills repeatAtMost_eq_repeat]
theorem repeatAtMost_eq_repeat_rejects_uncapped :
    ¬∀ (v : Vt.Vt) (cap count : Nat) (f : Vt.Vt → Vt.Vt),
        (fun (v : Vt.Vt) (_ count : Nat) (f : Vt.Vt → Vt.Vt) => Nat.repeat f count v) v cap count
            f =
          Nat.repeat f (min count cap) v := by
  sorry

theorem next_bounded {budget : Nat} {p q : Replay.Plan} {bytes : Render.Bytes}
    (h : Replay.next budget p = some (bytes, q)) : bytes.length ≤ budget := by sorry

@[kills next_bounded]
theorem next_bounded_rejects_overrun :
    ¬∀ {budget : Nat} {p q : Replay.Plan} {bytes : Render.Bytes},
        Replay.overrun budget p = some (bytes, q) → bytes.length ≤ budget := by
  sorry

@[witness next_bounded]
theorem next_bounded_applies :
    ∃ (budget : Nat) (p : Replay.Plan) (q : Replay.Plan) (bytes : Render.Bytes),
      Replay.next budget p = some (bytes, q) := by
  sorry

theorem screenText_text (v : Vt.Vt) :
    ∃ cs : List Char,
      Render.screenText v = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  sorry

@[kills screenText_text]
theorem screenText_text_rejects_escape :
    ¬∀ (v : Vt.Vt),
        ∃ cs : List Char,
          Render.escape v = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs,
              c = '\n' ∨
                (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  sorry

theorem screenText_rows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Render.screenText v =
      ((List.range v.rowCount).flatMap fun y => Render.rowLine (v.getRow y) ++ ['\n']).flatMap
        String.utf8EncodeChar := by
  sorry

@[kills screenText_rows]
theorem screenText_rows_rejects_blank :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          (fun (_ : Vt.Vt) => ([] : Render.Bytes)) v =
            ((List.range v.rowCount).flatMap fun y => Render.rowLine (v.getRow y) ++ ['\n']).flatMap
              String.utf8EncodeChar := by
  sorry

@[witness screenText_rows]
theorem screenText_rows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem history_text (v : Vt.Vt) :
    ∃ cs : List Char,
      Render.history v = cs.flatMap String.utf8EncodeChar ∧
        ∀ c ∈ cs,
          c = '\n' ∨ (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  sorry

@[kills history_text]
theorem history_text_rejects_escape :
    ¬∀ (v : Vt.Vt),
        ∃ cs : List Char,
          Render.escape v = cs.flatMap String.utf8EncodeChar ∧
            ∀ c ∈ cs,
              c = '\n' ∨
                (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F ∧ ¬(0x80 ≤ c.toNat ∧ c.toNat < 0xA0)) := by
  sorry

theorem history_rows (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Render.history v =
      ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
            Render.rowLine row ++ ['\n']).flatMap
        String.utf8EncodeChar := by
  sorry

@[kills history_rows]
theorem history_rows_rejects_blank :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          (fun (_ : Vt.Vt) => ([] : Render.Bytes)) v =
            ((v.scrollback ++ (List.range v.rowCount).map v.getRow).flatMap fun row =>
                  Render.rowLine row ++ ['\n']).flatMap
              String.utf8EncodeChar := by
  sorry

@[witness history_rows]
theorem history_rows_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem writes_stated (v : Vt.Parser) (title : String) (width : Nat) :
    Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
      Title.update v title =
        (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
      Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
      ∀ (b : Bool),
        Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_escape :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.passesEscape title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_bell :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.passesBell title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_c1 :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.passesC1 title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_split :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.splits title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_eager :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.eager v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveAnsi width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_soft_reset :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.softReset Render.leaveAnsi width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_earlier :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.earlier width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_without_margins :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .margins width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_without_visit :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .alternateScreen width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_stops_late :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.stopsLate width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_link_first :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveMoved .link .mainScreen width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_without_palette :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .palette width = (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_without_foreground :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .foreground width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_without_background :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .background width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_without_cursor_colour :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveWithout .cursorColour width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

@[kills writes_stated]
theorem writes_stated_rejects_shape_first :
    ¬∀ (v : Vt.Parser) (title : String) (width : Nat),
        Title.ansi title = (Render.Write.title (Title.shown title)).bytes ∧
          Title.update v title =
            (if v.atBoundary then (Render.Write.title (Title.shown title)).bytes else []) ∧
          Render.leaveMoved .shape .steady width =
            (Render.handback width).flatMap Render.Write.bytes ∧
          ∀ (b : Bool),
            Render.leaveFrom b width = (Render.leaveWrites b width).flatMap Render.Write.bytes := by
  sorry

theorem leave_canonical_all (w : Vt.Vt) (h2 : 2 ≤ w.rowCount) (width : Nat) :
    (w.feed (Render.leaveAnsi width)).atBoundary = true ∧
      (w.feed (Render.leaveAnsi width)).getModes = ({} : Vt.Modes) ∧
      Vt.stick (w.feed (Render.leaveAnsi width)) =
        { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
          so := false, alt := false } ∧
      (w.feed (Render.leaveAnsi width)).getPen = ({} : Vt.Pen) ∧
      (w.feed (Render.leaveAnsi width)).windowTitle = "" ∧
      (w.colCount ≤ 65536 →
        ∀ (tabs : Nat),
          ((w.feed (Render.leaveAnsi w.colCount)).feed
                (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
            min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_escape :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.escape width)).atBoundary = true ∧
              (w.feed (Render.escape width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.escape width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.escape width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.escape width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.escape w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_without_paste :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .paste width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .paste width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .paste width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .paste width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .paste width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .paste w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_without_main_screen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .mainScreen width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .mainScreen width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .mainScreen width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .mainScreen width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .mainScreen width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .mainScreen w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_without_pen :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .pen width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .pen width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .pen width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .pen width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .pen width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .pen w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_without_title :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .title width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .title width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .title width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .title width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .title width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .title w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_earlier :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.earlier width)).atBoundary = true ∧
              (w.feed (Render.earlier width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.earlier width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.earlier width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.earlier width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.earlier w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_without_own_shape :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.leaveWithout .ownShape width)).atBoundary = true ∧
              (w.feed (Render.leaveWithout .ownShape width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.leaveWithout .ownShape width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.leaveWithout .ownShape width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.leaveWithout .ownShape width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.leaveWithout .ownShape w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[kills leave_canonical_all]
theorem leave_canonical_all_rejects_widthless :
    ¬∀ (w : Vt.Vt),
        2 ≤ w.rowCount →
          ∀ (width : Nat),
            (w.feed (Render.widthless width)).atBoundary = true ∧
              (w.feed (Render.widthless width)).getModes = ({} : Vt.Modes) ∧
              Vt.stick (w.feed (Render.widthless width)) =
                { rows := w.rowCount, top := 0, bot := w.rowCount - 1, g0 := false, g1 := false,
                  so := false, alt := false } ∧
              (w.feed (Render.widthless width)).getPen = ({} : Vt.Pen) ∧
              (w.feed (Render.widthless width)).windowTitle = "" ∧
              (w.colCount ≤ 65536 →
                ∀ (tabs : Nat),
                  ((w.feed (Render.widthless w.colCount)).feed
                        (0x0D :: List.replicate tabs 0x09)).cursorPos.1 =
                    min (8 * tabs) (w.colCount - 1)) := by
  sorry

@[witness leave_canonical_all]
theorem leave_canonical_all_applies : ∃ (w : Vt.Vt), 2 ≤ w.rowCount := by sorry

theorem leave_titles_last (w : Vt.Vt) (width k : Nat)
    (h : k < (Render.leaveFrom w.atBoundary width).length) :
    (w.feed ((Render.leaveFrom w.atBoundary width).take k)).windowTitle = w.windowTitle := by sorry

@[kills leave_titles_last]
theorem leave_titles_last_rejects_st_first :
    ¬∀ (w : Vt.Vt) (width k : Nat),
        k < (Render.stFirst w.atBoundary width).length →
          (w.feed ((Render.stFirst w.atBoundary width).take k)).windowTitle = w.windowTitle := by
  sorry

@[witness leave_titles_last]
theorem leave_titles_last_applies :
    ∃ (w : Vt.Vt) (width : Nat) (k : Nat), k < (Render.leaveFrom w.atBoundary width).length := by
  sorry

theorem leave_keys (width : Nat) : Keys.QuietsBoth (Render.leaveAnsi width) := by sorry

@[kills leave_keys]
theorem leave_keys_rejects_without_reset :
    ¬∀ (width : Nat), Keys.QuietsBoth (Render.leaveWithout .keysReset width) := by sorry

@[kills leave_keys]
theorem leave_keys_rejects_alt_flags_kept :
    ¬∀ (width : Nat), Keys.QuietsBoth (Render.altFlagsKept width) := by sorry

@[kills leave_keys]
theorem leave_keys_rejects_main_flags_kept :
    ¬∀ (width : Nat), Keys.QuietsBoth (Render.mainFlagsKept width) := by sorry

theorem leave_history (w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt) (width : Nat) :
    (w.atBoundary = true →
        (Vt.keeping keeps keep Vt.Vt.feed w (Render.leaveFrom w.atBoundary width)).scrollback =
          w.scrollback) ∧
      (w.atBoundary = false →
        (Vt.keeping keeps keep Vt.Vt.feed w (Render.leaveFrom w.atBoundary width)).scrollback =
          (w.feed [0x18]).scrollback) := by
  sorry

@[kills leave_history]
theorem leave_history_rejects_cleared :
    ¬∀ (w : Vt.Vt) (keeps : Stream.Csi → Bool) (keep : Vt.Vt → Vt.Vt) (width : Nat),
        (w.atBoundary = true →
            (Vt.keeping keeps keep Vt.Vt.feed w
                  (Render.leaveCleared w.atBoundary width)).scrollback =
              w.scrollback) ∧
          (w.atBoundary = false →
            (Vt.keeping keeps keep Vt.Vt.feed w
                  (Render.leaveCleared w.atBoundary width)).scrollback =
              (w.feed [0x18]).scrollback) := by
  sorry

theorem vt_conforms :
    ∃ screen : Vt.Vt → Vt.Ref.Screen,
      (∀ v,
          Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
            (screen v)) ∧
        ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
            v.atBoundary = true →
            Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
              s →
            s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_elWhole :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.elWhole Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.elWhole Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_cupFromZero :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.cupFromZero Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.cupFromZero Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_stbmBeyondIgnored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.stbmBeyondIgnored Vt.Vt.feed Vt.Vt.rowCount) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.stbmBeyondIgnored Vt.Vt.feed Vt.Vt.rowCount) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_eagerWrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.eagerWrap Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.eagerWrap Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_bsHolds :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.bsHolds Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.bsHolds Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_tabUnwraps :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.tabUnwraps Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.tabUnwraps Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_erase_keeps_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapKept (.el 0) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.wrapKept (.el 0) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_edit_keeps_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapKept (.dch 1) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.wrapKept (.dch 1) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_autowrap_off_drops_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapDropped (.set .wrap false) Vt.Vt.feed Vt.Vt.cursorPos)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.wrapDropped (.set .wrap false) Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_sub_drops_wrap :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.wrapDropped .sub Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.wrapDropped .sub Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_unarmed :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.unarmed Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.unarmed Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_unarmedPrint :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.unarmedPrint Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.repeats)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.unarmedPrint Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes Vt.Vt.repeats)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_armsUnwrapped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.armsUnwrapped Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes
                  Vt.Vt.repeats)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.armsUnwrapped Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes
                      Vt.Vt.repeats)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_resetKeepsBold :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.resetKeepsBold Vt.Vt.feed Vt.Vt.getPen) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.resetKeepsBold Vt.Vt.feed Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_ilKeepsColumn :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.ilKeepsColumn Vt.Vt.feed Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.ilKeepsColumn Vt.Vt.feed Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_rep_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 1)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 1)) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_rep_once :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 2)) (Vt.Ref.Seq.bytes (.rep 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 2)) (Vt.Ref.Seq.bytes (.rep 1))
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_rep_uncapped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 3))
                  (Vt.Ref.Seq.bytes (.rep 2) ++ [0x61, 0x7F]) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.rep 3))
                      (Vt.Ref.Seq.bytes (.rep 2) ++ [0x61, 0x7F]) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_decstr_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_decstr_keeps_faint :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.decstrKeepsFaint Vt.Vt.feed Vt.Vt.getPen) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.decstrKeepsFaint Vt.Vt.feed Vt.Vt.getPen) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_decstr_unwraps :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                  (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .wrap false)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                      (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .wrap false)) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_conceal_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.conceal])) [0x7F] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.conceal])) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_reveal_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.reveal])) [0x7F] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.reveal])) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_double_underline_unbolds :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.doubleUnderline])) (Vt.Ref.csi [22] 0x6D)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr [.doubleUnderline]))
                      (Vt.Ref.csi [22] 0x6D) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_sub_parameters :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.underlineStyle 2)) (Vt.Ref.csi [4, 2] 0x6D)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.underlineStyle 2)) (Vt.Ref.csi [4, 2] 0x6D)
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_thirty_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr (List.replicate 29 .reset ++ [.bold]))) []
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.sgr (List.replicate 29 .reset ++ [.bold])))
                      [] Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_graphics_block :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '0')) [0xE2, 0x96, 0x88] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '0')) [0xE2, 0x96, 0x88] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_scosc_parameter :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scosc [1])) (Vt.Ref.Seq.bytes .decsc)
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scosc [1])) (Vt.Ref.Seq.bytes .decsc)
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_scorc_parameter_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scorc [1])) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.scorc [1])) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_restore_keeps_charsets :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.stick) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_leave_keeps_charsets :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.keepsCharsets (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.stick) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_restore_confined :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.confined (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.Vt.cursorPos Vt.Vt.getModes
                  Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.confined (Vt.Ref.Seq.bytes .decrc) Vt.Vt.feed Vt.Vt.cursorPos
                      Vt.Vt.getModes Vt.stick)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_leave_confined :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.confined (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.stick)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.confined (Vt.Ref.Seq.bytes (.set .alt false)) Vt.Vt.feed Vt.Vt.cursorPos
                      Vt.Vt.getModes Vt.stick)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_alt_idle :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.altIdle Vt.Vt.feed Vt.stick) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.altIdle Vt.Vt.feed Vt.stick) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_slot_shared :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.slotShared Vt.Vt.feed Vt.stick Vt.Vt.cursorPos) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.slotShared Vt.Vt.feed Vt.stick Vt.Vt.cursorPos) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_alt47_fresh :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.alt47Fresh Vt.Vt.feed Vt.stick) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.alt47Fresh Vt.Vt.feed Vt.stick) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_utf8_replaced :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '\u00E9')) [0xEF, 0xBF, 0xBD] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.print '\u00E9')) [0xEF, 0xBF, 0xBD]
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_sub_cancels :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0x18] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0x18] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_sub_replaced :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xEF, 0xBF, 0xBD, 0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xEF, 0xBF, 0xBD, 0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_sub_repeated :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xE2, 0x90, 0xA6] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .sub) [0xE2, 0x90, 0xA6] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_format_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200D')) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200D')) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_format_printed :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200E')) [0x20] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.format '\u200E')) [0x20] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_rep_ascii :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.asciiRep Vt.Vt.feed Vt.Vt.repeats) Vt.Vt.resize Vt.Vt.quiesce
                Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.asciiRep Vt.Vt.feed Vt.Vt.repeats) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_x10_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 9) true)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 9) true)) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_reset_keeps_mouse :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 1000) false)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.mouse 1000) false)) [0x7F] Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_reset_any_encoding :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.encoding .sgr) false))
                  (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set (.encoding .sgr) false))
                      (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_keypad_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.keypad true)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.keypad true)) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_shape_keeps_blink :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 1))
                  (Vt.Ref.Seq.bytes (.shape 1) ++ Vt.Ref.Seq.bytes (.set .blink false)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 1))
                      (Vt.Ref.Seq.bytes (.shape 1) ++ Vt.Ref.Seq.bytes (.set .blink false))
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_decstr_keeps_blink :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                  (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .blink true)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr)
                      (Vt.Ref.Seq.bytes .decstr ++ Vt.Ref.Seq.bytes (.set .blink true)) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_save_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [1])) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [1])) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_x10_saved_as_mouse :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [9])) (Vt.Ref.Seq.bytes (.save [1000]))
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.save [9])) (Vt.Ref.Seq.bytes (.save [1000]))
                      Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_ris_saves :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .ris)
                  (Vt.Ref.Seq.bytes .ris ++ Vt.Ref.Seq.bytes (.save [7])) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes .ris)
                      (Vt.Ref.Seq.bytes .ris ++ Vt.Ref.Seq.bytes (.save [7])) Vt.Vt.feed)
                    v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_ris_keeps_slots :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same (screen ((Vt.Ref.slotsKept Vt.Vt.feed Vt.Vt.getSlots) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_reverse_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .reverse true)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .reverse true)) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_sync_ignored :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .sync true)) [0x7F] Vt.Vt.feed) Vt.Vt.resize
                Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.set .sync true)) [0x7F] Vt.Vt.feed) v
                    s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_shape_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 2)) [0x7F] Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.Seq.bytes (.shape 2)) [0x7F] Vt.Vt.feed) v s.bytes))
                (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_hard_ends :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
              (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.hard) Vt.Vt.cursorPos Vt.Vt.getPen Vt.Vt.getModes
              Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.scrollback
              Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_hard_history :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback (Vt.Ref.hardHistory Vt.Vt.scrollback) Vt.Vt.savedCursor
              Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              (Vt.Ref.droppedNewest Vt.Vt.scrollback) Vt.Vt.historyEnds Vt.Vt.savedCursor
              Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

@[kills vt_conforms]
theorem vt_conforms_rejects_newest_soft :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback (Vt.Ref.newestSoft Vt.Vt.getRow Vt.Vt.historyEnds) Vt.Vt.savedCursor
              Vt.Vt.stashedCursor Vt.sbCap v (screen v)) ∧
          ∀ (v : Vt.Vt) (s : Vt.Ref.Seq),
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              Vt.Ref.Plain Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.getModes Vt.Vt.repeats v
                s →
              s.Ok → Vt.Ref.Same (screen (v.feed s.bytes)) (Vt.Ref.Seq.apply (screen v) s) := by
  sorry

theorem vt_types :
    ∃ screen : Vt.Vt → Vt.Ref.Screen,
      (∀ v,
          Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
            (screen v)) ∧
        ∀ (v : Vt.Vt) (text : List Char),
          Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
            v.atBoundary = true →
            (∀ c ∈ text, Render.Printable c) →
            Vt.Ref.Same (screen (v.feed (text.flatMap String.utf8EncodeChar)))
              (text.foldl Vt.Ref.Screen.type (screen v)) := by
  sorry

@[kills vt_types]
theorem vt_types_rejects_lone_narrow :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB])
                  (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB])
                      (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  sorry

@[kills vt_types]
theorem vt_types_rejects_flag_apart :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB, 0x1F1F7])
                  (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cuf 1) ++ Vt.Ref.utf8 [0x1F1F7])
                  Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB, 0x1F1F7])
                      (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cuf 1) ++ Vt.Ref.utf8 [0x1F1F7])
                      Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  sorry

@[kills vt_types]
theorem vt_types_rejects_two_em_narrow :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3A])
                  (Vt.Ref.utf8 [0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3A])
                      (Vt.Ref.utf8 [0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  sorry

@[kills vt_types]
theorem vt_types_rejects_three_em_narrow :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3B])
                  (Vt.Ref.utf8 [0x2E3B] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3B])
                      (Vt.Ref.utf8 [0x2E3B] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  sorry

@[kills vt_types]
theorem vt_types_rejects_vs16_dropped :
    ¬∃ screen : Vt.Vt → Vt.Ref.Screen,
        (∀ v,
            Vt.Ref.Reads Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
              Vt.Vt.getPen Vt.Vt.getModes Vt.Vt.getSlots Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats
              Vt.Vt.scrollback Vt.Vt.historyEnds Vt.Vt.savedCursor Vt.Vt.stashedCursor Vt.sbCap v
              (screen v)) ∧
          ∀ (v : Vt.Vt) (text : List Char),
            Vt.Live Vt.Vt.init
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x2764]) Vt.Vt.feed)
                Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
              v.atBoundary = true →
              (∀ c ∈ text, Render.Printable c) →
              Vt.Ref.Same
                (screen
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x2764]) Vt.Vt.feed)
                    v (text.flatMap String.utf8EncodeChar)))
                (text.foldl Vt.Ref.Screen.type (screen v)) := by
  sorry

theorem vt_never_narrower (sp : Vt.Ref.Split) (listed : sp ∈ Vt.Ref.splits) (a : Nat)
    (member : a ∈ sp.advances) : a ≤ ((Vt.Vt.init 8 1).feed sp.bytes).cursorPos.1 := by sorry

@[kills vt_never_narrower]
theorem vt_never_narrower_rejects_lone_narrow :
    ¬∀ (sp : Vt.Ref.Split),
        sp ∈ Vt.Ref.splits →
          ∀ (a : Nat),
            a ∈ sp.advances →
              a ≤
                ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x1F1EB, 0x78])
                      (Vt.Ref.utf8 [0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1) ++ Vt.Ref.utf8 [0x78])
                      Vt.Vt.feed)
                    (Vt.Vt.init 8 1) sp.bytes).cursorPos.1 := by
  sorry

@[kills vt_never_narrower]
theorem vt_never_narrower_rejects_two_em_narrow :
    ¬∀ (sp : Vt.Ref.Split),
        sp ∈ Vt.Ref.splits →
          ∀ (a : Nat),
            a ∈ sp.advances →
              a ≤
                ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2E3A])
                      (Vt.Ref.utf8 [0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    (Vt.Vt.init 8 1) sp.bytes).cursorPos.1 := by
  sorry

@[kills vt_never_narrower]
theorem vt_never_narrower_rejects_vs16_dropped :
    ¬∀ (sp : Vt.Ref.Split),
        sp ∈ Vt.Ref.splits →
          ∀ (a : Nat),
            a ∈ sp.advances →
              a ≤
                ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x2764]) Vt.Vt.feed)
                    (Vt.Vt.init 8 1) sp.bytes).cursorPos.1 := by
  sorry

theorem vt_columns (text : List Char) (printable : ∀ c ∈ text, Render.Printable c) (n : Nat)
    (room : 1 + Vt.Ref.columns text < Vt.clampDim n) :
    ((Vt.Vt.init n 1).feed ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
      1 + Vt.Ref.columns text := by
  sorry

@[kills vt_columns]
theorem vt_columns_rejects_vs16_dropped :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x2764, 0xFE0F]) (Vt.Ref.utf8 [0x20, 0x2764])
                      Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  sorry

@[kills vt_columns]
theorem vt_columns_rejects_two_em_narrow :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x2E3A])
                      (Vt.Ref.utf8 [0x20, 0x2E3A] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  sorry

@[kills vt_columns]
theorem vt_columns_rejects_three_em_narrow :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x2E3B])
                      (Vt.Ref.utf8 [0x20, 0x2E3B] ++ Vt.Ref.Seq.bytes (.cub 1)) Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  sorry

@[kills vt_columns]
theorem vt_columns_rejects_lone_narrow :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x1F1EB, 0x78])
                      (Vt.Ref.utf8 [0x20, 0x1F1EB] ++ Vt.Ref.Seq.bytes (.cub 1) ++
                        Vt.Ref.utf8 [0x78])
                      Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  sorry

@[kills vt_columns]
theorem vt_columns_rejects_flag_apart :
    ¬∀ (text : List Char),
        (∀ c ∈ text, Render.Printable c) →
          ∀ (n : Nat),
            1 + Vt.Ref.columns text < Vt.clampDim n →
              ((Vt.Ref.readsAs (Vt.Ref.utf8 [0x20, 0x1F1EB, 0x1F1F7])
                      (Vt.Ref.utf8 [0x20, 0x1F1EB] ++ Vt.Ref.Seq.bytes (.cuf 1) ++
                        Vt.Ref.utf8 [0x1F1F7])
                      Vt.Vt.feed)
                    (Vt.Vt.init n 1) ((' ' :: text).flatMap String.utf8EncodeChar)).cursorPos.1 =
                1 + Vt.Ref.columns text := by
  sorry

theorem vt_keeps (v : Vt.Vt) (k : Vt.Ref.Kept) (between : v.atBoundary = true) (ok : k.Ok) :
    (∀ y, (v.feed k.bytes).getRow y = v.getRow y) ∧
      (∀ y, (v.feed k.bytes).rowEnd y = v.rowEnd y) ∧
      (v.feed k.bytes).cursorPos = v.cursorPos ∧
      (v.feed k.bytes).getPen = v.getPen ∧
      (v.feed k.bytes).getModes = v.getModes ∧
      (v.feed k.bytes).getSlots = v.getSlots ∧
      Vt.stick (v.feed k.bytes) = Vt.stick v ∧
      (v.feed k.bytes).windowTitle = v.windowTitle ∧ (v.feed k.bytes).atBoundary = true := by
  sorry

@[kills vt_keeps]
theorem vt_keeps_rejects_unescaped :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unescaped Vt.Vt.feed) v k.bytes).atBoundary = true := by
  sorry

@[kills vt_keeps]
theorem vt_keeps_rejects_sixel_moves :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .sixelMoves Vt.Vt.feed) v k.bytes).atBoundary = true := by
  sorry

@[kills vt_keeps]
theorem vt_keeps_rejects_link_underlines :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .linkUnderlines Vt.Vt.feed) v k.bytes).atBoundary = true := by
  sorry

@[kills vt_keeps]
theorem vt_keeps_rejects_data_runs :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .dataRuns Vt.Vt.feed) v k.bytes).atBoundary = true := by
  sorry

@[kills vt_keeps]
theorem vt_keeps_rejects_link_titles :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .linkTitles Vt.Vt.feed) v k.bytes).atBoundary = true := by
  sorry

@[kills vt_keeps]
theorem vt_keeps_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Kept),
        v.atBoundary = true →
          k.Ok →
          (∀ y, ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getRow y = v.getRow y) ∧
            (∀ y, ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).rowEnd y = v.rowEnd y) ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).cursorPos = v.cursorPos ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getPen = v.getPen ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getModes = v.getModes ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).getSlots = v.getSlots ∧
            Vt.stick ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes) = Vt.stick v ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).windowTitle = v.windowTitle ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v k.bytes).atBoundary = true := by
  sorry

@[witness vt_keeps]
theorem vt_keeps_applies : ∃ (v : Vt.Vt) (_ : Vt.Ref.Kept), v.atBoundary = true := by sorry

theorem wraps_early (v : Vt.Vt) (c : Char) (y : Nat)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (wide : Vt.Ref.width c = 2) (wrap : v.getModes.wrap = true)
    (absolute : v.getModes.origin = false) (room : 2 ≤ v.colCount)
    (below :
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot)
    (lone :
      Vt.Ref.regional c = true →
        ∀ x,
          v.colCount ≤ x + 3 →
            x + 1 < v.colCount →
            Vt.Ref.regional ((v.getRow y).getD x default).base = true →
            ((v.getRow y).getD x default).marks ≠ []) :
    Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.stick
      ({ base := c, width := 2, pen := v.getPen } : Vt.Cell) y v
      (v.feed (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c))) := by
  sorry

@[kills wraps_early]
theorem wraps_early_rejects_hard :
    ¬∀ (v : Vt.Vt) (c : Char) (y : Nat),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Ref.width c = 2 →
          v.getModes.wrap = true →
          v.getModes.origin = false →
          2 ≤ v.colCount →
          (y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨
            (Vt.stick v).top < y ∧ y = (Vt.stick v).bot) →
          (Vt.Ref.regional c = true →
            ∀ x,
              v.colCount ≤ x + 3 →
                x + 1 < v.colCount →
                Vt.Ref.regional ((v.getRow y).getD x default).base = true →
                ((v.getRow y).getD x default).marks ≠ []) →
          Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.hard)
            Vt.stick ({ base := c, width := 2, pen := v.getPen } : Vt.Cell) y v
            (v.feed
              (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c))) := by
  sorry

@[witness wraps_early]
theorem wraps_early_applies :
    ∃ (v : Vt.Vt) (c : Char) (y : Nat) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Vt.Ref.width c = 2) (_ : v.getModes.wrap = true) (_ :
      v.getModes.origin = false) (_ : 2 ≤ v.colCount) (_ :
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot),
      Vt.Ref.regional c = true →
        ∀ x,
          v.colCount ≤ x + 3 →
            x + 1 < v.colCount →
            Vt.Ref.regional ((v.getRow y).getD x default).base = true →
            ((v.getRow y).getD x default).marks ≠ [] := by
  sorry

theorem vs16_wraps_early (v : Vt.Vt) (c : Char) (y : Nat)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (printable : Render.Printable c) (narrow : Vt.Ref.width c = 1)
    (drawn :
      Vt.Ref.decGraphic c = c ∨
        ((Vt.stick v).so && (Vt.stick v).g1 || !(Vt.stick v).so && (Vt.stick v).g0) = false)
    (wrap : v.getModes.wrap = true) (absolute : v.getModes.origin = false) (room : 2 ≤ v.colCount)
    (below :
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot) :
    Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.stick
      ({ base := c, marks := ['\uFE0F'], width := 2, pen := v.getPen } : Vt.Cell) y v
      (v.feed
        (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c) ++
          Vt.Ref.utf8 [0xFE0F])) := by
  sorry

@[kills vs16_wraps_early]
theorem vs16_wraps_early_rejects_kept :
    ¬∀ (v : Vt.Vt) (c : Char) (y : Nat),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs
              (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#') ++ Vt.Ref.utf8 [0xFE0F])
              (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#')) Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Render.Printable c →
          Vt.Ref.width c = 1 →
          (Vt.Ref.decGraphic c = c ∨
            ((Vt.stick v).so && (Vt.stick v).g1 || !(Vt.stick v).so && (Vt.stick v).g0) = false) →
          v.getModes.wrap = true →
          v.getModes.origin = false →
          2 ≤ v.colCount →
          (y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨
            (Vt.stick v).top < y ∧ y = (Vt.stick v).bot) →
          Vt.Ref.WrapsEarly Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.stick
            ({ base := c, marks := ['\uFE0F'], width := 2, pen := v.getPen } : Vt.Cell) y v
            ((Vt.Ref.readsAs
                (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#') ++
                  Vt.Ref.utf8 [0xFE0F])
                (Vt.Ref.Seq.bytes (.cup 1 2) ++ Vt.Ref.Seq.bytes (.print '#')) Vt.Vt.feed)
              v
              (Vt.Ref.Seq.bytes (.cup (y + 1) v.colCount) ++ Vt.Ref.Seq.bytes (.print c) ++
                Vt.Ref.utf8 [0xFE0F])) := by
  sorry

@[witness vs16_wraps_early]
theorem vs16_wraps_early_applies :
    ∃ (v : Vt.Vt) (c : Char) (y : Nat) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Render.Printable c) (_ : Vt.Ref.width c = 1) (_ :
      Vt.Ref.decGraphic c = c ∨
        ((Vt.stick v).so && (Vt.stick v).g1 || !(Vt.stick v).so && (Vt.stick v).g0) = false)
      (_ : v.getModes.wrap = true) (_ : v.getModes.origin = false) (_ : 2 ≤ v.colCount),
      y + 1 < v.rowCount ∧ y ≠ (Vt.stick v).bot ∨ (Vt.stick v).top < y ∧ y = (Vt.stick v).bot := by
  sorry

theorem pad_softens (v : Vt.Vt) (k : Vt.Ref.Unpad)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true)
    (padded :
      Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd Vt.Vt.historyEnds
        Vt.Vt.getModes Vt.stick k v) :
    Vt.Ref.Unpad.Unpadded Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.historyEnds Vt.stick k v
        (v.feed (k.bytes (Vt.stick v))) ∧
      ∀ c : Vt.Ref.Unpad,
        ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
          c.like j = true ∧
            Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w ∧
            w.atBoundary = true ∧
            Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd Vt.Vt.historyEnds
              Vt.Vt.getModes Vt.stick j w ∧
            Vt.Ref.Unpad.Softens Vt.Vt.rowEnd Vt.Vt.historyEnds Vt.stick j w
              (w.feed (j.bytes (Vt.stick w))) := by
  sorry

@[kills pad_softens]
theorem pad_softens_rejects_hardened :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Unpad),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount (Vt.Ref.softHard Vt.Vt.rowEnd)
            Vt.Vt.historyEnds Vt.Vt.getModes Vt.stick k v →
          Vt.Ref.Unpad.Unpadded Vt.Vt.getRow (Vt.Ref.softHard Vt.Vt.rowEnd) Vt.Vt.historyEnds
              Vt.stick k v (v.feed (k.bytes (Vt.stick v))) ∧
            ∀ c : Vt.Ref.Unpad,
              ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
                c.like j = true ∧
                  Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w ∧
                  w.atBoundary = true ∧
                  Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount (Vt.Ref.softHard Vt.Vt.rowEnd)
                    Vt.Vt.historyEnds Vt.Vt.getModes Vt.stick j w ∧
                  Vt.Ref.Unpad.Softens (Vt.Ref.softHard Vt.Vt.rowEnd) Vt.Vt.historyEnds Vt.stick j w
                    (w.feed (j.bytes (Vt.stick w))) := by
  sorry

@[kills pad_softens]
theorem pad_softens_rejects_history_hardened :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Unpad),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd
            (Vt.Ref.historySoftHard Vt.Vt.historyEnds) Vt.Vt.getModes Vt.stick k v →
          Vt.Ref.Unpad.Unpadded Vt.Vt.getRow Vt.Vt.rowEnd (Vt.Ref.historySoftHard Vt.Vt.historyEnds)
              Vt.stick k v (v.feed (k.bytes (Vt.stick v))) ∧
            ∀ c : Vt.Ref.Unpad,
              ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
                c.like j = true ∧
                  Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w ∧
                  w.atBoundary = true ∧
                  Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd
                    (Vt.Ref.historySoftHard Vt.Vt.historyEnds) Vt.Vt.getModes Vt.stick j w ∧
                  Vt.Ref.Unpad.Softens Vt.Vt.rowEnd (Vt.Ref.historySoftHard Vt.Vt.historyEnds)
                    Vt.stick j w (w.feed (j.bytes (Vt.stick w))) := by
  sorry

@[kills pad_softens]
theorem pad_softens_rejects_padded :
    ¬∀ (v : Vt.Vt) (k : Vt.Ref.Unpad),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount
            (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded) Vt.Vt.historyEnds Vt.Vt.getModes Vt.stick k
            v →
          Vt.Ref.Unpad.Unpadded Vt.Vt.getRow (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded)
              Vt.Vt.historyEnds Vt.stick k v (v.feed (k.bytes (Vt.stick v))) ∧
            ∀ c : Vt.Ref.Unpad,
              ∃ (w : Vt.Vt) (j : Vt.Ref.Unpad),
                c.like j = true ∧
                  Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable w ∧
                  w.atBoundary = true ∧
                  Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount
                    (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded) Vt.Vt.historyEnds Vt.Vt.getModes
                    Vt.stick j w ∧
                  Vt.Ref.Unpad.Softens (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded)
                    Vt.Vt.historyEnds Vt.stick j w (w.feed (j.bytes (Vt.stick w))) := by
  sorry

@[witness pad_softens]
theorem pad_softens_applies :
    ∃ (v : Vt.Vt) (k : Vt.Ref.Unpad) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true),
      Vt.Ref.Unpad.Padded Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.rowEnd Vt.Vt.historyEnds
        Vt.Vt.getModes Vt.stick k v := by
  sorry

theorem pads_kept (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
      Vt.Vt.historyEnds Vt.stick v := by
  sorry

@[kills pads_kept]
theorem pads_kept_rejects_open :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (fun (_ : Vt.Vt) => True) v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick v := by
  sorry

@[kills pads_kept]
theorem pads_kept_rejects_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
            (fun (_ : Vt.Vt) (_ : Nat) => Vt.End.padded) Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick
            v := by
  sorry

@[kills pads_kept]
theorem pads_kept_rejects_first_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow
            (fun (v : Vt.Vt) (y : Nat) => if y = 0 then Vt.End.padded else Vt.Vt.rowEnd v y)
            Vt.Vt.scrollback Vt.Vt.historyEnds Vt.stick v := by
  sorry

@[kills pads_kept]
theorem pads_kept_rejects_history_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
            (fun (v : Vt.Vt) => (Vt.Vt.historyEnds v).map fun _ => Vt.End.padded) Vt.stick v := by
  sorry

@[kills pads_kept]
theorem pads_kept_rejects_oldest_padded :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.PadsKept Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.scrollback
            (fun (_ : Vt.Vt) => [Vt.End.padded]) Vt.stick v := by
  sorry

@[witness pads_kept]
theorem pads_kept_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem cells_fit (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) :
    Vt.CellsFit Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.scrollback v := by sorry

@[kills cells_fit]
theorem cells_fit_rejects_open :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce (fun (_ : Vt.Vt) => True) v →
          Vt.CellsFit Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.scrollback v := by
  sorry

@[kills cells_fit]
theorem cells_fit_rejects_screen_shadow :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.CellsFit Vt.Vt.rowCount (fun (_ : Vt.Vt) (_ : Nat) => #[({ width := 0 } : Vt.Cell)])
            Vt.Vt.scrollback v := by
  sorry

@[kills cells_fit]
theorem cells_fit_rejects_history_shadow :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          Vt.CellsFit Vt.Vt.rowCount Vt.Vt.getRow
            (fun (_ : Vt.Vt) => [#[({ width := 0 } : Vt.Cell)]]) v := by
  sorry

@[witness cells_fit]
theorem cells_fit_applies :
    ∃ (v : Vt.Vt), Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v := by
  sorry

theorem erase_saved (v : Vt.Vt) (between : v.atBoundary = true) :
    Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
        (v.feed Vt.Ref.eraseSaved) ∧
      (v.feed Vt.Ref.eraseSaved).getPen = v.getPen ∧
      (v.feed Vt.Ref.eraseSaved).getModes = v.getModes ∧
      (v.feed Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
      (v.feed Vt.Ref.eraseSaved).atBoundary = true ∧
      (v.feed Vt.Ref.eraseSaved).scrollback = [] ∧
      ∀ later : List UInt8,
        Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
            (v.feed (0x7F :: later)) (v.feed (Vt.Ref.eraseSaved ++ later)) ∧
          (v.feed (Vt.Ref.eraseSaved ++ later)).getPen = (v.feed (0x7F :: later)).getPen ∧
          ({ (v.feed (Vt.Ref.eraseSaved ++ later)).getModes with mouse := 0 } : Vt.Modes) =
            { (v.feed (0x7F :: later)).getModes with mouse := 0 } ∧
          (v.feed (Vt.Ref.eraseSaved ++ later)).atBoundary =
            (v.feed (0x7F :: later)).atBoundary := by
  sorry

@[kills erase_saved]
theorem erase_saved_rejects_ignored :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved) ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).getPen = v.getPen ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).getModes = v.getModes ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).atBoundary = true ∧
            ((Vt.Ref.ed3Ignored Vt.Vt.feed) v Vt.Ref.eraseSaved).scrollback = [] ∧
            ∀ later : List UInt8,
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later))
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)) ∧
                ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getPen =
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later)).getPen ∧
                ({ ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getModes with
                      mouse := 0 } :
                    Vt.Modes) =
                  { ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later)).getModes with mouse := 0 } ∧
                ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).atBoundary =
                  ((Vt.Ref.ed3Ignored Vt.Vt.feed) v (0x7F :: later)).atBoundary := by
  sorry

@[kills erase_saved]
theorem erase_saved_rejects_blanking :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved) ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).getPen = v.getPen ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).getModes = v.getModes ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).atBoundary = true ∧
            ((Vt.Ref.ed3Blanks Vt.Vt.feed) v Vt.Ref.eraseSaved).scrollback = [] ∧
            ∀ later : List UInt8,
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later))
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)) ∧
                ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getPen =
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later)).getPen ∧
                ({ ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getModes with
                      mouse := 0 } :
                    Vt.Modes) =
                  { ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later)).getModes with mouse := 0 } ∧
                ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).atBoundary =
                  ((Vt.Ref.ed3Blanks Vt.Vt.feed) v (0x7F :: later)).atBoundary := by
  sorry

@[kills erase_saved]
theorem erase_saved_rejects_tabless :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick v
              ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved) ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).getPen = v.getPen ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).getModes = v.getModes ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).windowTitle = v.windowTitle ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).atBoundary = true ∧
            ((Vt.Ref.ed3Tabless Vt.Vt.feed) v Vt.Ref.eraseSaved).scrollback = [] ∧
            ∀ later : List UInt8,
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later))
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)) ∧
                ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getPen =
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later)).getPen ∧
                ({ ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).getModes with
                      mouse := 0 } :
                    Vt.Modes) =
                  { ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later)).getModes with mouse := 0 } ∧
                ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (Vt.Ref.eraseSaved ++ later)).atBoundary =
                  ((Vt.Ref.ed3Tabless Vt.Vt.feed) v (0x7F :: later)).atBoundary := by
  sorry

@[witness erase_saved]
theorem erase_saved_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem reset_erases (v : Vt.Vt) (between : v.atBoundary = true) :
    (v.feed [0x1B, 0x63]).scrollback = [] := by sorry

@[kills reset_erases]
theorem reset_erases_rejects_kept :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          (Vt.Ref.readsAs [0x1B, 0x63] (Vt.Ref.Seq.bytes (.ed 2)) Vt.Vt.feed v
                [0x1B, 0x63]).scrollback =
            [] := by
  sorry

@[witness reset_erases]
theorem reset_erases_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem title_source (v : Vt.Vt) (ts : List Stream.Token) (between : v.atBoundary = true)
    (ok : ∀ t ∈ ts, t.Ok) :
    (v.feed (ts.flatMap Stream.Token.bytes)).windowTitle =
        ts.foldl Stream.Token.retitle v.windowTitle ∧
      (v.feed (ts.flatMap Stream.Token.bytes)).atBoundary = true := by
  sorry

@[kills title_source]
theorem title_source_rejects_icon :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Stream.iconAsTitle Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Stream.iconAsTitle Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  sorry

@[kills title_source]
theorem title_source_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Vt.Ref.unkept .endUnseen Vt.Vt.feed) v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  sorry

@[kills title_source]
theorem title_source_rejects_reset_clears :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        v.atBoundary = true →
          (∀ t ∈ ts, t.Ok) →
          ((Vt.Ref.readsAs [0x1B, 0x63] ([0x1B, 0x63] ++ [0x1B, 0x5D, 0x32, 0x3B, 0x07]) Vt.Vt.feed)
                  v (ts.flatMap Stream.Token.bytes)).windowTitle =
              ts.foldl Stream.Token.retitle v.windowTitle ∧
            ((Vt.Ref.readsAs [0x1B, 0x63] ([0x1B, 0x63] ++ [0x1B, 0x5D, 0x32, 0x3B, 0x07])
                    Vt.Vt.feed)
                  v (ts.flatMap Stream.Token.bytes)).atBoundary =
              true := by
  sorry

@[witness title_source]
theorem title_source_applies : ∃ (v : Vt.Vt) (_ : List Stream.Token), v.atBoundary = true := by
  sorry

theorem title_cut (v : Vt.Vt) (between : v.atBoundary = true) (both st : Bool) (title : String)
    (plain : ∀ c ∈ title.toList, Vt.Ref.titleStop c = false) :
    (v.feed
          (Stream.Token.osc ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
              st).bytes).windowTitle =
      String.ofList (Vt.Ref.titleCut title.toList) := by
  sorry

@[kills title_cut]
theorem title_cut_rejects_split_flag :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (both st : Bool) (title : String),
            (∀ c ∈ title.toList, Vt.Ref.titleStop c = false) →
              ((Vt.Ref.readsAs
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB, 0x1F1F7] ++
                        [0x07])
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB] ++
                        [0x07])
                      Vt.Vt.feed)
                    v
                    (Stream.Token.osc
                        ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
                        st).bytes).windowTitle =
                String.ofList (Vt.Ref.titleCut title.toList) := by
  sorry

@[kills title_cut]
theorem title_cut_rejects_stripped_vs16 :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (both st : Bool) (title : String),
            (∀ c ∈ title.toList, Vt.Ref.titleStop c = false) →
              ((Vt.Ref.readsAs
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2039 0x61 ++
                        Vt.Ref.utf8 [0x2764, 0xFE0F] ++
                        [0x07])
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2039 0x61 ++
                        Vt.Ref.utf8 [0x2764] ++
                        [0x07])
                      Vt.Vt.feed)
                    v
                    (Stream.Token.osc
                        ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
                        st).bytes).windowTitle =
                String.ofList (Vt.Ref.titleCut title.toList) := by
  sorry

@[kills title_cut]
theorem title_cut_rejects_ignored :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (both st : Bool) (title : String),
            (∀ c ∈ title.toList, Vt.Ref.titleStop c = false) →
              ((Vt.Ref.readsAs
                      ([0x1B, 0x5D, 0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB, 0x1F1F7] ++
                        [0x07])
                      [] Vt.Vt.feed)
                    v
                    (Stream.Token.osc
                        ((if both then 0x30 else 0x32) :: 0x3B :: title.toUTF8.data.toList)
                        st).bytes).windowTitle =
                String.ofList (Vt.Ref.titleCut title.toList) := by
  sorry

@[witness title_cut]
theorem title_cut_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem asks_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).vt =
        v.feed (ts.flatMap Stream.Token.bytes) ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).asks = ts.any Stream.Token.asks ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).notice = Stream.notice ts := by
  sorry

@[kills asks_exact]
theorem asks_exact_rejects_ending :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.endingRings Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  sorry

@[kills asks_exact]
theorem asks_exact_rejects_progress :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.progressAsks Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.progressAsks Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.progressAsks Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  sorry

@[kills asks_exact]
theorem asks_exact_rejects_unfed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.unfed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  sorry

@[kills asks_exact]
theorem asks_exact_rejects_noticeless :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).vt =
              v.feed (ts.flatMap Stream.Token.bytes) ∧
            ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).asks =
              ts.any Stream.Token.asks ∧
            ((Stream.noticeless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).notice =
              Stream.notice ts := by
  sorry

theorem clips_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).clips =
        ts.filterMap Stream.Token.clip ∧
      (∀ (p : List UInt8) (st : Bool),
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (Mediation.feed v .ground (Stream.Token.osc p st).bytes).clips =
              (Stream.Token.osc p st).clip.toList ∧
            (Mediation.feed v .ground (Stream.Token.raised (.osc p st) 1).bytes).clips =
              (Stream.Token.osc p st).clip.toList) ∧
      (∀ p : List UInt8,
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
            (Stream.Token.osc p true).clip.toList) ∧
      ∀ (p : List UInt8) (b : UInt8),
        (∀ c ∈ p, c ≠ 0x07 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) →
          (Mediation.feed v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
            (b = 0x18 ∨ b = 0x1A →
              (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ [b])).clips = []) ∧
            (b ≠ 0x5C →
              b ≠ 0xDC →
              b ≠ 0x07 →
              (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips = []) := by
  sorry

@[kills clips_exact]
theorem clips_exact_rejects_clipless :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.clipless Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).clips =
              ts.filterMap Stream.Token.clip ∧
            (∀ (p : List UInt8) (st : Bool),
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.clipless Mediation.feed) v .ground (Stream.Token.osc p st).bytes).clips =
                    (Stream.Token.osc p st).clip.toList ∧
                  ((Stream.clipless Mediation.feed) v .ground
                        (Stream.Token.raised (.osc p st) 1).bytes).clips =
                    (Stream.Token.osc p st).clip.toList) ∧
            (∀ p : List UInt8,
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.clipless Mediation.feed) v .ground
                      ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
                  (Stream.Token.osc p true).clip.toList) ∧
            ∀ (p : List UInt8) (b : UInt8),
              (∀ c ∈ p, c ≠ 0x07 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) →
                ((Stream.clipless Mediation.feed) v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
                  (b = 0x18 ∨ b = 0x1A →
                    ((Stream.clipless Mediation.feed) v .ground ([0x1B, 0x5D] ++ p ++ [b])).clips =
                      []) ∧
                  (b ≠ 0x5C →
                    b ≠ 0xDC →
                    b ≠ 0x07 →
                    ((Stream.clipless Mediation.feed) v .ground
                          ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips =
                      []) := by
  sorry

@[kills clips_exact]
theorem clips_exact_rejects_unheld_untold :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((Stream.unheldUntold Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).clips =
              ts.filterMap Stream.Token.clip ∧
            (∀ (p : List UInt8) (st : Bool),
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.unheldUntold Mediation.feed) v .ground
                        (Stream.Token.osc p st).bytes).clips =
                    (Stream.Token.osc p st).clip.toList ∧
                  ((Stream.unheldUntold Mediation.feed) v .ground
                        (Stream.Token.raised (.osc p st) 1).bytes).clips =
                    (Stream.Token.osc p st).clip.toList) ∧
            (∀ p : List UInt8,
              (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
                ((Stream.unheldUntold Mediation.feed) v .ground
                      ([0x1B, 0x5D] ++ p ++ [0x1B, 0x07])).clips =
                  (Stream.Token.osc p true).clip.toList) ∧
            ∀ (p : List UInt8) (b : UInt8),
              (∀ c ∈ p, c ≠ 0x07 ∧ c ≠ 0x1B ∧ c ≠ 0x18 ∧ c ≠ 0x1A) →
                ((Stream.unheldUntold Mediation.feed) v .ground ([0x1B, 0x5D] ++ p)).clips = [] ∧
                  (b = 0x18 ∨ b = 0x1A →
                    ((Stream.unheldUntold Mediation.feed) v .ground
                          ([0x1B, 0x5D] ++ p ++ [b])).clips =
                      []) ∧
                  (b ≠ 0x5C →
                    b ≠ 0xDC →
                    b ≠ 0x07 →
                    ((Stream.unheldUntold Mediation.feed) v .ground
                          ([0x1B, 0x5D] ++ p ++ [0x1B, b])).clips =
                      []) := by
  sorry

theorem progress_source (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok)
    (p : Option Mediation.Progress) :
    ((Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).progress).getD p =
      ts.foldl Stream.Token.reprogress p := by
  sorry

@[kills progress_source]
theorem progress_source_rejects_title :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ∀ (p : Option Mediation.Progress),
            (((Stream.titleProgress Vt.Vt.windowTitle Mediation.feed) v .ground
                      (ts.flatMap Stream.Token.bytes)).progress).getD
                p =
              ts.foldl Stream.Token.reprogress p := by
  sorry

theorem stream_exact (v : Vt.Vt) (ts : List Stream.Token) (ok : ∀ t ∈ ts, t.Ok) :
    ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
        (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
          Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
            Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
        Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
          Vt.stick Mediation.versionNumber v ts ∧
      (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).marks =
        ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_silent :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.silent Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_mute :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.mute Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_unmarked :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unmarked Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_unversioned :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick "" v ts ∧
            (Mediation.feed v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_unrepeated :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unrepeated Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.unrepeated Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unrepeated Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_uncut :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.showsAs (Vt.Ref.csi [5] 0x62) ([0x78] ++ Vt.Ref.csi [4] 0x62) Mediation.feed)
                    v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.showsAs (Vt.Ref.csi [5] 0x62) ([0x78] ++ Vt.Ref.csi [4] 0x62) Mediation.feed) v
                  .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.showsAs (Vt.Ref.csi [5] 0x62) ([0x78] ++ Vt.Ref.csi [4] 0x62) Mediation.feed) v
                  .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_sub_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.subPassed Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.subPassed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.subPassed Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_unfolded :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.unfolded Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_capped :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.capped Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_respelled :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.respelled Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.respelled Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.respelled Mediation.feed) v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_mode_report_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x70 Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x70 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x70 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_restore_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x72 Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x72 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x72 Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_encoding_reset_passed :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x6C Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x6C Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.asWritten [0x1B, 0x5B, 0x3F] 0x6C Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_meta_unrecognized :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.answersAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]
                      [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x30, 0x24, 0x79]
                      Mediation.feed)
                    v .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.answersAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x30, 0x24, 0x79]
                    Mediation.feed)
                  v .ground (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.answersAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x24, 0x70]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x3B, 0x30, 0x24, 0x79]
                    Mediation.feed)
                  v .ground (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_shape_several_withheld :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.withholds [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v
                    .ground (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

@[kills stream_exact]
theorem stream_exact_rejects_scorc_parameter_withheld :
    ¬∀ (v : Vt.Vt) (ts : List Stream.Token),
        (∀ t ∈ ts, t.Ok) →
          ((v.atBoundary = true ∨ ∀ t ∈ ts, t.Standalone) →
              ((Stream.withholds [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                    (ts.flatMap Stream.Token.bytes)).visible =
                Stream.visible Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos
                  Vt.Vt.getModes Vt.Vt.getSlots Vt.Vt.repeats v ts) ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).replies =
              Stream.replies Vt.Vt.feed Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.cursorPos Vt.Vt.getModes
                Vt.stick Mediation.versionNumber v ts ∧
            ((Stream.withholds [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                  (ts.flatMap Stream.Token.bytes)).marks =
              ts.filterMap Stream.Token.mark := by
  sorry

theorem resize_ends_update (v : Vt.Vt) (cols rows : Nat)
    (resized : Vt.clampDim cols ≠ v.colCount ∨ Vt.clampDim rows ≠ v.rowCount) :
    (Mediation.feed (v.resize cols rows) .ground Render.syncAsk).replies = Render.syncReset := by
  sorry

@[kills resize_ends_update]
theorem resize_ends_update_rejects_holds :
    ¬∀ (v : Vt.Vt) (cols rows : Nat),
        Vt.clampDim cols ≠ v.colCount ∨ Vt.clampDim rows ≠ v.rowCount →
          (Mediation.feed (Vt.resizeHolds Vt.Vt.feed Vt.Vt.resize Vt.Vt.getModes v cols rows)
                .ground Render.syncAsk).replies =
            Render.syncReset := by
  sorry

@[witness resize_ends_update]
theorem resize_ends_update_applies :
    ∃ (v : Vt.Vt) (cols : Nat) (rows : Nat),
      Vt.clampDim cols ≠ v.colCount ∨ Vt.clampDim rows ≠ v.rowCount := by
  sorry

theorem passes_listed (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (shown : (Mediation.feed v .ground t.bytes).visible = t.bytes) :
    t.passes = true ∨
      t.verdict = .widens ∧
        Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
          false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_transparent :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.transparent Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_scorc_parameter :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x31, 0x75] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_underline_semicolons :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x35, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D]
                      Mediation.feed)
                    v .ground t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_underline_space :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases
                      [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x32, 0x3A, 0x30, 0x3A, 0x31, 0x3A, 0x32, 0x3A,
                        0x33, 0x6D]
                      Mediation.feed)
                    v .ground t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_meta_shown :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68] Mediation.feed) v
                    .ground t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_shape_none :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x20, 0x71] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_shape_several :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_lock_shown :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x6C] Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[kills passes_listed]
theorem passes_listed_rejects_unlock_shown :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              ((Stream.releases [0x1B, 0x6D] Mediation.feed) v .ground t.bytes).visible = t.bytes →
              t.passes = true ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos
                      Vt.Vt.getModes v =
                    false := by
  sorry

@[witness passes_listed]
theorem passes_listed_applies :
    ∃ (v : Vt.Vt) (_ : v.atBoundary = true) (t : Stream.Token) (_ : t.Ok),
      (Mediation.feed v .ground t.bytes).visible = t.bytes := by
  sorry

theorem listed_passes (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (listed : t.passes = true) : (Mediation.feed v .ground t.bytes).visible = t.bytes := by sorry

@[kills listed_passes]
theorem listed_passes_rejects_silent :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.passes = true →
              ((Stream.silent Mediation.feed) v .ground t.bytes).visible = t.bytes := by
  sorry

@[kills listed_passes]
theorem listed_passes_rejects_clipboard :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.passes = true →
              ((Stream.withholds [0x1B, 0x5D, 0x35, 0x32] Mediation.feed) v .ground
                    t.bytes).visible =
                t.bytes := by
  sorry

@[witness listed_passes]
theorem listed_passes_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem vt_reads (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (ss : List Vt.Ref.Seq) (ok : t.Ok)
    (reads : t.reads = some ss) :
    (∀ s ∈ ss, s.Ok) ∧ v.feed t.bytes = v.feed (ss.flatMap Vt.Ref.Seq.bytes) := by sorry

@[kills vt_reads]
theorem vt_reads_rejects_erase_all :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (ss : List Vt.Ref.Seq),
            t.Ok →
              t.reads = some ss →
              (∀ s ∈ ss, s.Ok) ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                    (ss.flatMap Vt.Ref.Seq.bytes) := by
  sorry

@[kills vt_reads]
theorem vt_reads_rejects_second_count :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
              Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (ss : List Vt.Ref.Seq),
            t.Ok →
              t.reads = some ss →
              (∀ s ∈ ss, s.Ok) ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
                      Vt.Vt.feed)
                    v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x41] [0x1B, 0x5B, 0x32, 0x41]
                      Vt.Vt.feed)
                    v (ss.flatMap Vt.Ref.Seq.bytes) := by
  sorry

@[witness vt_reads]
theorem vt_reads_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := by
  sorry

theorem vt_repeats (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    (Vt.Ref.Seq.rep t.repCount).Ok ∧ v.feed t.bytes = v.feed (Vt.Ref.Seq.rep t.repCount).bytes := by
  sorry

@[kills vt_repeats]
theorem vt_repeats_rejects_zero_none :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              (Vt.Ref.Seq.rep t.repCount).Ok ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x30, 0x62] [] Vt.Vt.feed) v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x30, 0x62] [] Vt.Vt.feed) v
                    (Vt.Ref.Seq.rep t.repCount).bytes := by
  sorry

@[kills vt_repeats]
theorem vt_repeats_rejects_last_count :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              (Vt.Ref.Seq.rep t.repCount).Ok ∧
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x62] [0x1B, 0x5B, 0x32, 0x62]
                      Vt.Vt.feed)
                    v t.bytes =
                  (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x62] [0x1B, 0x5B, 0x32, 0x62]
                      Vt.Vt.feed)
                    v (Vt.Ref.Seq.rep t.repCount).bytes := by
  sorry

@[witness vt_repeats]
theorem vt_repeats_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem rep_carries (v y : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (held : y.atBoundary = true)
    (same : y.feed [0x7F] = v.feed [0x7F]) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick (v.feed t.bytes)
      (y.feed (Mediation.feed v .ground t.bytes).visible) := by
  sorry

@[kills rep_carries]
theorem rep_carries_rejects_written :
    ¬∀ (v y : Vt.Vt),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          y.atBoundary = true →
          y.feed [0x7F] = v.feed [0x7F] →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              Vt.Shows Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.stick
                (v.feed t.bytes)
                (y.feed ((Stream.unrepeated Mediation.feed) v .ground t.bytes).visible) := by
  sorry

@[witness rep_carries]
theorem rep_carries_applies :
    ∃ (v : Vt.Vt) (y : Vt.Vt) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : y.atBoundary = true), y.feed [0x7F] = v.feed [0x7F] := by
  sorry

theorem rep_bounded (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (repeated : t.verdict = .repeated) :
    (Mediation.feed v .ground t.bytes).visible.length ≤
      (if v.repeats.any Vt.Ref.regional then 16 else 12) *
        (Stream.repRuns Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes v v.repeats
            (min t.repCount (v.colCount * v.rowCount))).length := by
  sorry

@[kills rep_bounded]
theorem rep_bounded_rejects_expanded :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .repeated →
              ((Stream.showsAs (Vt.Ref.csi [13] 0x62) (List.replicate 13 0x78) Mediation.feed) v
                    .ground t.bytes).visible.length ≤
                (if v.repeats.any Vt.Ref.regional then 16 else 12) *
                  (Stream.repRuns Vt.Vt.feed Vt.Vt.colCount Vt.Vt.cursorPos Vt.Vt.getModes v
                      v.repeats (min t.repCount (v.colCount * v.rowCount))).length := by
  sorry

@[witness rep_bounded]
theorem rep_bounded_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem vt_rewrites (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (bytes : List UInt8) (ok : t.Ok)
    (rewrites : t.verdict = .rewrites bytes) :
    (v.feed bytes).feed [0x7F] = (v.feed t.bytes).feed [0x7F] := by sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_uk_graphics :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x28, 0x41] [0x1B, 0x28, 0x30] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_sub_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) Vt.Vt.resize Vt.Vt.quiesce
            Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) ((Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1A] [] Vt.Vt.feed) v t.bytes) [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_padding_dropped :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) [] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 190 0x30 ++ [0x31, 0x43]) []
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_keypad_mode_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x36, 0x36, 0x68] [0x7F] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_shape_seven_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x37, 0x20, 0x71] [0x7F] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_shape_none_one :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71]
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x20, 0x71] [0x1B, 0x5B, 0x31, 0x20, 0x71]
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_shape_several_ignored :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed) v
                    bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x31, 0x3B, 0x32, 0x20, 0x71] [0x7F] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_bottom_zero_refused :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed) v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x32, 0x3B, 0x30, 0x72] [0x7F] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_underline_short :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] [] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] [] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] []
                      Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] []
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x35, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D] []
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_rewrites]
theorem vt_rewrites_rejects_index_short :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
              [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token) (bytes : List UInt8),
            t.Ok →
              t.verdict = .rewrites bytes →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                    [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                      [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                    v bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                    [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x33, 0x38, 0x3A, 0x35, 0x3B, 0x31, 0x6D]
                      [0x1B, 0x5B, 0x33, 0x38, 0x3B, 0x35, 0x3B, 0x31, 0x6D] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  sorry

@[witness vt_rewrites]
theorem vt_rewrites_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v),
      v.atBoundary = true := by
  sorry

theorem vt_restates (v : Vt.Vt) (between : v.atBoundary = true) (t : Stream.Token)
    (r : Stream.Restate) (ok : t.Ok) (restates : t.verdict = .restates r) :
    (v.feed (r.bytes v.getModes v.getSlots)).feed [0x7F] = (v.feed t.bytes).feed [0x7F] := by sorry

@[kills vt_restates]
theorem vt_restates_rejects_restore_resets :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token) (r : Stream.Restate),
            t.Ok →
              t.verdict = .restates r →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                      Vt.Vt.feed)
                    v (r.bytes v.getModes v.getSlots))
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                    Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x1B, 0x5B, 0x3F, 0x31, 0x6C]
                      Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_restates]
theorem vt_restates_rejects_restore_ignored :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token) (r : Stream.Restate),
            t.Ok →
              t.verdict = .restates r →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed) v
                    (r.bytes v.getModes v.getSlots))
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x72] [0x7F] Vt.Vt.feed) v t.bytes)
                  [0x7F] := by
  sorry

@[kills vt_restates]
theorem vt_restates_rejects_reset_any_encoding :
    ¬∀ (v : Vt.Vt),
        v.atBoundary = true →
          ∀ (t : Stream.Token) (r : Stream.Restate),
            t.Ok →
              t.verdict = .restates r →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                    (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                      (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                    v (r.bytes v.getModes v.getSlots))
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                    (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x30, 0x36, 0x6C]
                      (Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes) Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] := by
  sorry

@[witness vt_restates]
theorem vt_restates_applies : ∃ (v : Vt.Vt), v.atBoundary = true := by sorry

theorem vt_ignores (v : Vt.Vt)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (t : Stream.Token) (ok : t.Ok)
    (hidden :
      t.verdict = .withheld ∨
        t.verdict = .owned ∨
        t.verdict = .widens ∧
          Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
            true) :
    (v.feed t.bytes).feed [0x7F] = v.feed [0x7F] := by sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_erase_past :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x34, 0x4A] [0x1B, 0x5B, 0x32, 0x4A] Vt.Vt.feed) v
                  [0x7F] := by
  sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_thirty_one_parameters :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
              [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                        [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                    [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                  ((Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                      [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs ([0x1B, 0x5B] ++ List.replicate 30 0x3B ++ [0x21, 0x70])
                    [0x1B, 0x5B, 0x21, 0x70] Vt.Vt.feed)
                  v [0x7F] := by
  sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_decid_reset :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16 (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) v t.bytes) [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5A] [0x1B, 0x63] Vt.Vt.feed) v [0x7F] := by
  sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_vs16_read :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed)
                  ((Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs (Vt.Ref.utf8 [0xFE0F]) (Vt.Ref.utf8 [0x78]) Vt.Vt.feed) v
                  [0x7F] := by
  sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_meta_kept :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
              [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
            Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                        [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                      [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                    v t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x5B, 0x3F, 0x31, 0x30, 0x33, 0x34, 0x68]
                    [0x1B, 0x5B, 0x3F, 0x31, 0x68] Vt.Vt.feed)
                  v [0x7F] := by
  sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_lock_moves :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x6C] (Vt.Ref.Seq.bytes (.decstbm 2 3)) Vt.Vt.feed) v
                  [0x7F] := by
  sorry

@[kills vt_ignores]
theorem vt_ignores_rejects_unlock_moves :
    ¬∀ (v : Vt.Vt),
        Vt.Live Vt.Vt.init
            (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed) Vt.Vt.resize
            Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          ∀ (t : Stream.Token),
            t.Ok →
              t.verdict = .withheld ∨
                t.verdict = .owned ∨
                t.verdict = .widens ∧
                  Stream.dropsVs16
                      (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed)
                      Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
                    true →
              (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed)
                  ((Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed) v
                    t.bytes)
                  [0x7F] =
                (Vt.Ref.readsAs [0x1B, 0x6D] (Vt.Ref.Seq.bytes (.decstbm 1 3)) Vt.Vt.feed) v
                  [0x7F] := by
  sorry

@[witness vt_ignores]
theorem vt_ignores_applies :
    ∃ (v : Vt.Vt) (_ : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
      (_ : v.atBoundary = true) (t : Stream.Token) (_ : t.Ok),
      t.verdict = .withheld ∨
        t.verdict = .owned ∨
        t.verdict = .widens ∧
          Stream.dropsVs16 Vt.Vt.feed Vt.Vt.colCount Vt.Vt.getRow Vt.Vt.cursorPos Vt.Vt.getModes v =
            true := by
  sorry

theorem vt_append (v : Vt.Vt) (a b : List UInt8) : v.feed (a ++ b) = (v.feed a).feed b := by sorry

@[kills vt_append]
theorem vt_append_rejects_dropped :
    ¬∀ (v : Vt.Vt) (a b : List UInt8),
        Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v (a ++ b) =
          Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats
            (Vt.Ref.whileHeld [0x1B, 0x5B, 0x08] [0x1B, 0x5B] Vt.Vt.feed Vt.Vt.repeats v a) b := by
  sorry

theorem feed_append (v : Vt.Vt) (s : Mediation.Scan) (a b : Render.Bytes) :
    Mediation.feed v s (a ++ b) =
      (Mediation.feed v s a).append
        (Mediation.feed (Mediation.feed v s a).vt (Mediation.feed v s a).scan b) := by
  sorry

@[kills feed_append]
theorem feed_append_rejects_unscanned :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (a b : Render.Bytes),
        (Stream.unscanned Mediation.feed) v s (a ++ b) =
          ((Stream.unscanned Mediation.feed) v s a).append
            ((Stream.unscanned Mediation.feed) ((Stream.unscanned Mediation.feed) v s a).vt
              ((Stream.unscanned Mediation.feed) v s a).scan b) := by
  sorry

theorem cancel_released (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8)
    (cancels : k = 0x18 ∨ k = 0x1A) :
    (Mediation.feed v s [k]).vt = v.feed [k] ∧
      (Mediation.feed v s [k]).scan = .ground ∧
      (Mediation.feed v s [k]).visible =
        s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
      (Mediation.feed v s [k]).replies = [] ∧
      (Mediation.feed v s [k]).asks = false ∧
      (Mediation.feed v s [k]).notice = none ∧
      (Mediation.feed v s [k]).marks = [] ∧
      (Mediation.feed v s [k]).progress = none ∧ (Mediation.feed v s [k]).clips = [] := by
  sorry

@[kills cancel_released]
theorem cancel_released_rejects_ignored :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).progress = none ∧
            ((Stream.readsAs [0x18] [] Mediation.feed) v s [k]).clips = [] := by
  sorry

@[kills cancel_released]
theorem cancel_released_rejects_alone :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.cancelsAlone Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).asks = false ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).notice = none ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).progress = none ∧
            ((Stream.cancelsAlone Mediation.feed) v s [k]).clips = [] := by
  sorry

@[kills cancel_released]
theorem cancel_released_rejects_answered :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).progress = none ∧
            ((Stream.readsAs [0x18] [0x6E] Mediation.feed) v s [k]).clips = [] := by
  sorry

@[kills cancel_released]
theorem cancel_released_rejects_notified :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).asks = false ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).notice = none ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).progress = none ∧
            ((Stream.readsAs [0x18] [0x07] Mediation.feed) v s [k]).clips = [] := by
  sorry

@[kills cancel_released]
theorem cancel_released_rejects_sub_passed :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (k : UInt8),
        (k = 0x18 ∨ k = 0x1A) →
          ((Stream.subPassed Mediation.feed) v s [k]).vt = v.feed [k] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).scan = .ground ∧
            ((Stream.subPassed Mediation.feed) v s [k]).visible =
              s.held ++ [0x18] ++ (if k = 0x1A then [0xE2, 0x90, 0xA6] else []) ++ s.owed ∧
            ((Stream.subPassed Mediation.feed) v s [k]).replies = [] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).asks = false ∧
            ((Stream.subPassed Mediation.feed) v s [k]).notice = none ∧
            ((Stream.subPassed Mediation.feed) v s [k]).marks = [] ∧
            ((Stream.subPassed Mediation.feed) v s [k]).progress = none ∧
            ((Stream.subPassed Mediation.feed) v s [k]).clips = [] := by
  sorry

theorem escape_released (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8)
    (escaped : Mediation.EscapedString s)
    (escape : 0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C) :
    Mediation.feed v s [b] =
      Mediation.Result.append
        { vt := v, scan := .esc,
          visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed, replies := [] }
        (Mediation.feed v .esc [b]) := by
  sorry

@[kills escape_released]
theorem escape_released_rejects_uncancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.escapeUncancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.escapeUncancelled Mediation.feed) v .esc [b]) := by
  sorry

@[kills escape_released]
theorem escape_released_rejects_terminated :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.readsAs [0x37] [0x5C] Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.readsAs [0x37] [0x5C] Mediation.feed) v .esc [b]) := by
  sorry

@[kills escape_released]
theorem escape_released_rejects_held_cancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.heldCancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.heldCancelled Mediation.feed) v .esc [b]) := by
  sorry

@[kills escape_released]
theorem escape_released_rejects_withheld_cancelled :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (b : UInt8),
        Mediation.EscapedString s →
          0x20 ≤ Vt.fold b ∧ Vt.fold b ≤ 0x7E ∧ Vt.fold b ≠ 0x5C →
          (Stream.withheldCancelled Mediation.feed) v s [b] =
            Mediation.Result.append
              { vt := v, scan := .esc,
                visible := s.held.dropLast ++ (if s.inside then [0x18] else []) ++ s.owed,
                replies := [] }
              ((Stream.withheldCancelled Mediation.feed) v .esc [b]) := by
  sorry

theorem scan_capped (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes)
    (within : s.capped = s) :
    (Mediation.feed v s bytes).scan.capped = (Mediation.feed v s bytes).scan := by sorry

@[kills scan_capped]
theorem scan_capped_rejects_hoarding :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes),
        s.capped = s →
          (Stream.hoarding Mediation.feed v s bytes).scan.capped =
            (Stream.hoarding Mediation.feed v s bytes).scan := by
  sorry

@[kills scan_capped]
theorem scan_capped_rejects_nested :
    ¬∀ (v : Vt.Vt) (s : Mediation.Scan) (bytes : Render.Bytes),
        s.capped = s →
          (Stream.nested Mediation.feed v s bytes).scan.capped =
            (Stream.nested Mediation.feed v s bytes).scan := by
  sorry

theorem scan_in_step (v : Vt.Vt) (bytes : Render.Bytes) (between : v.atBoundary = true)
    (ended : (v.feed bytes).atBoundary = true) :
    (Mediation.feed v .ground bytes).scan = .ground := by sorry

@[kills scan_in_step]
theorem scan_in_step_rejects_hoarding :
    ¬∀ (v : Vt.Vt) (bytes : Render.Bytes),
        v.atBoundary = true →
          (v.feed bytes).atBoundary = true →
          (Stream.hoarding Mediation.feed v .ground bytes).scan = .ground := by
  sorry

@[witness scan_in_step]
theorem scan_in_step_applies :
    ∃ (v : Vt.Vt) (bytes : Render.Bytes) (_ : v.atBoundary = true),
      (v.feed bytes).atBoundary = true := by
  sorry

theorem osc_whole (v : Vt.Vt) (p t : List UInt8)
    (plain : ∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A)
    (ends : t = [0x07] ∨ t = [0x1B, 0x5C])
    (fits : p.length + t.length + 2 ≤ Mediation.holdCap + 1) :
    (∀ k,
        k < p.length + t.length + 2 →
          (Mediation.feed v .ground (([0x1B, 0x5D] ++ p ++ t).take k)).visible = []) ∧
      (Mediation.feed v .ground ([0x1B, 0x5D] ++ p ++ t)).visible =
        if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
          if (Stream.oscVerdict (Stream.titleKept (p.take Vt.oscKept))).written then
            [0x1B, 0x5D] ++ Stream.titleKept (p.take Vt.oscKept) ++ t
          else []
        else
          if (Stream.oscVerdict p).written then [0x1B, 0x5D] ++ Mediation.shownPayload p ++ t
          else [] := by
  sorry

@[kills osc_whole]
theorem osc_whole_rejects_streaming :
    ¬∀ (v : Vt.Vt) (p t : List UInt8),
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (t = [0x07] ∨ t = [0x1B, 0x5C]) →
          p.length + t.length + 2 ≤ Mediation.holdCap + 1 →
          (∀ k,
              k < p.length + t.length + 2 →
                ((Stream.streamsLong Mediation.feed) v .ground
                      (([0x1B, 0x5D] ++ p ++ t).take k)).visible =
                  []) ∧
            ((Stream.streamsLong Mediation.feed) v .ground ([0x1B, 0x5D] ++ p ++ t)).visible =
              if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
                if (Stream.oscVerdict (Stream.titleKept (p.take Vt.oscKept))).written then
                  [0x1B, 0x5D] ++ Stream.titleKept (p.take Vt.oscKept) ++ t
                else []
              else
                if (Stream.oscVerdict p).written then [0x1B, 0x5D] ++ Mediation.shownPayload p ++ t
                else [] := by
  sorry

@[kills osc_whole]
theorem osc_whole_rejects_split_flag :
    ¬∀ (v : Vt.Vt) (p t : List UInt8),
        (∀ b ∈ p, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A) →
          (t = [0x07] ∨ t = [0x1B, 0x5C]) →
          p.length + t.length + 2 ≤ Mediation.holdCap + 1 →
          (∀ k,
              k < p.length + t.length + 2 →
                ((Stream.readsAs
                        ([0x1B, 0x5D] ++
                          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                            Vt.Ref.utf8 [0x1F1EB, 0x1F1F7]) ++
                          [0x07])
                        ([0x1B, 0x5D] ++
                          ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) ++
                          [0x07])
                        Mediation.feed)
                      v .ground (([0x1B, 0x5D] ++ p ++ t).take k)).visible =
                  []) ∧
            ((Stream.readsAs
                    ([0x1B, 0x5D] ++
                      ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++
                        Vt.Ref.utf8 [0x1F1EB, 0x1F1F7]) ++
                      [0x07])
                    ([0x1B, 0x5D] ++
                      ([0x32, 0x3B] ++ List.replicate 2038 0x61 ++ Vt.Ref.utf8 [0x1F1EB]) ++
                      [0x07])
                    Mediation.feed)
                  v .ground ([0x1B, 0x5D] ++ p ++ t)).visible =
              if Stream.oscNumber p = some 0 ∨ Stream.oscNumber p = some 2 then
                if (Stream.oscVerdict (Stream.titleKept (p.take Vt.oscKept))).written then
                  [0x1B, 0x5D] ++ Stream.titleKept (p.take Vt.oscKept) ++ t
                else []
              else
                if (Stream.oscVerdict p).written then [0x1B, 0x5D] ++ Mediation.shownPayload p ++ t
                else [] := by
  sorry

theorem lines_exact (v : Vt.Vt) (bytes : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (kept : Vt.mayErase bytes = false)
    (fits : (v.feed bytes).scrollback.length < Vt.sbCap) :
    (Mediation.feed v .ground bytes).lines =
      decide (v.scrollback.length < (v.feed bytes).scrollback.length) := by
  sorry

@[kills lines_exact]
theorem lines_exact_rejects_lineless :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          (v.feed bytes).scrollback.length < Vt.sbCap →
          ((Stream.lineless Mediation.feed) v .ground bytes).lines =
            decide (v.scrollback.length < (v.feed bytes).scrollback.length) := by
  sorry

@[witness lines_exact]
theorem lines_exact_applies :
    ∃ (v : Vt.Vt) (bytes : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Vt.mayErase bytes = false),
      (v.feed bytes).scrollback.length < Vt.sbCap := by
  sorry

theorem lines_pushed (v : Vt.Vt) (bytes : List UInt8)
    (hv : Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v)
    (between : v.atBoundary = true) (kept : Vt.mayErase bytes = false)
    (lead : v.repeats = none ∨ Vt.repLed bytes = false) :
    (Mediation.feed v .ground bytes).lines =
      decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  sorry

@[kills lines_pushed]
theorem lines_pushed_rejects_lineless :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          v.repeats = none ∨ Vt.repLed bytes = false →
          ((Stream.lineless Mediation.feed) v .ground bytes).lines =
            decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  sorry

@[kills lines_pushed]
theorem lines_pushed_rejects_counted :
    ¬∀ (v : Vt.Vt) (bytes : List UInt8),
        Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v →
          v.atBoundary = true →
          Vt.mayErase bytes = false →
          v.repeats = none ∨ Vt.repLed bytes = false →
          ((Stream.counted Vt.Vt.scrollback Mediation.feed) v .ground bytes).lines =
            decide ((v.feed (Vt.Ref.eraseSaved ++ bytes)).scrollback ≠ []) := by
  sorry

@[witness lines_pushed]
theorem lines_pushed_applies :
    ∃ (v : Vt.Vt) (bytes : List UInt8) (_ :
      Vt.Live Vt.Vt.init Vt.Vt.feed Vt.Vt.resize Vt.Vt.quiesce Vt.Vt.Decodable v) (_ :
      v.atBoundary = true) (_ : Vt.mayErase bytes = false),
      v.repeats = none ∨ Vt.repLed bytes = false := by
  sorry

theorem parser_agrees (v : Vt.Vt) (chunks : List (List UInt8)) :
    (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).atBoundary =
        (chunks.foldl Vt.Vt.feed v).atBoundary ∧
      (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).windowTitle =
        (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_oscless :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.oscless Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.oscless Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_undecoded :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.undecoded Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.undecoded Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_end_unseen :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.unkept .endUnseen Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.unkept .endUnseen Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_uncancelled :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.uncancelled Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.uncancelled Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_c1_dropped :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.c1Dropped Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.c1Dropped Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_link_titles :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.unkept .linkTitles Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.unkept .linkTitles Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_ris_untitles :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.risUntitles Vt.Parser.feed) (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.risUntitles Vt.Parser.feed) (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

@[kills parser_agrees]
theorem parser_agrees_rejects_fresh :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.fresh (Vt.Parser.of (Vt.Vt.init 1 1)) Vt.Parser.feed)
                (Vt.Parser.of v)).atBoundary =
            (chunks.foldl Vt.Vt.feed v).atBoundary ∧
          (chunks.foldl (Vt.Ref.fresh (Vt.Parser.of (Vt.Vt.init 1 1)) Vt.Parser.feed)
                (Vt.Parser.of v)).windowTitle =
            (chunks.foldl Vt.Vt.feed v).windowTitle := by
  sorry

theorem parser_key_modes (v : Vt.Vt) (chunks : List (List UInt8)) :
    (chunks.foldl Vt.Parser.feed (Vt.Parser.of v)).keyModes =
      (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  sorry

@[kills parser_key_modes]
theorem parser_key_modes_rejects_unrestored :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl
              (Vt.Ref.readsAs (Stream.Token.csi (some 0x3F) [2004] 0x72).bytes [] Vt.Parser.feed)
              (Vt.Parser.of v)).keyModes =
          (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  sorry

@[kills parser_key_modes]
theorem parser_key_modes_rejects_soft_kept :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.readsAs (Vt.Ref.Seq.bytes .decstr) [] Vt.Parser.feed)
              (Vt.Parser.of v)).keyModes =
          (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  sorry

@[kills parser_key_modes]
theorem parser_key_modes_rejects_fresh :
    ¬∀ (v : Vt.Vt) (chunks : List (List UInt8)),
        (chunks.foldl (Vt.Ref.fresh (Vt.Parser.of (Vt.Vt.init 1 1)) Vt.Parser.feed)
              (Vt.Parser.of v)).keyModes =
          (chunks.foldl Vt.Vt.feed v).getModes.ofKeys := by
  sorry

theorem replay_cached (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan) :
    Replay.nextWith cache budget p = Replay.next budget p := by sorry

@[kills replay_cached]
theorem replay_cached_rejects_overrun :
    ¬∀ (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan),
        (fun (_ : Replay.Cache) (budget : Nat) (p : Replay.Plan) => Replay.next (budget + 1) p)
            cache budget p =
          Replay.next budget p := by
  sorry

@[kills replay_cached]
theorem replay_cached_rejects_stopped :
    ¬∀ (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan),
        (fun (_ : Replay.Cache) (_ : Nat) (_ : Replay.Plan) =>
              (none : Option (Render.Bytes × Replay.Plan)))
            cache budget p =
          Replay.next budget p := by
  sorry

@[kills replay_cached]
theorem replay_cached_rejects_cleared :
    ¬∀ (cache : Replay.Cache) (budget : Nat) (p : Replay.Plan),
        Replay.nextWith cache budget p = Replay.clearingHistory Replay.next budget p := by
  sorry

theorem shape_sets (v : Vt.Vt) (k : Fin 7) :
    Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
        Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
        Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
        (v.withShape k) ∧
      (v.withShape k).getModes = { v.getModes with cursorShape := k } ∧
      (v.withShape k).savedCursor = v.savedCursor ∧
      (v.withShape k).stashedCursor = v.stashedCursor := by
  sorry

@[kills shape_sets]
theorem shape_sets_rejects_unset :
    ¬∀ (v : Vt.Vt) (k : Fin 7),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.unset v k) ∧
          (Vt.Ref.unset v k).getModes = { v.getModes with cursorShape := k } ∧
          (Vt.Ref.unset v k).savedCursor = v.savedCursor ∧
          (Vt.Ref.unset v k).stashedCursor = v.stashedCursor := by
  sorry

@[kills shape_sets]
theorem shape_sets_rejects_reset :
    ¬∀ (v : Vt.Vt) (k : Fin 7),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k) ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k).getModes =
            { v.getModes with cursorShape := k } ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k).savedCursor =
            v.savedCursor ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withShape v k).stashedCursor =
            v.stashedCursor := by
  sorry

theorem saved_origin_sets (v : Vt.Vt) (origin : Bool) :
    Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
        Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
        Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
        (v.withSavedOrigin origin) ∧
      (v.withSavedOrigin origin).getModes = v.getModes ∧
      (v.withSavedOrigin origin).savedCursor = Vt.Ref.Saved.plain origin v.savedCursor ∧
      (v.withSavedOrigin origin).stashedCursor =
        v.stashedCursor.map (Vt.Ref.Saved.plain origin) := by
  sorry

@[kills saved_origin_sets]
theorem saved_origin_sets_rejects_unset :
    ¬∀ (v : Vt.Vt) (origin : Bool),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.unset v origin) ∧
          (Vt.Ref.unset v origin).getModes = v.getModes ∧
          (Vt.Ref.unset v origin).savedCursor = Vt.Ref.Saved.plain origin v.savedCursor ∧
          (Vt.Ref.unset v origin).stashedCursor =
            v.stashedCursor.map (Vt.Ref.Saved.plain origin) := by
  sorry

@[kills saved_origin_sets]
theorem saved_origin_sets_rejects_reset :
    ¬∀ (v : Vt.Vt) (origin : Bool),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick Vt.Vt.windowTitle Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v origin) ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v origin).getModes =
            v.getModes ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v origin).savedCursor =
            Vt.Ref.Saved.plain origin v.savedCursor ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withSavedOrigin v
                origin).stashedCursor =
            v.stashedCursor.map (Vt.Ref.Saved.plain origin) := by
  sorry

theorem title_sets (v : Vt.Vt) (title : String) :
    Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
        Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
        Vt.Vt.historyEnds Vt.stick (fun _ => "") Vt.Vt.repeats Vt.Vt.atBoundary v
        (v.withTitle title) ∧
      (v.withTitle title).windowTitle = title ∧
      (v.withTitle title).getModes = v.getModes ∧
      (v.withTitle title).savedCursor = v.savedCursor ∧
      (v.withTitle title).stashedCursor = v.stashedCursor := by
  sorry

@[kills title_sets]
theorem title_sets_rejects_unset :
    ¬∀ (v : Vt.Vt) (title : String),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick (fun _ => "") Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.unset v title) ∧
          (Vt.Ref.unset v title).windowTitle = title ∧
          (Vt.Ref.unset v title).getModes = v.getModes ∧
          (Vt.Ref.unset v title).savedCursor = v.savedCursor ∧
          (Vt.Ref.unset v title).stashedCursor = v.stashedCursor := by
  sorry

@[kills title_sets]
theorem title_sets_rejects_reset :
    ¬∀ (v : Vt.Vt) (title : String),
        Vt.Ref.ReadsAlike Vt.Vt.colCount Vt.Vt.rowCount Vt.Vt.getRow Vt.Vt.rowEnd Vt.Vt.cursorPos
            Vt.Vt.cursorHolds Vt.Vt.cursorWaits Vt.Vt.getPen Vt.Vt.getSlots Vt.Vt.scrollback
            Vt.Vt.historyEnds Vt.stick (fun _ => "") Vt.Vt.repeats Vt.Vt.atBoundary v
            (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title) ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).windowTitle = title ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).getModes =
            v.getModes ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).savedCursor =
            v.savedCursor ∧
          (Vt.Ref.setAfter (Vt.Ref.resets Vt.Vt.feed) Vt.Vt.withTitle v title).stashedCursor =
            v.stashedCursor := by
  sorry

end Terminal
