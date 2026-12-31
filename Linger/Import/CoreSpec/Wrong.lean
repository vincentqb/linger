module

public import Linger.Import.CoreSpec

public section

namespace Linger.Import

variable {V : Type}

@[expose]
def Importer.hangsUp (I : Importer V) : Importer V := { I with dismissal := .ended (.signaled 1) }

@[expose]
def Importer.uncapped (I : Importer V) : Importer V :=
  { I with captureBytes := fun _ => List.replicate (2 * I.captureLimit + 1) 0 }

@[expose]
def Importer.recordsNothing (I : Importer V) : Importer V :=
  { I with dismiss := fun records _ => records }

@[expose]
def Importer.dropsSocket (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with sockets := (I.dismiss records name).sockets.erase name } }

@[expose]
def Importer.dropsCheckpoint (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with
        checkpoints := (I.dismiss records name).checkpoints.erase name } }

@[expose]
def Importer.dropsEntry (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with entries := (I.dismiss records name).entries.erase name } }

@[expose]
def Importer.dropsNotify (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with notifies := (I.dismiss records name).notifies.erase name } }

@[expose]
def Importer.listsNothing (I : Importer V) : Importer V := { I with listed := fun _ _ => [] }

@[expose]
def Importer.listsAll (I : Importer V) : Importer V := { I with listed := fun _ panes => panes }

@[expose]
def Importer.overwrites (I : Importer V) : Importer V :=
  { I with adopt := fun _ pane contents => some (I.checkpoint pane contents) }

@[expose]
def Importer.exportsBriefly (I : Importer V) : Importer V := { I with exportMs := 2000 }

@[expose]
def Importer.commandsBriefly (I : Importer V) : Importer V := { I with commandMs := 1000 }

@[expose]
def Importer.listsBriefly (I : Importer V) : Importer V := { I with listedMs := 100 }

@[expose]
def Importer.exportsForAnHour (I : Importer V) : Importer V := { I with exportMs := 3600000 }

@[expose]
def Importer.commandsForAnHour (I : Importer V) : Importer V := { I with commandMs := 3600000 }

@[expose]
def Importer.listsSlowly (I : Importer V) : Importer V := { I with listedMs := Os.hangMs }

@[expose]
def Importer.blank (I : Importer V) (screen : V) : Importer V :=
  { I with checkpoint := fun _ _ => { vt := screen, cwd := "", fields := [] } }

@[expose]
def Importer.savedAsCommand (I : Importer V) : Importer V :=
  { I with
    checkpoint := fun pane contents =>
      I.checkpoint
        { pane with details := { pane.details with command := pane.details.savedCommand } }
        contents }

@[expose]
def Importer.commandAsSaved (I : Importer V) : Importer V :=
  { I with
    checkpoint := fun pane contents =>
      I.checkpoint
        { pane with details := { pane.details with savedCommand := pane.details.command } }
        contents }

@[expose]
def Importer.alwaysCaptured (I : Importer V) : Importer V :=
  { I with checkpoint := fun pane contents => I.checkpoint pane (some (contents.getD "")) }

@[expose]
def Importer.withCheckpoint (I : Importer V)
    (ck : Resurrect.Pane → Option String → Session.Checkpoint.Ckpt V) : Importer V :=
  { I with
    checkpoint := ck
    adopt := fun records pane contents =>
      (I.adopt records pane contents).map fun _ => ck pane contents }

@[expose]
def Importer.blankScreens (I : Importer V) (init : Nat → Nat → V) : Importer V :=
  I.withCheckpoint fun pane contents =>
    { I.checkpoint pane contents with vt := init pane.details.cols pane.details.rows }

@[expose]
def Importer.uncaptured (I : Importer V) : Importer V :=
  Importer.withCheckpoint { I with captureBytes := fun _ => [] } fun pane contents =>
    { I.checkpoint pane contents with vt := (I.checkpoint pane none).vt }

@[expose]
def Importer.keepsNothing (I : Importer V) : Importer V := { I.uncaptured with captureLimit := 0 }

@[expose]
def Importer.unlabelled (I : Importer V) : Importer V :=
  I.withCheckpoint fun pane contents =>
    { I.checkpoint pane contents with
      fields :=
        (I.checkpoint pane contents).fields.filter fun field =>
          ["tmux.command", "tmux.saved-command", "tmux.capture"].contains field.1 }

end Linger.Import
