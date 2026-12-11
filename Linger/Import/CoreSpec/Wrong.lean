module

public import Linger.Import.CoreSpec

public section

/-! # The import's wrong parts

The wrong imports the kills put in place of linger's, each with what it gets wrong, over
`Linger.Import.CoreSpec`. `Challenge.lean` imports this module for its kills. Bodies are exposed:
each definition here is its own specification. -/

namespace Linger.Import

variable {V : Type}

/-- A wrong import: one whose kill of a saved pane leaves its name the record of a program a
hangup killed. -/
@[expose]
def Importer.hangsUp (I : Importer V) : Importer V := { I with dismissal := .ended (.signaled 1) }

/-- A wrong import: one whose capture of any pane is twice the limit and a byte more. -/
@[expose]
def Importer.uncapped (I : Importer V) : Importer V :=
  { I with captureBytes := fun _ => List.replicate (2 * I.captureLimit + 1) 0 }

/-- A wrong import: one whose kill of a saved pane leaves the records as they were, recording no
end. -/
@[expose]
def Importer.recordsNothing (I : Importer V) : Importer V :=
  { I with dismiss := fun records _ => records }

/-- A wrong import: one whose kill of a saved pane also removes the socket of its name, as a kill
of a live session does. -/
@[expose]
def Importer.dropsSocket (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with sockets := (I.dismiss records name).sockets.erase name } }

/-- A wrong import: one whose kill of a saved pane also deletes the checkpoint of its name, as a
kill of a saved session does. -/
@[expose]
def Importer.dropsCheckpoint (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with
        checkpoints := (I.dismiss records name).checkpoints.erase name } }

/-- A wrong import: one whose kill of a saved pane also frees its name's entry in the names
directory, as a kill of a session frees its name. -/
@[expose]
def Importer.dropsEntry (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with entries := (I.dismiss records name).entries.erase name } }

/-- A wrong import: one whose kill of a saved pane also removes the notification socket of its
name, as a session's end does. -/
@[expose]
def Importer.dropsNotify (I : Importer V) : Importer V :=
  { I with
    dismiss := fun records name =>
      { I.dismiss records name with notifies := (I.dismiss records name).notifies.erase name } }

/-- A wrong import: one that lists no pane of a save. -/
@[expose]
def Importer.listsNothing (I : Importer V) : Importer V := { I with listed := fun _ _ => [] }

/-- A wrong import: one that lists every pane of a save, whatever records linger keeps of its
name. -/
@[expose]
def Importer.listsAll (I : Importer V) : Importer V := { I with listed := fun _ panes => panes }

/-- A wrong import: one whose attach of a saved pane writes its checkpoint whatever record holds
its name. -/
@[expose]
def Importer.overwrites (I : Importer V) : Importer V :=
  { I with adopt := fun _ pane contents => some (I.checkpoint pane contents) }

/-- A wrong import: one whose export refuses once it has waited two seconds for a live session's
daemon, as long as a loaded host makes the daemon take. The headline that no verdict rests on a
wait shorter than the hang bound rejects it. -/
@[expose]
def Importer.exportsBriefly (I : Importer V) : Importer V := { I with exportMs := 2000 }

/-- A wrong import: one that says a command it runs timed out once it has run a second. The
headline that no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Importer.commandsBriefly (I : Importer V) : Importer V := { I with commandMs := 1000 }

/-- A wrong import: one that gives every pane the checkpoint of `screen`, in no directory and with
no field. -/
@[expose]
def Importer.blank (I : Importer V) (screen : V) : Importer V :=
  { I with checkpoint := fun _ _ => ⟨screen, "", []⟩ }

/-- A wrong import: one that records a pane's saved command line where the name of its foreground
command belongs. -/
@[expose]
def Importer.savedAsCommand (I : Importer V) : Importer V :=
  { I with
    checkpoint := fun pane contents =>
      I.checkpoint
        { pane with details := { pane.details with command := pane.details.savedCommand } }
        contents }

/-- A wrong import: one that records the name of a pane's foreground command as its saved command
line, which loses the line's arguments. -/
@[expose]
def Importer.commandAsSaved (I : Importer V) : Importer V :=
  { I with
    checkpoint := fun pane contents =>
      I.checkpoint
        { pane with details := { pane.details with savedCommand := pane.details.command } }
        contents }

/-- A wrong import: one that reads a pane with no capture as one whose capture is empty, so that
its record says its screen was saved. -/
@[expose]
def Importer.alwaysCaptured (I : Importer V) : Importer V :=
  { I with checkpoint := fun pane contents => I.checkpoint pane (some (contents.getD "")) }

end Linger.Import
