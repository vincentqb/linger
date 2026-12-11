module

public import Linger.Session.CoreSpec

public section

/-! # What import headlines are stated in

One pane of a tmux-resurrect save, as an import reads it, and linger's import of a save, one bundle
(`Importer`) of what it lists, writes and leaves of a save's panes. -/

namespace Linger.Import.Resurrect

/-- Information about the original tmux pane, retained independently of the fresh shell. -/
structure Details where
  /-- Original tmux session name. -/
  session : String := ""
  /-- Original tmux window index. -/
  window : String := ""
  /-- Original tmux pane index, distinct from tmux's internal pane ID. -/
  index : String := ""
  /-- Saved pane title. -/
  title : String := ""
  /-- Foreground command name at save time, not the last completed shell command. -/
  command : String := ""
  /-- Saved foreground command line, without the file format's colon sentinel. -/
  savedCommand : String := ""
  /-- Saved window title. -/
  windowTitle : String := ""
  /-- Saved layout width; 80 when the layout cannot be resolved. -/
  cols : Nat := 80
  /-- Saved layout height; 24 when the layout cannot be resolved. -/
  rows : Nat := 24
  deriving BEq, Repr

/-- One saved pane and its independent linger session. -/
structure Pane where
  /-- The projected linger session name; parsing accepts only canonical names. -/
  name : String
  /-- The decoded working directory; parsing expands `~` and a `~/` prefix to the home
  directory and rejects NUL. -/
  dir : String
  /-- The 1-based line of the pane record in the save, for diagnostics and catalog rows. -/
  line : Nat
  /-- Original pane metadata; never used to launch a saved command. -/
  details : Details := {}
  deriving BEq, Repr

end Linger.Import.Resurrect

namespace Linger.Import

/-- **linger's import** of a tmux-resurrect save, over the terminal `V` its checkpoints hold: the
panes `ls` and the chooser list, what an attach or a resume of a pane writes, what a kill of one
leaves, the most of a pane's capture it keeps, how a capture becomes terminal input and the
checkpoint an import gives a pane. -/
structure Importer (V : Type) where
  /-- The panes of a save that `ls` and the chooser list, given linger's records. -/
  listed : Session.Records → List Resurrect.Pane → List Resurrect.Pane
  /-- What an attach or a resume of a saved pane writes, given the records of its name and what
  its capture holds: a checkpoint, or nothing. -/
  adopt : Session.Records → Resurrect.Pane → Option String → Option (Session.Checkpoint.Ckpt V)
  /-- The records a kill of the saved pane of a name leaves. -/
  dismiss : Session.Records → String → Session.Records
  /-- The end record a kill of a saved pane leaves its name. -/
  dismissal : Session.Record
  /-- The most bytes of a pane's capture an import keeps. -/
  captureLimit : Nat
  /-- A pane's captured lines as the terminal input that seeds its screen. -/
  captureBytes : String → List UInt8
  /-- The checkpoint an import gives a saved pane, of what its capture holds when it has one. -/
  checkpoint : Resurrect.Pane → Option String → Session.Checkpoint.Ckpt V
  /-- How long, in milliseconds, `ls --resurrect` waits for each live session's daemon to say
  where its program runs, before it refuses the export. -/
  exportMs : Nat
  /-- How long, in milliseconds, each command an import runs may take, the query of a running
  tmux server and each read of a pane's capture archive, before the import says it timed out. -/
  commandMs : Nat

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

/-- A wrong import: one that lists no pane of a save. -/
@[expose]
def Importer.listsNothing (I : Importer V) : Importer V := { I with listed := fun _ _ => [] }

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
