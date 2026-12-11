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

end Linger.Import
