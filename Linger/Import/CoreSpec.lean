module

public import Linger.Session.CoreSpec

public section

/-! # What import headlines are stated in

One pane of a tmux-resurrect save, as an import reads it, what an import writes of a pane: the
fields that record it, the terminal input its capture becomes, at most `captureLimit` of its
bytes, and the notice of its saved command, how long an import waits for the daemons it asks and
for each command it runs, and linger's import of a save, one bundle (`Importer`) of what it lists,
writes and leaves of a save's panes. -/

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

/-- Replace terminal controls in display text, preserving its other characters. -/
@[expose]
def diagnostic (message : String) : String :=
  message.map fun c => if 32 ≤ c.toNat && (c.toNat < 127 || 160 ≤ c.toNat) then c else '?'

/-- Maximum retained capture bytes per pane; oversize input is refused at the `IO` boundary. -/
@[expose]
def captureLimit : Nat := 8 * 1024 * 1024

/-- Turn captured lines into terminal input, keeping at most `limit` of their bytes. The archive's
final newline is framing; other newlines start at column zero. The pure adapter also bounds its
input. -/
@[expose]
def captureInput (limit : Nat) (contents : String) : List UInt8 :=
  let bytes := contents.toUTF8.toList.take limit
  let bytes := if bytes.getLast? == some 10 then bytes.dropLast else bytes
  bytes.flatMap fun b => if b == 10 then [13, 10] else [b]

/-- Append the saved foreground command as printable output above a fresh prompt.
Reset the pen, character set and wrapping before the notice; absent commands add nothing. -/
@[expose]
def commandNotice (details : Details) : String :=
  let command := if details.savedCommand.isEmpty then details.command else details.savedCommand
  if command.isEmpty then ""
  else "\x1b[0m\x1b(B\x0f\x1b[?7h\r\nSaved foreground command: " ++ diagnostic command ++ "\r\n"

/-- The provenance fields that record the pane: its source identity, title and exact commands, and whether
its contents were captured. -/
@[expose]
def paneLabels (pane : Pane) (contents : Option String) : List (String × String) :=
  [("tmux.session", pane.details.session), ("tmux.window", pane.details.window),
    ("tmux.pane", pane.details.index), ("tmux.title", pane.details.title),
    ("tmux.command", pane.details.command), ("tmux.saved-command", pane.details.savedCommand),
    ("tmux.window-title", pane.details.windowTitle),
    ("tmux.capture", if contents.isSome then "saved" else "none")]

/-- How long `ls --resurrect` waits for each live session's daemon to say where its program runs,
all of them at once: the hang bound, past which it takes a silent daemon as hung and refuses the
export, which would otherwise give that session's start directory. `patient` holds an import's
`exportMs` to it. -/
@[expose]
def exportMs : Nat := Os.hangMs

/-- How long each command the import runs may take, the query of a running tmux server and each
read of a pane's capture archive: the hang bound, past which the import retires the command and
says that it timed out. `patient` holds an import's `commandMs` to it. -/
@[expose]
def commandMs : Nat := Os.hangMs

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
