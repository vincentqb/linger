module

public import Linger.Session.CoreSpec

public section

namespace Linger.Import.Resurrect

structure Details where
  session : String := ""
  window : String := ""
  index : String := ""
  title : String := ""
  command : String := ""
  savedCommand : String := ""
  windowTitle : String := ""
  cols : Nat := 80
  rows : Nat := 24
  deriving BEq, Repr

structure Pane where
  name : String
  dir : String
  line : Nat
  details : Details := {}
  deriving BEq, Repr

@[expose]
def diagnostic (message : String) : String :=
  message.map fun c => if 32 ≤ c.toNat && (c.toNat < 127 || 160 ≤ c.toNat) then c else '?'

@[expose]
def captureLimit : Nat := 8 * 1024 * 1024

@[expose]
def captureInput (limit : Nat) (contents : String) : List UInt8 :=
  let bytes := contents.toUTF8.toList.take limit
  let bytes := if bytes.getLast? == some 10 then bytes.dropLast else bytes
  bytes.flatMap fun b => if b == 10 then [13, 10] else [b]

@[expose]
def commandNotice (details : Details) : String :=
  let command := if details.savedCommand.isEmpty then details.command else details.savedCommand
  if command.isEmpty then ""
  else "\x1b[0m\x1b(B\x0f\x1b[?7h\r\nSaved foreground command: " ++ diagnostic command ++ "\r\n"

@[expose]
def paneLabels (pane : Pane) (contents : Option String) : List (String × String) :=
  [("tmux.session", pane.details.session), ("tmux.window", pane.details.window),
    ("tmux.pane", pane.details.index), ("tmux.title", pane.details.title),
    ("tmux.command", pane.details.command), ("tmux.saved-command", pane.details.savedCommand),
    ("tmux.window-title", pane.details.windowTitle),
    ("tmux.capture", if contents.isSome then "saved" else "none")]

@[expose]
def exportMs : Nat := Os.hangMs

@[expose]
def commandMs : Nat := Os.hangMs

@[expose]
def listedMs : Nat := 1000

end Linger.Import.Resurrect

namespace Linger.Import

-- \cite{tmux-resurrect}
structure Importer (V : Type) where
  listed : Session.Records → List Resurrect.Pane → List Resurrect.Pane
  adopt : Session.Records → Resurrect.Pane → Option String → Option (Session.Checkpoint.Ckpt V)
  dismiss : Session.Records → String → Session.Records
  dismissal : Session.Record
  captureLimit : Nat
  captureBytes : String → List UInt8
  checkpoint : Resurrect.Pane → Option String → Session.Checkpoint.Ckpt V
  exportMs : Nat
  commandMs : Nat
  listedMs : Nat

end Linger.Import
