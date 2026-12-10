module

public import Linger.Session.CoreCode
public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreSpec
public import Terminal.CoreCode.Replay
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Cli
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.App.Proofs.Owners
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Explicit
import all Linger.App.Proofs.Listing
import Linger.Selector.Proofs.Porcelain
import all Linger.App.Proofs.Codec
import ExactJSON.LinesLaws
import all Linger.Selector.Proofs.Fetch
import all Linger.Display.Proofs.Title
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import Linger.Session.Proofs.Process
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Authority
import all Linger.Session.Proofs.Session
import Linger.Session.Proofs.Machine
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Wire
import Linger.Session.Proofs.Sockets
public import Linger.Session.CoreCode.Handoff
public import Linger.Session.CoreCode.Record
public import Linger.Session.CoreCode.Wire
public import Linger.Session.CoreCode.Start
public import Linger.Session.CoreCode.Sockets
public import Linger.Os.CoreCode.Env
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Vt.State
import all Linger.App.Proofs.Json

/-! # Part 3 of `Challenge.lean`, access: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem user_alone :
    Os.env.dirMode = 0o700 ∧
      Os.env.fileMode = 0o600 ∧
      ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true :=
  ⟨Os.Env.dirMode_eq, Os.Env.fileMode_eq, Session.listens_unix⟩

theorem user_alone_rejects_shared_dirs :
    ¬((Os.Env.sharedDirs Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedDirs Os.env).fileMode = 0o600 ∧
        ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) :=
  fun h => absurd h.1 (by decide)

theorem user_alone_rejects_shared_files :
    ¬((Os.Env.sharedFiles Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedFiles Os.env).fileMode = 0o600 ∧
        ∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) :=
  fun h => absurd h.2.1 (by decide)

theorem user_alone_rejects_tcp :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        ∀ (dir id : String),
          ((Process.listensTcp Session.process).listens dir id).all (·.port.isNone) = true) := by
  -- a daemon that listened on TCP port 8080 besides would listen on an IP port
  intro h
  have tcp := h.2.2 "" ""
  simp [Process.listensTcp, Session.listensTcp, Os.Listen.Endpoint.port] at tcp

end Linger
