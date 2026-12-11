module

public import Linger.Session.CoreCode.Process
public import Linger.Session.CoreSpec.Wrong
import all Linger.Os.Proofs.Env
import Linger.Session.Proofs.Sockets
public import Linger.Os.CoreCode.Env
public import Linger.Os.CoreSpec.Wrong

/-! # Part 3 of `Challenge.lean`, access: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Session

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
