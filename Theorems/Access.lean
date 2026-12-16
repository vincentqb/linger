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
      Os.env.dirUse = Os.Env.dirPolicy 0o700 ∧
      (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
      ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id :=
  ⟨Os.Env.dirMode_eq, Os.Env.fileMode_eq, Os.Env.dirUse_eq, Session.listens_unix,
    Session.listens_eq⟩

theorem user_alone_rejects_shared_dirs :
    ¬((Os.Env.sharedDirs Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedDirs Os.env).fileMode = 0o600 ∧
        (Os.Env.sharedDirs Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) :=
  fun h => absurd h.1 (by decide)

theorem user_alone_rejects_shared_files :
    ¬((Os.Env.sharedFiles Os.env).dirMode = 0o700 ∧
        (Os.Env.sharedFiles Os.env).fileMode = 0o600 ∧
        (Os.Env.sharedFiles Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) :=
  fun h => absurd h.2.1 (by decide)

theorem user_alone_rejects_followed_links :
    ¬((Os.Env.followsAny Os.env).dirMode = 0o700 ∧
        (Os.Env.followsAny Os.env).fileMode = 0o600 ∧
        (Os.Env.followsAny Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  -- a policy that opened through every link would open through one where linger chose the
  -- directory, which the policy refuses
  intro h
  have planted := congrFun (congrFun (congrFun h.2.2.1 0) false) .link
  simp [Os.Env.followsAny, Os.Env.dirPolicy] at planted

theorem user_alone_rejects_any_owner :
    ¬((Os.Env.anyOwner Os.env).dirMode = 0o700 ∧
        (Os.Env.anyOwner Os.env).fileMode = 0o600 ∧
        (Os.Env.anyOwner Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  -- a policy that judged every directory as the user's own would use one of user 1's, closed to
  -- 0700, which the policy refuses
  intro h
  have other :
    Os.env.dirUse 0 false (.directory 0 0o700) =
      Os.Env.dirPolicy 0o700 0 false (.directory 1 0o700) :=
    congrFun (congrFun (congrFun h.2.2.1 0) false) (.directory 1 0o700)
  rw [Os.Env.dirUse_eq] at other
  simp [Os.Env.dirPolicy] at other

theorem user_alone_rejects_kept_bits :
    ¬((Os.Env.keepsBits Os.env).dirMode = 0o700 ∧
        (Os.Env.keepsBits Os.env).fileMode = 0o600 ∧
        (Os.Env.keepsBits Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  -- a policy that kept a directory of the user's own as it was would keep one open to everyone,
  -- 0755, which the policy closes
  intro h
  have shared := congrFun (congrFun (congrFun h.2.2.1 0) false) (.directory 0 0o755)
  simp [Os.Env.keepsBits, Os.Env.dirPolicy] at shared

theorem user_alone_rejects_named_closed :
    ¬((Os.Env.closesNamed Os.env).dirMode = 0o700 ∧
        (Os.Env.closesNamed Os.env).fileMode = 0o600 ∧
        (Os.Env.closesNamed Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  -- a policy that closed a directory the person named when others may enter it would close a
  -- home of 0755 named as LINGER_DIR, which the policy refuses and leaves as it is
  intro h
  have home := congrFun (congrFun (congrFun h.2.2.1 0) true) (.directory 0 0o755)
  simp [Os.Env.closesNamed, Os.Env.dirPolicy] at home

theorem user_alone_rejects_named_unusable :
    ¬((Os.Env.usesUnusable Os.env).dirMode = 0o700 ∧
        (Os.Env.usesUnusable Os.env).fileMode = 0o600 ∧
        (Os.Env.usesUnusable Os.env).dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String), (Session.process.listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String), Session.process.listens dir id = Session.listensOf dir id) := by
  -- a policy that used every directory the person named that no one else may enter would use one
  -- of 0500, which its owner may not write in and the policy refuses
  intro h
  have unwritable := congrFun (congrFun (congrFun h.2.2.1 0) true) (.directory 0 0o500)
  simp [Os.Env.usesUnusable, Os.Env.dirPolicy] at unwritable

theorem user_alone_rejects_tcp :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        Os.env.dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String),
          ((Process.listensTcp Session.process).listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String),
          (Process.listensTcp Session.process).listens dir id = Session.listensOf dir id) := by
  -- a daemon that listened on TCP port 8080 besides would listen on an IP port
  intro h
  have tcp := h.2.2.2.1 "" ""
  simp [Process.listensTcp, Session.listensTcp, Os.Listen.Endpoint.port] at tcp

theorem user_alone_rejects_nothing :
    ¬(Os.env.dirMode = 0o700 ∧
        Os.env.fileMode = 0o600 ∧
        Os.env.dirUse = Os.Env.dirPolicy 0o700 ∧
        (∀ (dir id : String),
          ((Process.listensNothing Session.process).listens dir id).all (·.port.isNone) = true) ∧
        ∀ (dir id : String),
          (Process.listensNothing Session.process).listens dir id = Session.listensOf dir id) := by
  -- a daemon that listened on nothing would not listen on its session's socket
  intro h
  have silent := h.2.2.2.2 "" ""
  simp [Process.listensNothing, Session.listensOf] at silent

end Linger
