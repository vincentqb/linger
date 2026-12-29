module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session

@[expose, reducible]
def Record.Kept (afterSave : List UInt8 → Option (List UInt8)) : Prop :=
  ∀ bytes, afterSave bytes = some bytes

@[expose, reducible]
def Disk.Durable (afterCrash : Option ByteArray → ByteArray → Bool → Option ByteArray) : Prop :=
  ∀ old new,
    afterCrash old new true = some new ∧
      (afterCrash old new false = old ∨ afterCrash old new false = some new)

-- \cite{xdg-basedir, systemd-tmpfiles}
@[expose, reducible]
def Cleaner.Ages (removes : Nat → Cleaner.Entry → Bool) : Prop :=
  ∀ now e, removes now e = true → e.emptyDirectory = true ∨ e.newest + Cleaner.leastAge ≤ now

@[expose, reducible]
def Pty.Delivers (reads : Pty.Mode → ByteArray → ByteArray) : Prop :=
  ∀ written, reads .raw written = written

@[expose, reducible]
def Pty.Foreground (reported seen : UInt32 → Option Foreground) : Prop :=
  ∀ master fg, reported master = some fg → seen master = some fg

@[expose, reducible]
def Pty.Echo (reported set : UInt32 → Option Bool) : Prop :=
  ∀ master echo, reported master = some echo → set master = some echo

@[expose, reducible]
def Pty.Hangs (hangs : Bool → Bool) : Prop := hangs false = true

@[expose, reducible]
def Spawn.Runs
    (start :
      String → String → Array String → List (List UInt8) → Spawn.Reset → Option Spawn.Started) :
    Prop :=
  ∀ dir prog args envp reset started,
    start dir prog args envp reset = some started →
      started.argv = prog :: args.toList ∧ started.dir = dir

@[expose, reducible]
def Spawn.Clean
    (start :
      String → String → Array String → List (List UInt8) → Spawn.Reset → Option Spawn.Started) :
    Prop :=
  ∀ dir prog args envp reset started,
    start dir prog args envp reset = some started →
      (∀ fd, fd < 3 → started.descriptor fd = some .terminal) ∧
        (reset.dispositions = true → ∀ sig, started.ignored sig = false) ∧
        (reset.mask = true → ∀ sig, started.blocked sig = false) ∧
        (reset.descriptors = true → ∀ fd, 3 ≤ fd → started.descriptor fd = none) ∧
        (reset.hugePages = true → started.hugePages = true)

@[expose, reducible]
def Signal.Ends (gone : UInt32 → Nat → Nat → Bool) : Prop :=
  ∀ pid ms, Os.hangMs ≤ ms → gone 9 ms pid

@[expose, reducible]
def Poll.Sleeps (quiet : Int32 → Nat → Prop) : Prop :=
  ∀ timeout ms, quiet timeout ms → 0 ≤ timeout.toInt ∧ timeout.toInt ≤ ms

@[expose, reducible]
def Clock.Shared (read : Nat → Nat → Nat) : Prop :=
  ∀ first second earlier later, earlier ≤ later → read first earlier ≤ read second later

end Linger.Session

namespace Linger.Session.Driver

@[expose, reducible]
def Responds {S World Plan ε : Type}
    (execute : S → World → (eff : Effect Plan) → Except ε (World × Reply eff)) : Prop :=
  ∀ st world eff, ∃ answer, execute st world eff = .ok answer

end Linger.Session.Driver

namespace Linger.Session.Claim

@[expose, reducible]
def Exclusive (grant : State → Nat → Nat → Bool) : Prop :=
  ∀ s actor resource, grant s actor resource = true → s.locks resource = none

end Linger.Session.Claim
