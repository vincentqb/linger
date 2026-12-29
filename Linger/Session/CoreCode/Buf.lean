module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Buf

structure BufRec where
  private bytes : ByteArray := .empty
  deriving Inhabited

abbrev Buf : Type := BufRec

def Buf.empty : Buf := {}

def owedLen (b : Buf) : Nat := b.bytes.size

private def bufSize (b : Buf) : Nat := b.bytes.size

def admits (cap owed size : Nat) : Bool := decide (owed + size ≤ cap)

def bufOffer (cap : Nat) (b : Buf) (more : ByteArray) : Buf × Bool :=
  if admits cap (owedLen b) more.size then ({ bytes := b.bytes ++ more }, false) else (b, true)

def bufAdvance (b : Buf) (n : Nat) : Buf := { bytes := b.bytes.extract n b.bytes.size }

def writeFrom (b : Buf) : ByteArray := b.bytes

abbrev ReachableIn (cap : Nat) : Buf → Prop := InputReach Buf.empty bufOffer bufAdvance cap

end Linger.Session.Buf

namespace Linger.Session

@[expose]
def queue : Buf.Queue where
  B := Buf.Buf
  empty := Buf.Buf.empty
  offer := Buf.bufOffer
  admits := Buf.admits
  advance := Buf.bufAdvance
  owed := Buf.owedLen
  pending := Buf.writeFrom

end Linger.Session
