module

import Linger.Session.CoreCode.Buf
meta import Linger.Session.CoreCode.Buf

namespace Linger.Session.Buf.Tests

def bytes (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0x61)

example : (bufOffer 50 (bufOffer 100 .empty (bytes 40)).1 (bytes 20)).2 = true := by native_decide

example : owedLen (bufOffer 50 (bufOffer 100 .empty (bytes 40)).1 (bytes 20)).1 = 40 := by
  native_decide

example : owedLen (bufOffer 50 (bufOffer 100 .empty (bytes 40)).1 (bytes 10)).1 = 50 := by
  native_decide

example : (bufOffer 50 (bufOffer 100 .empty (bytes 40)).1 (bytes 10)).2 = false := by native_decide

end Linger.Session.Buf.Tests
