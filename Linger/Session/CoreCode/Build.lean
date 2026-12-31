module

public section

namespace Linger.Session.Build

@[noinline]
def stamp : String := "linger-build:669"

def decimal (bytes : List UInt8) : Option Nat :=
  if bytes.isEmpty || !bytes.all (fun b => 0x30 ≤ b && b ≤ 0x39) then none
  else some (bytes.foldl (fun n b => 10 * n + (b.toNat - 0x30)) 0)

def number : Nat := (decimal (stamp.toUTF8.toList.drop "linger-build:".length)).getD 0

end Linger.Session.Build
