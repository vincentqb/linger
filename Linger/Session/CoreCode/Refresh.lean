module

import Linger.Session.CoreCode.Sockets

public section

namespace Linger.Session

def refreshMs : Nat := 3600000

def refreshDue (last : Option Nat) (now : Nat) : Bool := last.all (· + refreshMs ≤ now)

def refreshed (sockets state id : String) : List String :=
  [sockets ++ "/" ++ id ++ socketSuffix, sockets ++ "/" ++ id ++ keysSuffix,
    sockets ++ "/" ++ id ++ notifySuffix, sockets ++ "/" ++ id ++ ".lock",
    state ++ "/.locks/" ++ id ++ ".lock", state ++ "/.locks/" ++ id ++ ".daemon"]

end Linger.Session
