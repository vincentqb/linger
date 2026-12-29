module

public import Os.CoreSpec

public section

namespace Linger.Session

def socketSuffix : String := ".sock"

def keysSuffix : String := ".keys"

def notifySuffix : String := ".notify"

def listens (dir id : String) : List Os.Listen.Endpoint :=
  [.unix (dir ++ "/" ++ id ++ socketSuffix) true, .unix (dir ++ "/" ++ id ++ keysSuffix) true,
    .unix (dir ++ "/" ++ id ++ notifySuffix) false]

inductive Socket where
  | clients
  | keys
  | notify

def Socket.place : Socket → Nat
  | .clients => 0
  | .keys => 1
  | .notify => 2

def listenPath (endpoints : List Os.Listen.Endpoint) (socket : Socket) : String :=
  match endpoints[socket.place]? with
  | some (.unix path _) => path
  | _ => ""

end Linger.Session
