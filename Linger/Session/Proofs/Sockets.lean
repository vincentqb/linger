module

public import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreSpec
import all Linger.Session.CoreCode.Sockets

public section

namespace Linger.Session

theorem listens_unix (dir id : String) : (listens dir id).all (·.port.isNone) = true := by
  simp [listens, Os.Listen.Endpoint.port]

theorem listens_eq (dir id : String) : listens dir id = listensOf dir id := by
  simp [listens, listensOf, socketSuffix, keysSuffix, notifySuffix]

theorem listenPath_clients (dir id : String) :
    listenPath (listens dir id) .clients = dir ++ "/" ++ id ++ socketSuffix := by
  simp [listenPath, listens, Socket.place]

theorem listenPath_keys (dir id : String) :
    listenPath (listens dir id) .keys = dir ++ "/" ++ id ++ keysSuffix := by
  simp [listenPath, listens, Socket.place]

theorem listenPath_notify (dir id : String) :
    listenPath (listens dir id) .notify = dir ++ "/" ++ id ++ notifySuffix := by
  simp [listenPath, listens, Socket.place]

end Linger.Session
