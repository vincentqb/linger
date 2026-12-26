module

public import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreSpec
import all Linger.Session.CoreCode.Sockets

public section

/-! # What a session's daemon listens on

A session's daemon listens on its three Unix sockets in the sockets directory, as
`Linger.Session.listensOf` says, and on no IP port (`user_alone`), and the paths `Paths` gives
them are the ones `listens` lists. -/

namespace Linger.Session

/-- What a session's daemon listens on holds no IP port (`user_alone`). -/
theorem listens_unix (dir id : String) : (listens dir id).all (·.port.isNone) = true := by
  simp [listens, Os.Listen.Endpoint.port]

/-- A session's daemon listens on its socket, its keyboard and its notifications' socket in the
directory, and on nothing else, as `listensOf` says (`user_alone`). -/
theorem listens_eq (dir id : String) : listens dir id = listensOf dir id := by
  simp [listens, listensOf, socketSuffix, keysSuffix, notifySuffix]

/-- The socket a session's clients connect to is the first that `listens` lists. -/
theorem listenPath_clients (dir id : String) :
    listenPath (listens dir id) .clients = dir ++ "/" ++ id ++ socketSuffix := by
  simp [listenPath, listens, Socket.place]

/-- A session's keyboard is the second socket that `listens` lists. -/
theorem listenPath_keys (dir id : String) :
    listenPath (listens dir id) .keys = dir ++ "/" ++ id ++ keysSuffix := by
  simp [listenPath, listens, Socket.place]

/-- The socket a session's program's notifications come to is the datagram socket `listens`
lists. -/
theorem listenPath_notify (dir id : String) :
    listenPath (listens dir id) .notify = dir ++ "/" ++ id ++ notifySuffix := by
  simp [listenPath, listens, Socket.place]

end Linger.Session
