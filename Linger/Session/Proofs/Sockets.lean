module

public import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreSpec
import all Linger.Session.CoreCode.Sockets

public section

/-! # What a session's daemon listens on

A session's daemon listens on its two Unix sockets in the sockets directory, as
`Linger.Session.listensOf` says, and on no IP port (`user_alone`), and the paths `Paths` gives
them are the ones `listens` lists. -/

namespace Linger.Session

/-- What a session's daemon listens on holds no IP port (`user_alone`). -/
theorem listens_unix (dir id : String) : (listens dir id).all (·.port.isNone) = true := by
  simp [listens, Os.Listen.Endpoint.port]

/-- A session's daemon listens on its socket and its notifications' socket in the directory, and
on nothing else, as `listensOf` says (`user_alone`). -/
theorem listens_eq (dir id : String) : listens dir id = listensOf dir id := by
  simp [listens, listensOf, socketSuffix, notifySuffix]

/-- The socket that takes a session's connections is the stream socket `listens` lists. -/
theorem listenPath_stream (dir id : String) :
    listenPath (listens dir id) true = dir ++ "/" ++ id ++ socketSuffix := by
  simp [listenPath, listens]

/-- The socket a session's program's notifications come to is the datagram socket `listens`
lists. -/
theorem listenPath_datagram (dir id : String) :
    listenPath (listens dir id) false = dir ++ "/" ++ id ++ notifySuffix := by
  simp [listenPath, listens]

end Linger.Session
