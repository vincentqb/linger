module

public import Os.CoreSpec

public section

/-! # Linger.Session.Sockets — what a session's daemon listens on

A session's daemon listens on its socket, `<id>.sock` in the sockets directory, which its clients
connect to, and is bound to the socket its program's notifications come to, `<id>.notify` there:
two Unix sockets in the directory, and no IP port (`listens`, `user_alone`). `Paths` names each
session's sockets by `listenPath` of what the process bundle's `listens` lists
(`Linger.Session.process`), so the daemon opens what the bundle lists, and a listing finds a
session by its socket's suffix (`socketSuffix`). -/

namespace Linger.Session

/-- The suffix of a session's socket after its ID. -/
def socketSuffix : String := ".sock"

/-- The suffix of the socket a session's program's notifications come to after its ID. -/
def notifySuffix : String := ".notify"

/-- What the daemon of the session with ID `id` listens on or is bound to in the directory `dir`:
its socket, a stream socket that takes connections, and the datagram socket its program's
notifications come to, two Unix sockets in `dir` (`user_alone`). -/
def listens (dir id : String) : List Os.Listen.Endpoint :=
  [.unix (dir ++ "/" ++ id ++ socketSuffix) true, .unix (dir ++ "/" ++ id ++ notifySuffix) false]

/-- The path of the Unix socket of `endpoints` that takes connections when `stream`, and of the
datagram one otherwise, or `""` when it lists none: of what a session's daemon listens on, the
paths `Paths` gives a session's socket and its notifications' socket, so that its daemon opens
exactly what it lists. -/
def listenPath (endpoints : List Os.Listen.Endpoint) (stream : Bool) : String :=
  (endpoints.findSome? fun
        | .unix path kind => if kind == stream then some path else none
        | .tcp _ | .udp _ => none).getD
    ""

end Linger.Session
