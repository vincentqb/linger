module

public import Os.CoreSpec

public section

/-! # Linger.Session.Sockets — what a session's daemon listens on

A session's daemon listens on its socket, `<id>.sock` in the sockets directory, which its clients
connect to, and on its keyboard, `<id>.keys` there, on which each client that types has a line of
its own, and is bound to the socket its program's notifications come to, `<id>.notify` there: three
Unix sockets in the directory, and no IP port (`listens`, `user_alone`). `Paths` names each
session's sockets by `listenPath` of what the process bundle's `listens` lists
(`Linger.Session.process`), so the daemon opens what the bundle lists, and a listing finds a
session by its socket's suffix (`socketSuffix`): it is there while any of them is, bound first and
removed last. -/

namespace Linger.Session

/-- The suffix of a session's socket after its ID. -/
def socketSuffix : String := ".sock"

/-- The suffix of a session's keyboard after its ID: the socket on which what is typed comes. -/
def keysSuffix : String := ".keys"

/-- The suffix of the socket a session's program's notifications come to after its ID. -/
def notifySuffix : String := ".notify"

/-- What the daemon of the session with ID `id` listens on or is bound to in the directory `dir`:
its socket and its keyboard, stream sockets that take connections, and the datagram socket its
program's notifications come to, three Unix sockets in `dir` (`user_alone`). -/
def listens (dir id : String) : List Os.Listen.Endpoint :=
  [.unix (dir ++ "/" ++ id ++ socketSuffix) true, .unix (dir ++ "/" ++ id ++ keysSuffix) true,
    .unix (dir ++ "/" ++ id ++ notifySuffix) false]

/-- A socket of a session's, by what comes to it. -/
inductive Socket where
  /-- The session's socket, which its clients connect to. -/
  | clients
  /-- Its keyboard, to which each client that types connects as well. -/
  | keys
  /-- The socket its program's notifications come to. -/
  | notify

/-- Where a socket stands among those a session's daemon listens on (`listens`). -/
def Socket.place : Socket → Nat
  | .clients => 0
  | .keys => 1
  | .notify => 2

/-- The path of the socket `socket` among `endpoints`, what a session's daemon listens on, or `""`
when it lists none there: the paths `Paths` gives a session's sockets, so that its daemon opens
exactly what it lists. -/
def listenPath (endpoints : List Os.Listen.Endpoint) (socket : Socket) : String :=
  match endpoints[socket.place]? with
  | some (.unix path _) => path
  | _ => ""

end Linger.Session
