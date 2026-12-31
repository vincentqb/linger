module

public import Os.CoreSpec

public section

namespace Os.Boundary

@[extern "linger_ignore_sighup"]
private opaque ignoreSighup : IO Unit

@[extern "linger_disable_thp"]
private opaque disableThp : IO Int64

@[extern "linger_no_core"]
private opaque noCore : IO Unit

@[extern "linger_close"]
private opaque close (fd : UInt32) : IO Unit

@[extern "linger_set_nonblock"]
private opaque setNonblock (fd : UInt32) : IO Unit

@[extern "linger_tty_open_again"]
private opaque ttyOpenAgain (fd : UInt32) : IO Int64

@[extern "linger_read"]
private opaque read (fd : UInt32) (max : USize) : IO (Option ByteArray)

@[extern "linger_write"]
private opaque write (fd : UInt32) (bytes : @& ByteArray) (off : USize) : IO Int64

@[extern "linger_poll"]
private opaque poll (fds : @& Array UInt32) (events : @& Array UInt32) (timeoutMs : Int32) :
    IO (Array UInt32)

@[extern "linger_spawn_pty"]
private opaque spawnPty (cols rows : UInt32) (cwd : @& String) (prog : @& String)
    (args : @& Array String) (exact : Bool) (exactEnv : @& Array ByteArray)
    (dispositions mask descriptors hugePages : Bool) : IO (Except (UInt8 × String) UInt64)

@[extern "linger_spawn_piped"]
private opaque spawnPiped (prog : @& String) (args : @& Array String) (isolated piped : Bool) :
    IO (Except (UInt8 × String) (UInt64 × UInt64))

@[extern "linger_spawn_report"]
private opaque spawnReport (fd : UInt32) : IO (Option String)

@[extern "linger_pty_peer"]
private opaque ptyPeer (master : UInt32) : IO UInt32

@[extern "linger_winsize_get"]
private opaque winsizeGet (fd : UInt32) : IO UInt64

@[extern "linger_winsize_set"]
private opaque winsizeSet (fd cols rows : UInt32) : IO Unit

@[extern "linger_unix_listen"]
private opaque unixListen (path : @& String) : IO UInt32

@[extern "linger_unix_connect"]
private opaque unixConnect (path : @& String) (nonblocking : Bool) : IO (Except UInt8 UInt32)

@[extern "linger_socket_pair"]
private opaque socketPair : IO UInt64

@[extern "linger_shut_write"]
private opaque shutWrite (fd : UInt32) : IO Unit

@[extern "linger_accept"]
private opaque accept (fd : UInt32) : IO Int64

@[extern "linger_flock"]
private opaque flock (path : @& String) (mode : UInt32) : IO Int64

@[extern "linger_open_file"]
private opaque openFile (path : @& String) (mode : UInt32) (fresh : Bool) : IO UInt32

@[extern "linger_make_dir"]
private opaque makeDir (path : @& String) (mode : UInt32) : IO Bool

@[extern "linger_open_dir"]
private opaque openDir (path : @& String) (follow : Bool) :
    IO (Except (UInt8 × String) (UInt32 × UInt32 × UInt32))

@[extern "linger_list_dir"]
private opaque listDir (path : @& String) : IO (Except (UInt8 × String) (Array String))

@[extern "linger_fchmod"]
private opaque fchmod (fd mode : UInt32) : IO Unit

@[extern "linger_rename_new"]
private opaque renameNew (src dst : @& String) : IO Bool

@[extern "linger_set_times"]
private opaque setTimes (path : @& String) (now : Bool) (seconds : Int64) : IO Bool

@[extern "linger_names_held"]
private opaque namesHeld (fd : UInt32) (path : @& String) : IO Bool

@[extern "linger_fsync_path"]
private opaque fsyncPath (path : @& String) (directory : Bool) : IO Bool

@[extern "linger_kill"]
private opaque kill (pid sig : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) : IO Unit

@[extern "linger_alive"]
private opaque alive (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) : IO Bool

@[extern "linger_waitpid_nohang"]
private opaque waitpidNohang (pid : UInt32) (keep : Bool) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) :
    IO Int64

@[extern "linger_signal_pipe"]
private opaque signalPipe : IO UInt64

@[extern "linger_signal_read"]
private opaque signalRead (fd : UInt32) : IO ByteArray

@[extern "linger_environ"]
private opaque environ : IO (Array ByteArray)

@[extern "linger_close_on_exec"]
private opaque closeOnExec (fd : UInt32) (closes : Bool) : IO Unit

@[extern "linger_exec_image"]
private opaque execImage (prog : @& String) (args : @& Array String) : IO Unit

@[extern "linger_kill_group"]
private opaque killGroup (pgid sig : UInt32) (valid : 1 < pgid ∧ pgid ≤ 0x7FFFFFFF) : IO Bool

@[extern "linger_tcgetpgrp"]
private opaque tcgetpgrp (fd : UInt32) : IO Int64

@[extern "linger_tty_echo"]
private opaque ttyEcho (fd : UInt32) : IO Int64

@[extern "linger_term_get"]
private opaque termGet (fd : UInt32) : IO ByteArray

@[extern "linger_term_set"]
private opaque termSet (fd : UInt32) (settings : @& ByteArray) : IO Unit

@[extern "linger_thread_room"]
private opaque threadRoom : IO Bool

@[extern "linger_dgram_bind"]
private opaque dgramBind (path : @& String) : IO UInt32

@[extern "linger_dgram_send"]
private opaque dgramSend (path : @& String) (bytes : @& ByteArray) : IO Int64

@[extern "linger_read_link"]
private opaque readLink (path : @& String) : IO String

@[extern "linger_account_home"]
private opaque accountHome : IO ByteArray

@[extern "linger_machine"]
private opaque machine : IO String

@[extern "linger_sockets_of"]
private opaque socketsOf (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) : IO (Array String)

@[extern "linger_peer_pid"]
private opaque peerPid (fd : UInt32) : IO UInt32

@[extern "linger_pidfd_open"]
private opaque pidfdOpen (pid : UInt32) (valid : 0 < pid ∧ pid ≤ 0x7FFFFFFF) :
    IO (Except (UInt8 × String) UInt32)

@[extern "linger_pidfd_signal"]
private opaque pidfdSignal (pidfd sig : UInt32) : IO Bool

end Os.Boundary

namespace Os.Wait

@[expose, reducible]
def Lasts (after : Nat → Nat → Nat) : Prop := ∀ now ms, now + ms ≤ after now ms

end Os.Wait

namespace Os.Exec

@[expose, reducible]
def Keeps (exec : Nat → List Nat → List Nat → Nat × List Nat × List Nat) : Prop :=
  ∀ pid children kept, exec pid children kept = (pid, children, kept)

@[expose, reducible]
def Within (cap : Nat) (starts : List (List UInt8) → List (List UInt8) → Bool) : Prop :=
  ∀ argv envp, starts argv envp = true → ((argv ++ envp).map (·.length + 1)).sum ≤ cap

end Os.Exec

namespace Os.Env

@[expose, reducible]
def Lists (listed : List (List UInt8) → List (List UInt8)) : Prop :=
  ∀ envp, (∀ e ∈ envp, 0 ∉ e) → listed envp = envp

end Os.Env

namespace Os.Place

@[expose, reducible]
def NoReplace
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Prop :=
  ∀ rename names src dst,
    ((names dst).isSome → placed rename names src dst = none) ∧
      ∀ after,
        placed rename names src dst = some after →
          src ≠ dst ∧
            after dst = names src ∧
            after src = (if rename then none else names src) ∧
            ∀ other, other ≠ src → other ≠ dst → after other = names other

@[expose, reducible]
def Durable (afterCrash : Flushes → Option ByteArray → Option ByteArray → Option ByteArray) :
    Prop := ∀ old new, afterCrash ⟨true, true⟩ old new = new

end Os.Place

namespace Os.Dir

-- \cite{posix}
@[expose, reducible]
def Whole (listed : List String → Os.Found (List String)) : Prop :=
  ∀ held,
    (∀ names, listed held = .found names → ∀ name ∈ held, name ∈ names) ∧
      (listed held = .missing → held = [])

end Os.Dir

namespace Os.Lock

@[expose, reducible]
def Tells (reads : Bool → Bool) : Prop := ∀ named, reads named = named

end Os.Lock

namespace Os.Signal

@[expose, reducible]
def Group (member reaches : Nat → Nat → Bool) : Prop :=
  ∀ pgid pid, member pgid pid = true → reaches pgid pid = true

@[expose, reducible]
def Piped (reads : List UInt8 → List UInt8 → List (List UInt8)) : Prop :=
  ∀ held came,
    (∀ b ∈ held ++ came, b ∈ kinds) →
      (∀ r ∈ reads held came, r.Nodup) ∧
        (∀ r ∈ reads held came, ∀ b ∈ r, b ∈ held ∨ b ∈ came) ∧
        (∀ b ∈ came, ∃ r ∈ reads held came, b ∈ r) ∧
        (came ≠ [] → ∀ b ∈ held, ∃ r ∈ reads held came, b ∈ r)

end Os.Signal

namespace Os.Dgram

@[expose, reducible]
def Whole (received : Nat → List (List UInt8) → List (List UInt8)) : Prop :=
  ∀ cap sent, (∀ d ∈ sent, d.length ≤ cap) → received cap sent = sent

end Os.Dgram

namespace Os.Channel

@[expose, reducible]
def Kept (read : List UInt8 → List UInt8) : Prop := ∀ written, read written = written

end Os.Channel

namespace Os.Listen

@[expose, reducible]
def Reports (reported held : Nat → List Endpoint) : Prop := ∀ pid e, e ∈ reported pid ↔ e ∈ held pid

end Os.Listen
