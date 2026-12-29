module

public import Linger.Target.WorldSpec
import Linger.Target.CoreCode.Remote
import Os.WorldCode
import Os.WorldCode.Checks.Guard
meta import SoftwareChallenge.Attributes -- shake: keep

namespace Linger.Target.Checks

public def shells : List String :=
  ["sh", "bash", "zsh", "fish", "dash", "ksh", "mksh", "yash", "posh", "tcsh", "csh"]

public def hostile (_ : Unit) : List (List UInt8) :=
  [(List.range 256).map UInt8.ofNat, ((List.range 256).map UInt8.ofNat).reverse, [0], [10, 13, 10],
    [27, 91, 50, 74], [195, 40, 255, 254],
    (List.range 300000).map fun i => UInt8.ofNat (i * 7 % 251),
    ("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}\n" ++
        "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\"}\n").toUTF8.toList]

public def echoLinger : String :=
  "#!/bin/sh\nprintf '%s\\000' \"$@\" > \"$LINGER_ARGV\"\n" ++
    "if [ \"$#\" -eq 1 ] && [ \"$1\" = serve ]; then exec cat; fi\nexit 99\n"

public def through (dir bin : System.FilePath) (argv : List String) (bytes : List UInt8) :
    IO (ByteArray × List String) := do
  let argvFile := dir / "argv"
  if ← argvFile.pathExists then
    IO.FS.removeFile argvFile
  let some program := argv.head? | throw (IO.userError "a command names a program")
  let path := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  let ran ←
    Os.Checks.run s!"{reprStr argv}, given {bytes.length} bytes, to carry them and end"
        { cmd := program, args := argv.tail.toArray, cwd := some dir,
          env :=
            #[("PATH", some s!"{bin}:{path}"), ("HOME", some dir.toString),
              ("XDG_CONFIG_HOME", some dir.toString),
              ("XDG_DATA_HOME", some (dir / "data").toString),
              ("XDG_CACHE_HOME", some (dir / "cache").toString),
              ("XDG_STATE_HOME", some (dir / "state").toString), ("ZDOTDIR", some dir.toString),
              ("ENV", none), ("BASH_ENV", none), ("HISTFILE", none),
              ("LINGER_ARGV", some argvFile.toString)] }
        (ByteArray.mk bytes.toArray)
  let wrote := ran.stdout
  let given ←
    if ← argvFile.pathExists then
      pure (((← IO.FS.readFile argvFile).splitOn "\x00").dropLast)
    else
      pure []
  return (wrote, given)

def carries (transport : Linger.Target.Remote.Transport) : IO Unit := do
  IO.FS.withTempDir fun dir => do
      let bin := dir / "bin"
      IO.FS.createDirAll bin
      IO.FS.writeFile (bin / "linger") echoLinger
      Os.Shell.chmod (bin / "linger").toString 0o755
      for bytes in hostile () do
        let (wrote, given) ← through dir bin (Linger.Target.Remote.argv transport) bytes
        unless given == ["serve"] do
          throw (IO.userError s!"{transport.command} ran linger with {repr given}")
        unless wrote.toList == bytes do
          throw
              (IO.userError
                s!"{transport.command} carried {bytes.length} bytes as {wrote.size} other bytes")

@[tests Remote.Transport.Delivers]
public def checkEnvDelivers : IO Unit := carries { command := ["env"] }

@[tests Remote.Transport.Delivers]
public def checkSshDelivers : IO Unit :=
  carries { command := ["sh", "-c", "exec sh -c \"$*\"", "ssh"] }

end Linger.Target.Checks
