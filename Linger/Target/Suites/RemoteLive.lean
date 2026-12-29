module

import Verify.Harness
import Linger.Target.Suites.Remote

public section

namespace Linger.Target.Suites.RemoteLive

open Verify.Harness

def stripCsi (s : String) : String :=
  let rec go (cs : List Char) (acc : List Char) : List Char :=
    match cs with
    | [] => acc.reverse
    | '\x1b' :: '[' :: rest => go (rest.dropWhile (fun c => !(c ≥ '@' && c ≤ '~'))).tail acc
    | c :: rest => go rest (c :: acc)
  termination_by cs.length
  decreasing_by
    · have := (List.dropWhile_sublist (l := rest) (fun c => !(c ≥ '@' && c ≤ '~'))).length_le
      simp only [List.length_cons, List.length_tail]
      omega
    · simp_wf
  String.ofList (go s.toList [])

def run : IO UInt32 := do
  let real ← IO.getEnv "LINGER_REMOTE"
  Env.suite "live" fun e => do
      let home := s!"{e.dir}/home"
      IO.FS.createDirAll s!"{home}/.config/linger"
      let remotes := s!"{home}/.config/linger/remotes"
      let far : Env := { e with dir := s!"{e.dir}/far" }
      let host := real.getD "far"
      let mut env : Array (String × Option String) :=
        #[("SSH_AUTH_SOCK", none), ("HOME", some home)]
      match real with
      | some name =>
        IO.FS.writeFile remotes s!"{name}\n"
      | none =>
        let bin := s!"{e.dir}/bin"
        IO.FS.createDirAll bin
        IO.FS.createDirAll far.dir
        writeProgram s!"{bin}/ssh" "#!/bin/sh\nexit 255\n"
        writeProgram s!"{e.dir}/transport"
            (Linger.Target.Suites.Remote.fakeTransport e.bin s!"{e.dir}/transport.log" far.dir)
        IO.FS.writeFile remotes s!"far {e.dir}/transport\n"
        env := env.push ("PATH", some s!"{bin}:{(← IO.getEnv "PATH").getD "/usr/bin:/bin"}")
        for name in ["alpha", "beta"] do
          discard <| far.cli #["start", name, "/bin/sh"]
      let ptyEnv := env.map fun (key, value) => s!"{key}={value.getD ""}"
      try
        IO.println s!"driving the overview and a remote attach against {host}"
        let (_, out, _) ← e.cliEnv env #["ls", "-r"]
        expect (has out s!"alpha@{host}") s!"remote alpha@{host} listed through its transport"
        expect (has out s!"beta@{host}") s!"remote beta@{host} listed through its transport"
        let c ← e.spawnEnv ptyEnv #["attach", s!"alpha@{host}"] 110 30
        let _ ← c.awaitFrame s!"the attach to alpha@{host} to draw its first frame"
        c.type "echo REMOTE-HOST-$((40+2))\r"
        let seen ← IO.mkRef ByteArray.empty
        let reached ←
          c.awaitText seen
              (fun out => has (stripCsi (String.fromUTF8? out |>.getD "")) "REMOTE-HOST-42")
              (what := s!"the shell of alpha@{host} to print REMOTE-HOST-42")
        expect reached "attach name@host dropped into the far session's shell"
        c.detach
        let _ ← c.awaitExit "the remote attach to end on its detach"
        c.bye (sendDetach := false)
        let (_, listing, _) ← e.cliEnv env #["ls", "--porcelain", "-r"]
        let row := (listingRecords listing).find? (·.lookup "name" == some s!"alpha@{host}")
        expect (row.isSome && (row.bind (·.lookup "state")) != some "resumable")
            "remote session survived detach (still listed live, from its linger's porcelain)"
      finally
        if real.isNone then
          far.killAll #["alpha", "beta"]

end Linger.Target.Suites.RemoteLive
