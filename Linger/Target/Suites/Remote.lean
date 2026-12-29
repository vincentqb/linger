module

public import Verify.Harness
public import Linger.App.CoreSpec
import Linger.App.WorldCode
import Os.WorldCode.Command
import Linger.Target.CoreCode.Remote
import Linger.Session.WorldCode.Client
import Linger.Session.CoreCode.Checkpoint
import Linger.App.CoreCode.Api
import Linger.App.CoreCode.Cli
import Linger.App.CoreCode.Client
import Linger.App.CoreCode.RemoteClient
import Linger.App.CoreCode.Serve
import Linger.App.Suites.Serve
import Linger.Os.CoreCode.Answer
import Linger.Session.CoreCode.Build
import Linger.Session.Suites.Resume

import Terminal.CoreCode.Render
import Terminal.CoreCode.Vt

public section

/-! Remote hosts through `serve`. Every command on `name@host` runs `linger serve` on the host
through its transport and calls its request's method there, and `ls -r` lists each host through
its `serve`. The far linger is this checkout's binary under a state directory of its own: the
remotes file names a script that stands for a transport such as `docker exec`, and a fake `ssh` on
`PATH` hands its command line to `/bin/sh`, as sshd hands it to a login shell, where `linger` is
the far linger. A host whose linger does not speak `serve`, one whose `serve` sends hostile
records and one that cannot be reached are scripts too, and every check runs under a `HOME` of
the suite's own. A check that reads a host's answer from a listing holds the listing, through that
host's transport, until the host has answered (`holdLines`, `heldListing`), so that the listing's
deadline cannot pass first however slowly a loaded host starts the far linger or a shell. -/

namespace Linger.Target.Suites.Remote

open Verify.Harness

private def devHost : String := "dev-a"

private def deadHost : String := "dead"

private def evilHost : String := "evil"

private def spelledHost : String := "spelled"

private def priorHost : String := "prior"

private def userHost : String := s!"me@{devHost}"

private def goodName : String := "remote-work"

private def hostileName : String := "../../etc/passwd\x01"

/-- What linger runs after a host's command: `linger serve`, and nothing else. -/
private def served : List String := ["linger", "serve"]

/-- What linger says of the host `host`, whose linger is none it speaks with, as it refuses it
(`Serve.Remote.refusal`). -/
private def refused (host : String) : String := s!"linger: {Linger.App.Serve.Remote.refusal host}"

/-- What the down host's transport writes on standard error before it exits 3, as ssh says a host
refused it. -/
private def downSays : String := "connect to host down port 22: Connection refused"

private def dupMsg : String :=
  match Linger.Target.Remote.checkHosts [devHost, devHost] with
  | .error m => m
  | .ok _ => "checkHosts accepted a duplicate host"

/-- A shell condition that holds while the parent of the process `child` names is the one `parent`
names (`procWords`): what a transport asks before it signals its listing, its parent, by the pid
`$PPID` read as it started. The suite reaps the listing, its child, only once the listing has ended,
so a transport that a reap has left an orphan sees another parent and signals nothing; what remains
is the moment between the look and the signal, in which the listing could end, be reaped and leave
its pid to another process. -/
private def parentIs (child parent : String) : String :=
  s!"[ \"{procWords child "PPid" "ppid"}\" = {parent} ]"

/-- The lines that hold a listing in each of the suite's transports, which stands for the host
`$host` and answers as it with the words left in `$@` (`answer`). A check that reads a host's
answer from a listing holds it (`heldListing`): `REMOTE_TEST_HOLD` names the hold's directory,
where each transport writes its pid to `HOST.started` as it starts, and `REMOTE_TEST_HOLDER` the
host whose transport holds the listing, its holder. The holder reads its whole input, the request
its listing writes whole and then closes (`Command.startFeeding`); waits, under the hang guard,
until each host `REMOTE_TEST_AFTER` names has started, so that the hold keeps no host of the
listing after it from starting; writes its pid to `holder.pid`; and stops its parent, the listing,
while it is still its parent (`parentIs`), which set its deadline before it started the
transport, so that the deadline cannot retire the host before it answers, however long a loaded
host takes to start the far linger, or a shell, which can be longer than the deadline
(`Linger.App.Api.remoteQueryTimeoutMs`). It then answers as the host, the request its input, and
writes the host's status to `answered` once the host has ended; the suite continues the listing.
Only a listing the suite holds has a hold, so a command or an attach through the same transport,
which converses with the host, runs as it would unheld. -/
private def holdLines : String :=
  "if [ -n \"$REMOTE_TEST_HOLD\" ]; then\n" ++
    "  printf '%s' \"$$\" > \"$REMOTE_TEST_HOLD/$host.started.tmp\"\n" ++
    "  mv \"$REMOTE_TEST_HOLD/$host.started.tmp\" \"$REMOTE_TEST_HOLD/$host.started\"\n" ++
    "  if [ \"$host\" = \"$REMOTE_TEST_HOLDER\" ]; then\n" ++
    "    cat > \"$REMOTE_TEST_HOLD/request\"\n" ++
    "    for other in $REMOTE_TEST_AFTER; do\n" ++
    s!"      tries={hangMs / 50}\n" ++
    "      until [ -e \"$REMOTE_TEST_HOLD/$other.started\" ] || [ \"$tries\" -eq 0 ]; do\n" ++
    "        sleep 0.05\n" ++
    "        tries=$((tries - 1))\n" ++
    "      done\n" ++
    "    done\n" ++
    "    printf '%s' \"$$\" > \"$REMOTE_TEST_HOLD/holder.pid\"\n" ++
    s!"    {parentIs "$$" "\"$PPID\""} && kill -s STOP \"$PPID\"\n" ++
    "    (answer \"$@\") < \"$REMOTE_TEST_HOLD/request\"\n" ++
    "    code=$?\n" ++
    "    printf '%s' \"$code\" > \"$REMOTE_TEST_HOLD/answered\"\n" ++
    "    exit \"$code\"\n" ++
    "  fi\n" ++
    "fi\n"

/-- A transport of the suite to the host `host`: it writes the words it is given to `log`, when
there is one, holds its listing when a hold names it (`holdLines`), and answers as `body`, shell
lines run with those words. -/
private def transportFor (host body : String) (log : Option String := none) : String :=
  "#!/bin/sh\n" ++ (log.map fun log => s!"printf '%s\\000' \"$@\" > {shellQuote log}\n").getD "" ++
    s!"host={host}\n" ++
    "answer() {\n" ++
    body ++
    "}\n" ++
    holdLines ++
    "answer \"$@\"\n"

/-- A fake ssh: it writes its words to `log`, then hands the command line after the host to
`/bin/sh`, as sshd hands it to the login shell of the account; the dead host answers nothing and
exits 255, the evil host's `serve` is `evil`'s lines and the spelled host's `spelled`'s, whatever it
is asked, and the prior host's `prior`'s, keeping what it is written in `priorInput`. A listing the
suite holds, it holds for the host the hold names (`holdLines`). -/
private def fakeSsh (log evil spelled prior priorInput : String) : String :=
  "#!/bin/sh\n" ++ s!"printf '%s\\000' \"$@\" > {shellQuote log}\n" ++ "while [ $# -gt 0 ]; do\n" ++
    "  case \"$1\" in\n" ++
    "    -o) shift 2 ;;\n" ++
    "    -t|-T) shift ;;\n" ++
    "    --) shift; break ;;\n" ++
    "    *) break ;;\n" ++
    "  esac\n" ++
    "done\n" ++
    "host=\"$1\"; shift\n" ++
    "answer() {\n" ++
    s!"  if [ \"$host\" = \"{deadHost}\" ]; then\n" ++
    "    printf '\\033]2;remote-lost\\007\\033]2;partial'\n" ++
    "    exit 255\n" ++
    "  fi\n" ++
    s!"  if [ \"$host\" = \"{evilHost}\" ]; then exec cat {shellQuote evil}; fi\n" ++
    s!"  if [ \"$host\" = \"{spelledHost}\" ]; then exec cat {shellQuote spelled}; fi\n" ++
    s!"  if [ \"$host\" = \"{priorHost}\" ]; then\n" ++
    s!"    cat {shellQuote prior}; cat > {shellQuote priorInput}; exit 0\n" ++
    "  fi\n" ++
    "  exec /bin/sh -c \"$*\"\n" ++
    "}\n" ++
    holdLines ++
    "answer \"$@\"\n"

/-- The `linger` a fake ssh's shell finds: this checkout's binary under the far state directory. -/
private def farLinger (bin far : String) : String :=
  s!"#!/bin/sh\nLINGER_DIR={shellQuote far} exec {shellQuote bin} \"$@\"\n"

/-- A JSON-RPC result, with this id, as the line a host's `serve` writes: canonical JSON. -/
private def resultLine (id : Int) (result : Json) : String :=
  Json.render (.obj [("jsonrpc", .str "2.0"), ("id", .int id), ("result", result)]) ++ "\n"

/-- The `initialize` result a host's `serve` of the build `build` writes: exactly `serve`'s
welcome. -/
private def welcomeAt (build : Nat) : String :=
  ExactJSON.Value.render
      (.tableOf
        [("id", .integer 1), ("jsonrpc", .string "2.0"),
          ("result", Linger.App.Serve.welcome "1" "0.1.0" build)]) ++
    "\n"

/-- The `initialize` result a host's `serve` of this build writes (`welcomeAt`). -/
private def welcomeLine : String := welcomeAt Linger.Session.Build.number

/-- A `sessions/list` result of these records, as a host's `serve` writes it. -/
private def listLine (records : List (List (String × String))) : String :=
  resultLine 2
    (.obj
      [("answer", .str "done"), ("code", .int 0),
        ("records", .arr (records.map fun record => .obj (record.map fun (k, v) => (k, .str v))))])

/-- A host's `serve` that answers the handshake and then lists a session whose command holds an
escape sequence and a session whose name holds a path and a control character. -/
private def evilLines : String :=
  welcomeLine ++
    listLine
      [[("name", goodName), ("state", "live"), ("clients", "1"), ("cmd", "vim\x1b[31mINJECT")],
        [("name", "../../etc/passwd\x01"), ("state", "resumable")]]

mutual
/-- JSON text as a writer other than ExactJSON may spell it, which is no canonical text: a space
after each colon and comma, and an object's members in reverse order. -/
private def spelled : ExactJSON.Value → String
  | .array ⟨items⟩ => "[" ++ ", ".intercalate (spelledItems items) ++ "]"
  | .table members => "{" ++ ", ".intercalate (spelledMembers members).reverse ++ "}"
  | value => ExactJSON.Value.render value
/-- Each item spelled so. -/
private def spelledItems : List ExactJSON.Value → List String
  | [] => []
  | item :: rest => spelled item :: spelledItems rest
/-- Each member spelled so, its key, a colon and a space, then its value. -/
private def spelledMembers {lo : Option String} : ExactJSON.Members lo → List String
  | .nil => []
  | .cons key _ item rest =>
    (ExactJSON.Value.render (.string key) ++ ": " ++ spelled item) :: spelledMembers rest
end

/-- What a host's `serve` that spells its JSON otherwise writes: the welcome of this build, then a
listing of one live session, each line JSON that is no canonical text. -/
private def spelledLines : String :=
  spelled
      (.tableOf
        [("id", .integer 1), ("jsonrpc", .string "2.0"),
          ("result", Linger.App.Serve.welcome "1" "0.1.0" Linger.Session.Build.number)]) ++
    "\n" ++
    spelled
      (Json.obj
          [("jsonrpc", .str "2.0"), ("id", .int 2),
            ("result",
              .obj
                [("answer", .str "done"), ("code", .int 0),
                  ("records",
                    .arr [.obj [("name", .str goodName), ("state", .str "live")]])])]).value ++
    "\n"

/-- What the `serve` of a host of the build before `Serve.Remote.floor` writes, whatever it is
asked: its welcome, and the answer `done` of the call, request 2, showing no record. -/
private def priorLines : String := welcomeAt (Linger.App.Serve.Remote.floor - 1) ++ listLine []

/-- A transport for the checks: a script that writes the words it is given to `log`, then runs
them, `linger` first, as this checkout's `linger` under `state`, the state directory of a far
machine's linger, once it has run `first`, shell lines that may answer for it with those words
(`answer`). Words that do not start with `linger` are no command linger sends. -/
def fakeTransport (linger log state : String) (first : String := "") : String :=
  "#!/bin/sh\n" ++ s!"printf '%s\\000' \"$@\" > {shellQuote log}\n" ++ "answer() {\n" ++
    "  [ \"$1\" = linger ] || exit 99\n" ++
    "  shift\n" ++
    s!"  LINGER_DIR={shellQuote state} exec {shellQuote linger} \"$@\"\n" ++
    "}\n" ++
    first ++
    "answer \"$@\"\n"

/-- A transport to a host whose linger is from before `serve`, `old`: it writes the words it is
given to `log`, and its linger answers `serve` as a command line it does not take, with usage,
exit 2. -/
private def olderLinger (log : String) : String :=
  transportFor "old" ("  echo 'usage: linger <command>' >&2\n" ++ "  exit 2\n") (some log)

/-- One field of the record a porcelain listing names `name`. -/
private def rowField (listing : String) (name field : String) : Option String :=
  ((listingRecords listing).find? (·.lookup "name" == some name)).bind (·.lookup field)

/-- Whether every record of a porcelain listing names a session: none stands for a host. -/
private def sessionsOnly (listing : String) : Bool :=
  (listingRecords listing).all fun record => (record.lookup "name").isSome

/-- What `ls -r` says of a host that gave no answer it reads, as linger says it, after the lines the
host's transport wrote on standard error (`Serve.Remote.unheard`). -/
private def unheard (host : String) : String :=
  s!"linger: {(Linger.App.Serve.noAnswer host).message}"

/-- NUL framing preserves empty arguments, embedded spaces and newlines. -/
def readArgs (path : System.FilePath) : IO (List String) := do
  if ← path.pathExists then
    let text ← IO.FS.readFile path
    return if text.isEmpty then [] else (text.splitOn "\x00").dropLast
  return []

/-- A descendant keeps the SSH pipes open until its owner terminates the group. It outlives
every hang guard a discovery check waits under (`outlastMs`), so a command or stop that waited
for the pipes to close would trip that guard however fast the host. -/
def discoveryLeaf (root host : String) : IO UInt32 := do
  IO.FS.writeFile s!"{root}/{host}.leaf.tmp" (toString (← Os.Shell.getpid))
  IO.FS.rename s!"{root}/{host}.leaf.tmp" s!"{root}/{host}.leaf"
  IO.sleep outlastMs.toUInt32
  return 0

/-- What a host's `serve` writes for `ls -r` when it lists one session, `name`, running `cmd`: its
`initialize` result, then its `sessions/list` result, one JSON-RPC message a line. -/
def servedRows (name cmd : String) : String :=
  welcomeLine ++ listLine [[("name", name), ("state", "live"), ("cmd", cmd)]]

/-- Whether `host`'s fake ssh has ended, by itself or killed: it took the lock of `host.lock`
before it wrote `host.started`, and the kernel lets a lock go when its holder ends. -/
def discoveryEnded (root host : String) : IO Bool := do
  unless ← System.FilePath.pathExists s!"{root}/{host}.started" do
    return false
  lockFree s!"{root}/{host}.lock"

/-- Re-entered through a minimal fake SSH executable. Each host holds its lock while it lives
(`discoveryEnded`) and writes that it started, and whether the quick host had answered by then.
A host that answers says so before it ends (`host.done`), and the quick host answers at once.
The first host waits for the second to end and for a local info request, so the two complete in
reverse order and only overlapping queries let it answer. The held host answers once the suite
has stopped the listing. Stalled hosts emit plausible rows but never complete before their group
is cancelled. Each answers as a host's `serve` does; a wait gives up at the hang guard, which the
listing's deadline precedes. -/
def discoverySsh (root : String) (args : List String) : IO UInt32 := do
  let some host := ((args.dropWhile (· != "--")).drop 1).head? | return 2
  -- held until this process ends, when the kernel lets it go
  if (← holdLock 0o600 s!"{root}/{host}.lock") < 0 then
    return 1
  let quickDone ← System.FilePath.pathExists s!"{root}/quick.done"
  IO.FS.writeFile s!"{root}/{host}.started" (if quickDone then "after quick" else "")
  if host.startsWith "stall-" then
    let child ←
      IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["--discovery-leaf", root, host] }
    IO.print (servedRows host "stalled")
    (← IO.getStdout).flush
    return ← child.wait
  if host == "first" then
    let ready ←
      waitFor hangMs do
          return (← discoveryEnded root "second") &&
              (← System.FilePath.pathExists s!"{root}/local.request")
    unless ready do
      return 1
  if host == "held" then
    unless ← waitFor hangMs (System.FilePath.pathExists s!"{root}/listing.stopped") do
      return 1
  IO.print (servedRows goodName host)
  (← IO.getStdout).flush
  IO.FS.writeFile s!"{root}/{host}.done" ""
  return 0

/-- The local peer answers only after remote discovery has started. -/
def discoveryInfo (root : String) : IO UInt32 := do
  let listener ← Os.Shell.unixListen s!"{root}/state/local.sock"
  Os.Shell.setNonblock listener
  try
    IO.FS.writeFile s!"{root}/local.ready" ""
    let some fd ← acceptWithin listener hangMs | return 1
    try
      let ready ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] hangMs.toInt32
      if ready[0]! == 0 then
        return 1
      discard <| Os.Shell.read fd 4096
      IO.FS.writeFile s!"{root}/local.request" ""
      unless ← waitFor hangMs (System.FilePath.pathExists s!"{root}/first.started") do
        return 1
      Linger.Session.Shell.Client.sendMsg fd (.infoReply "cmd\tlocal-concurrent\n".toUTF8.toList)
      Linger.Session.Shell.Client.sendMsg fd .done
      return 0
    finally
      Os.Shell.close fd
  finally
    Os.Shell.close listener

/-- A discovery check's directory, `slug`, the HOME of its listing, whose remotes file names
`hosts`, each reached through ssh, and the fake ssh its listing finds first on the `PATH` this
gives: a transport that runs `first root`, shell lines before anything else, which may end it, and
then becomes this suite as the host (`discoverySsh`). -/
private def discoverySetup (e : Env) (slug : String) (hosts : List String)
    (first : String → String := fun _ => "") : IO (Env × String × String) := do
  let root := s!"{e.dir}/{slug}"
  let state := { e with dir := s!"{root}/state" }
  let bin := s!"{root}/bin"
  makeClosed state.dir
  IO.FS.createDirAll bin
  IO.FS.createDirAll s!"{root}/.config/linger"
  IO.FS.writeFile s!"{root}/.config/linger/remotes" (String.intercalate "\n" hosts ++ "\n")
  let self ← IO.appPath
  writeProgram s!"{bin}/ssh"
      s!"#!/bin/sh\n{first root}exec {shellQuote self.toString} --discovery-ssh {shellQuote root} \
        \"$@\"\n"
  return (state, root, s!"{bin}:{(← IO.getEnv "PATH").getD "/usr/bin:/bin"}")

/-- The first lines of a transport that holds its listing (`discoverySetup`): it writes its pid to
`transport.pid`, which its host keeps, and stops its parent, the listing that started it, while it
is still its parent (`parentIs`), before its host runs at all. The listing set its deadline before
it started the transport, so the deadline cannot retire the host before the host has done what a
check waits for, however long a loaded host takes to start this suite's binary, which can be
longer than the deadline (`Linger.App.Api.remoteQueryTimeoutMs`); the check continues the
listing. -/
private def holdsListing (root : String) : String :=
  s!"printf '%s' \"$$\" > {shellQuote s!"{root}/transport.pid"}\n" ++
    s!"{parentIs "$$" "\"$PPID\""} && kill -s STOP \"$PPID\"\n"

/-- The lines of a transport whose host stalls and signals its listing without this suite's binary
(`discoverySetup`), which they end: it starts its descendant, a shell that holds the transport's
pipes as `discoveryLeaf` does, and waits for it. Once it runs, the descendant writes its pid to
`host.leaf`, sends SIGTERM to the listing, the transport's parent, while it is still that, its own
parent's parent (`parentIs`), writes `host.signalled`, and becomes a sleep that outlasts every hang
guard (`outlastMs`). It does so within moments of the listing starting the transport, so the
signal comes while the listing waits for its host, before its deadline, however slowly a loaded
host starts this suite's binary or the suite looks. -/
private def signallingHost (host root : String) : String :=
  "sh -c 'printf \"%s\" \"$$\" > \"$1.tmp\" && mv \"$1.tmp\" \"$1\" && " ++
    s!"{parentIs "\"$PPID\"" "\"$2\""} && kill -s TERM \"$2\" && " ++
    s!": > \"$3\"; exec sleep {outlastMs / 1000}' sh {shellQuote s!"{root}/{host}.leaf"} " ++
    s!"\"$PPID\" {shellQuote s!"{root}/{host}.signalled"} &\nwait\nexit 0\n"

/-- A terminated descendant may briefly await the system reaper. -/
private def discoveryGone (root host : String) : IO Bool := do
  let path := s!"{root}/{host}.leaf"
  unless ← System.FilePath.pathExists path do
    return false
  let pid := (← IO.FS.readFile path).toNat?.getD 0
  return pid > 0 && !(← Os.Shell.alive (UInt32.ofNat pid))

/-- Whether `host`'s descendant, when it started one, is gone. -/
private def leafGone (root host : String) : IO Bool := do
  return !(← System.FilePath.pathExists s!"{root}/{host}.leaf") || (← discoveryGone root host)

/-- Whether `host`'s fake ssh started its descendant, which then held the host's pipes until its
group was retired: a descendant starts in that group and writes its file only once it runs. -/
private def leafStarted (root host : String) : IO Bool :=
  System.FilePath.pathExists s!"{root}/{host}.leaf"

/-- What a check of descendants a listing retires says of the path it reached: a stalled host
starts its descendant only if its fake ssh runs before the listing's deadline retires it, which
a loaded host can prevent, so the check asserts what became of the descendants that started and
says how many did, never that one did. -/
private def startedNote (started : Nat) : String :=
  if started == 0 then "none started before the deadline" else s!"{started} started"

/-- How many listings a check ran to reach its scenario, said when more than one or when none
reached it (`reached`): each listing that did not found its deadline before its host's transport
could hold or signal it, as a loaded host can make it. -/
private def runsNote (runs : Nat) (reached : Bool) : String :=
  if !reached then s!"{runs} listings, the deadline coming first in each"
  else if runs ≤ 1 then "" else s!"{runs} listings, the deadline coming first in {runs - 1}"

/-- Retire fixture descendants even when intentionally breaking group cleanup, each through a pin
(`Os.Shell.withPin`) once judged the fixture's own: its environment sets the home of the listing
it descends from, `root`, which a transport and its descendants inherit (`ownIn`). -/
private def cleanupDiscovery (root : String) : IO Unit := do
  for entry in ← (System.FilePath.mk root).readDir do
    if entry.fileName.endsWith ".leaf" then
      let host := (entry.fileName.dropEnd 5).toString
      unless ← discoveryGone root host do
        if let some pid := (← IO.FS.readFile entry.path).toNat? then
          try
            let leaf := UInt32.ofNat pid
            discard <| Os.Shell.withPin leaf (ownIn [root] leaf) (·.signal 15)
          catch _ =>
            pure ()

/-- The names a porcelain listing gives, in its order. -/
private def listedNames (output : String) : List String :=
  ((records output).filter (·.1 == "name")).map (·.2)

/-- What a watch of one discovery run saw, in ms after the suite spawned the listing. -/
structure Seen where
  /-- The listing's exit status; none when it outlived its deadline and the hang guard. -/
  code : Option UInt32
  /-- When the watch saw the listing end, or gave up. -/
  took : Nat
  /-- When the watch first saw each host's fake ssh started. -/
  started : List (String × Nat)
  /-- When the watch first saw each host's fake ssh ended (`discoveryEnded`), each time taken
  after the look that saw it, so that the host had ended by then. -/
  ended : List (String × Nat)

/-- Whether `host` ended before the listing's deadline could have passed, by itself: the listing
sets its deadline after the suite spawned it, so a host seen ended within
`remoteQueryTimeoutMs` of the spawn ended before that deadline, and nothing but the deadline
retires a host. Such a host's answer is one the listing reads, however late it looks. -/
def Seen.inTime (s : Seen) (host : String) : Bool :=
  (s.ended.lookup host).any (· < Linger.App.Api.remoteQueryTimeoutMs)

/-- Watch `child`, a listing spawned at `spawned`, until it ends, under its deadline and the hang
guard: which of `hosts` started and ended, and when. -/
def watchDiscovery {cfg : IO.Process.StdioConfig} (root : String) (child : IO.Process.Child cfg)
    (spawned : Nat) (hosts : List String) : IO Seen := do
  let code ← IO.mkRef none
  let started ← IO.mkRef ([] : List (String × Nat))
  let ended ← IO.mkRef ([] : List (String × Nat))
  let elapsed : IO Nat := return (← Os.Shell.monotonicMs) - spawned
  let ceiling := Linger.App.Api.remoteQueryTimeoutMs + hangMs
  discard <|
      await "the listing to end"
        (do
          code.set (← child.tryWait)
          for host in hosts do
            if
                ((← started.get).lookup host).isNone &&
                  (← System.FilePath.pathExists s!"{root}/{host}.started") then
              let seenAt ← elapsed
              started.modify (· ++ [(host, seenAt)])
            if ((← ended.get).lookup host).isNone && (← discoveryEnded root host) then
              let seenAt ← elapsed
              ended.modify (· ++ [(host, seenAt)])
          return (← code.get).isSome)
        ceiling
  return { code := ← code.get, took := ← elapsed, started := ← started.get, ended := ← ended.get }

/-- The stalled hosts: one more than the job limit. -/
def stalledHosts : List String :=
  (List.range (Linger.App.Api.remoteQueryLimit + 1)).map (s!"stall-{·}")

/-- What one `ls -r` over the quick host and the stalled ones, which its remotes file names, showed
(`deadlineRun`). -/
structure DeadlineRun where
  /-- What its watch saw. -/
  seen : Seen
  /-- The names its porcelain listing gave. -/
  names : List String
  /-- Whether the host after the first `remoteQueryLimit` started before the quick host had
  answered, while every slot was taken. -/
  early : Bool
  /-- Whether every descendant a stalled host started was gone once the listing ended; false when
  it never did. -/
  retired : Bool
  /-- How many stalled hosts started a descendant before the deadline retired them. -/
  held : Nat

/-- One `ls -r` over the quick host and `remoteQueryLimit + 1` stalled ones, which hold their slots
until the deadline: the quick host's slot goes to the next host, and the last host gets none. -/
def deadlineRun (e : Env) : IO DeadlineRun := do
  let hosts := "quick" :: stalledHosts
  let (state, root, path) ← discoverySetup e "deadline" hosts
  let spawned ← Os.Shell.monotonicMs
  let command ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["ls", "-r", "--porcelain"],
            env := state.procEnv ++ #[("PATH", some path), ("HOME", some root)], stdout := .piped,
            stderr := .null }
  try
    -- the stalled hosts' descendants outlive the hang guard, so a listing that waited for their
    -- pipes would trip it
    let seen ← watchDiscovery root command spawned hosts
    if seen.code.isNone then
      cleanupDiscovery root
      reapOrKill command 0
    let output ← command.stdout.readToEnd
    let waiting := s!"{root}/{stalledHosts[Linger.App.Api.remoteQueryLimit - 1]!}.started"
    let early ←
      do
        if ← System.FilePath.pathExists waiting then
          pure ((← IO.FS.readFile waiting) != "after quick")
        else
          pure false
    -- a listing that never ended retired nothing: the cleanup above ended the descendants
    let retired ←
      if seen.code.isNone then
        pure false
      else
        await "every descendant of a stalled host to be gone" (stalledHosts.allM (leafGone root))
    let held := (← stalledHosts.filterM (leafStarted root)).length
    return { seen, names := listedNames output, early, retired, held }
  finally
    cleanupDiscovery root

/-- What `ls -r` exits with in `deadlineRun`, whose stalled hosts list nothing before the deadline
retires them: the code of the answer to what the listing finds of a quick host that listed and of
those (`Serve.Remote.listing`), `refused`. The remote suite's check of the run and the perf suite's
expect it. -/
def deadlineCode : UInt32 :=
  (Linger.App.Serve.remote.listing (("quick", some []) :: stalledHosts.map (·, none))).2.answer.code

/-- What one `ls -r` of the hosts `first` and `second` showed while a local session's daemon answered its info only
once the first host had started, and the first host answered only once the second had ended and
the local request had come (`barrierRun`). -/
structure BarrierRun where
  /-- What its watch saw. -/
  seen : Seen
  /-- The names its porcelain listing gave. -/
  names : List String
  /-- Whether the local session's row carries what its daemon answered. -/
  answered : Bool

/-- One `ls -r` of the hosts `first` and `second` beside a local session whose daemon answers only once the first host
has started, while the first host answers only once the second has ended and the local request
has come: only local and remote queries that overlap, and remote queries that overlap, list all
three in time. -/
def barrierRun (e : Env) : IO BarrierRun := do
  let (state, root, path) ← discoverySetup e "barrier" ["first", "second"]
  let server ←
    launch <|
        IO.Process.spawn
          { cmd := (← IO.appPath).toString, args := #["--discovery-info", root], stdout := .null,
            stderr := .null }
  try
    unless
      ←
        await "the discovery info server to listen"
            (System.FilePath.pathExists s!"{root}/local.ready") do
      throw (IO.userError "discovery info server did not start")
    let spawned ← Os.Shell.monotonicMs
    let listing ←
      launch <|
          spawnGuarded
            { cmd := e.bin, args := #["ls", "-r", "--porcelain"],
              env := state.procEnv ++ #[("PATH", some path), ("HOME", some root)], stdout := .piped,
              stderr := .null }
    let seen ← watchDiscovery root listing spawned ["first", "second"]
    if seen.code.isNone then
      reapOrKill listing 0
    let output ← listing.stdout.readToEnd
    let answered := (records output).contains ("cmd", "local-concurrent")
    return { seen, names := listedNames output, answered }
  finally
    reapOrKill server 0
    cleanupDiscovery root

/-- What cancelling a bare `attach`, the chooser, showed while its listing's one host stalled
(`cancelRun`). -/
structure CancelRun where
  /-- Whether the stalled host's descendant existed when the chooser was cancelled: else the host
  had already ended, retired at the listing's deadline. -/
  pending : Bool
  /-- The chooser's exit status; `-1` when the hang guard expired first. -/
  code : Int64
  /-- Whether that descendant was gone once the chooser ended. -/
  retired : Bool
  /-- How long the chooser lived, in ms from its spawn to its end. -/
  lived : Nat

/-- Cancel a bare `attach` whose remotes file names one host that stalls, once that host has
started its descendant, or ended. -/
def cancelRun (e : Env) : IO CancelRun := do
  let (state, root, path) ← discoverySetup e "cancel" ["stall-cancel"]
  let spawned ← Os.Shell.monotonicMs
  let chooser ← state.spawnEnv #[s!"PATH={path}", s!"HOME={root}"] #["attach"]
  try
    let leaf := s!"{root}/stall-cancel.leaf"
    discard <|
        await "the stalled host to start its descendant, or end" do
          return (← System.FilePath.pathExists leaf) || (← discoveryEnded root "stall-cancel")
    let pending ← System.FilePath.pathExists leaf
    chooser.type "\x03"
    let code ← chooser.awaitExit "the cancelled chooser to exit"
    let lived := (← Os.Shell.monotonicMs) - spawned
    let retired ← await "the stalled host's descendant to be gone" (leafGone root "stall-cancel")
    return { pending, code, retired, lived }
  finally
    cleanupDiscovery root
    chooser.bye (sendDetach := false)

/-- The pid the transport that held a listing wrote (`holdsListing`), or 0 when it wrote none. -/
private def transportPid (root : String) : IO Nat := do
  let path := s!"{root}/transport.pid"
  unless ← System.FilePath.pathExists path do
    return 0
  return (← IO.FS.readFile path).toNat?.getD 0

/-- What `ls -r` of the host `held` showed (`lateRun`): whether its transport held it before its deadline
(`holdsListing`), and then whether its host answered and ended while it was held, whether its
deadline had passed when it was continued, its exit status and the names it listed. -/
private structure LateRun where
  /-- Whether a listing was held before its deadline, its host then running. -/
  held : Bool
  /-- Whether the host answered and ended while the listing was held. -/
  answered : Bool
  /-- Whether the listing's deadline had passed when it was continued. -/
  passed : Bool
  /-- The continued listing's exit status. -/
  code : Option UInt32
  /-- The names its porcelain listing gave. -/
  names : List String
  /-- How many listings ran: one more for each that its deadline retired before it was held. -/
  runs : Nat

/-- The `runs`th `ls -r` of the host `held` (`lateRun`): its transport holds it before the held host runs, the
host answers once the suite has seen the listing held, and the suite continues the listing once
its host has ended and its deadline has passed. None when its deadline came before its transport
could hold it: the listing ended unheld, or it retired the transport as the transport held it, so
that the host never ran. -/
private def lateOnce (e : Env) (runs : Nat) : IO (Option LateRun) := do
  let (state, root, path) ← discoverySetup e s!"late-{runs}" ["held"] holdsListing
  let listing ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["ls", "-r", "--porcelain"],
            env := state.procEnv ++ #[("PATH", some path), ("HOME", some root)], stdout := .piped,
            stderr := .null }
  -- until the listing is continued, which a later reap could hand to another process
  let continued ← IO.mkRef false
  let resume : IO (Option UInt32) := do
    discard <| Os.Shell.signalChild listing.pid Os.Shell.sigcont
    continued.set true
    awaitProcess listing "the continued listing to end"
  try
    let _ ←
      await "the listing to be held by its transport, or end" do
          return (← stopped listing.pid) || (← hasEnded listing.pid)
    unless ← stopped listing.pid do
      return none
    let heldAt ← Os.Shell.monotonicMs
    IO.FS.writeFile s!"{root}/listing.stopped" ""
    -- the held listing reaps nothing, so its transport, once ended, stays to be seen
    let transport ← transportPid root
    let started := System.FilePath.pathExists s!"{root}/held.started"
    let ended ←
      await "the held host to answer and end, or its transport to end before the host ran" do
          if ← discoveryEnded root "held" then
            return true
          if (← started) || transport == 0 then
            return false
          hasEnded (UInt32.ofNat transport)
    unless ← started do
      discard resume
      return none
    let answered := ended && (← System.FilePath.pathExists s!"{root}/held.done")
    -- the listing set its deadline before it started the transport that held it
    let passed ←
      await "the listing's deadline to pass"
          (return (← Os.Shell.monotonicMs) ≥ heldAt + Linger.App.Api.remoteQueryTimeoutMs)
          (Linger.App.Api.remoteQueryTimeoutMs + hangMs)
    let code ← resume
    let output ← listing.stdout.readToEnd
    return some { held := true, answered, passed, code, names := listedNames output, runs }
  finally
    unless ← continued.get do
      discard <| Os.Shell.signalChild listing.pid Os.Shell.sigcont
    reapOrKill listing 0
    cleanupDiscovery root

/-- `lateOnce` until a listing is held before its deadline, a new one starting only within the
hang guard of the first: a listing whose deadline came first, as a loaded host can make it, tells
nothing of what it does with an answer, so another runs. -/
private def lateRun (e : Env) : IO LateRun := do
  let deadline := (← Os.Shell.monotonicMs) + hangMs
  let mut runs := 1
  let mut run ← lateOnce e runs
  while run.isNone && (← Os.Shell.monotonicMs) < deadline do
    runs := runs + 1
    run ← lateOnce e runs
  return run.getD
      { held := false, answered := false, passed := false, code := none, names := [], runs }

/-- What `ls -r` of the host `stall-signal` showed, its host having signalled it (`signallingHost`,
`signalRun`). -/
private structure SignalRun where
  /-- Whether the listing met its host's signal: it ended by a signal, or the host's descendant
  sent it. -/
  met : Bool
  /-- How the listing ended, once it had (`awaitEnding`). -/
  ended : Option Os.Shell.Reaped
  /-- Whether the host's descendant ran, holding the host's pipes, before it sent the signal. -/
  started : Bool
  /-- Whether that descendant was gone once the listing ended. -/
  retired : Bool
  /-- How many listings ran: one more for each that its deadline retired before it was signalled. -/
  runs : Nat

/-- The `runs`th `ls -r` of the host `stall-signal`, whose host starts a descendant that signals the listing with
SIGTERM while the listing waits for the host (`signallingHost`). A listing that ended by itself
before the descendant said it had sent the signal found its deadline before its host could run,
and never met it. -/
private def signalOnce (e : Env) (runs : Nat) : IO SignalRun := do
  let host := "stall-signal"
  let (state, root, path) ← discoverySetup e s!"signal-{runs}" [host] (signallingHost host)
  -- on pipes the suite keeps, so that the suite reaps it itself and sees the signal that ended it
  let listing ←
    spawnKept e.bin #["ls", "-r", "--porcelain"] false (env :=
        state.procEnv ++ #[("PATH", some path), ("HOME", some root)])
  try
    let ended ← awaitEnding listing.pid "the signalled listing to end"
    let started ← leafStarted root host
    let retired ← await "the signalled host's descendant to be gone" (leafGone root host)
    let met :=
      (ended matches some (.signaled _)) ||
        (← System.FilePath.pathExists s!"{root}/{host}.signalled")
    return { met, ended, started, retired, runs }
  finally
    cleanupDiscovery root
    retireKept listing

/-- `signalOnce` until a listing meets its host's signal, a new one starting only within the hang
guard of the first: a listing whose deadline came before its host could run, as a loaded host can
make it, never met it, so another runs. -/
private def signalRun (e : Env) : IO SignalRun := do
  let deadline := (← Os.Shell.monotonicMs) + hangMs
  let mut run ← signalOnce e 1
  while !run.met && (← Os.Shell.monotonicMs) < deadline do
    run ← signalOnce e (run.runs + 1)
  return run

private def discoveryChecks (e : Env) : IO Unit := do
  -- Each check asserts what the host's load cannot change: a host's rows only once it ended in
  -- time (`Seen.inTime`), which the listing then reads however late it looks. How fast discovery
  -- is, its overlap, its reuse of a slot and its cancellation, is the perf suite's.
  let barrier ← barrierRun e
  let ordered := [s!"{goodName}@first", s!"{goodName}@second"]
  let remote := barrier.names.filter (· != "local")
  let both := barrier.seen.inTime "first" && barrier.seen.inTime "second"
  let answered := if both then "both answered in time" else "an answer came late"
  -- a listing a host listed nothing of exits 1
  expect
      (barrier.seen.code == some (if remote == ordered then 0 else 1) &&
        [[], ordered.take 1, ordered.drop 1, ordered].contains remote &&
        (!both || remote == ordered))
      s!"SSH queries retain host order despite reversed completion ({answered})"
  let run ← deadlineRun e
  let last := (run.seen.started.lookup stalledHosts.getLast!).isNone
  expect (last && !run.early)
      "remote discovery runs at most `remoteQueryLimit` SSH jobs at once: a further host starts \
        only once one has completed"
  -- The stalled hosts hold every slot until the deadline, so with one deadline for all of them
  -- the last host never starts, while a deadline per job would free a slot for it.
  expect (run.seen.code == some deadlineCode && last)
      s!"remote commands share one deadline even when pipes stay open, and the stalled hosts, which \
        list nothing, end the listing with {deadlineCode} (exit {run.seen.code})"
  let quick := s!"{goodName}@quick"
  let timely := run.seen.inTime "quick"
  let answered :=
    if timely then "the quick host answered in time" else "the quick host answered late"
  expect (run.names.all (· == quick) && (!timely || run.names == [quick]))
      s!"only complete remote replies contribute rows ({answered})"
  expect run.retired
      s!"deadline retires every SSH descendant holding a pipe ({startedNote run.held})"
  -- An answer that came before the listing looked counts however late it looks: the listing is
  -- held before its host runs, the host answers and ends, and the listing is continued once its
  -- deadline has passed. Held by its transport, the listing cannot retire the host first, as its
  -- deadline did when a loaded host was slower to start this suite's binary than the deadline is
  -- long.
  let late ← lateRun e
  let runs := runsNote late.runs late.held
  let said := if runs.isEmpty then "" else s!"; {runs}"
  expect
      (late.held && late.answered && late.passed && late.code == some 0 &&
        late.names == [s!"{goodName}@held"])
      s!"a host that answered while its listing was held is listed though linger looks only after \
        the deadline (listed {late.names}{said})"
  let root := s!"{e.dir}/stop"
  IO.FS.createDirAll root
  let pending ←
    IO.mkRef
        (some
          (←
            Os.Shell.Command.start (← IO.appPath).toString
                #["--discovery-ssh", root, "--", "stall-stop"]))
  try
    let ready ←
      await "the stalled host to start its descendant"
          (System.FilePath.pathExists s!"{root}/stall-stop.leaf")
    -- the descendant holds the pipes past the hang guard, so a stop that waited for them would trip
    -- it
    let stopping ← IO.asTask (Os.Shell.Command.stop pending 100) Task.Priority.dedicated
    let returned ← await "the cooperative stop to return" (IO.hasFinished stopping)
    let gone ← await "the stopped host's descendant to be gone" (discoveryGone root "stall-stop")
    expect (ready && returned && gone && (← pending.get).isNone)
        "cooperative stop force-retires descendants that retain pipes after their leader exits"
  finally
    cleanupDiscovery root
    Os.Shell.Command.stop pending
  -- Once its pipes close, the leader is an unreaped zombie until stop reaps it; Darwin's
  -- killpg refuses a group whose only member is that zombie.
  let exited ← IO.mkRef (some (← Os.Shell.Command.start "/bin/sh" #["-c", "exit 0"]))
  let finished ←
    await "the exited job's pipes to close" do
        let some job ← exited.get | return false
        return (← IO.hasFinished job.stdout) && (← IO.hasFinished job.stderr)
  let outcome ← (Os.Shell.Command.stop exited).toBaseIO
  if let .error err := outcome then
    IO.eprintln s!"remote: stopping an exited job failed: {err}"
  expect (finished && outcome matches .ok _) "stopping a job whose leader already exited succeeds"
  let cancel ← cancelRun e
  let phase := if cancel.pending then "is pending" else "has ended"
  expect (cancel.code == 130)
      s!"cancelling bare attach while its discovery {phase} ends it with status 130"
  expect cancel.retired
      s!"chooser cancellation reaches SSH descendants ({startedNote (if cancel.pending then 1 else 0)})"
  -- A signal that stops `ls -r` while a host stalls retires its transports' groups, and then the
  -- signal ends the listing, as it ends a program that does not catch it, so its caller sees the
  -- signal itself. The host's descendant sends the signal once it runs, so the signal comes while
  -- a descendant holds the host's pipes and the listing waits for it, as it did not when a loaded
  -- host was slower to start this suite's binary, the host and its descendant, than the deadline
  -- is long.
  let signalled ← signalRun e
  let runs := runsNote signalled.runs signalled.met
  let said := if runs.isEmpty then "" else s!"; {runs}"
  expect (signalled.ended == some (.signaled 15) && signalled.started && signalled.retired)
      s!"SIGTERM to ls -r retires its SSH descendants and then ends it ({repr signalled.ended}; \
        {if signalled.started then "1 started" else "none started"}{said})"

/-- The discovery checks alone, as `suites remote discovery` runs them. -/
def runDiscovery : IO UInt32 := Env.suite "discovery" discoveryChecks

/-- What the suite's hosts need: the local and far namespaces, the environment that finds the fake
ssh and the suite's `HOME`, as pairs for a command and as `K=V` for a terminal, and the logs of
the fake ssh, the far host's transport and the older host's, and what the prior host's `serve` was
written. -/
private structure Hosts where
  /-- The far linger's namespace. -/
  far : Env
  /-- `PATH` and `HOME` for a command. -/
  procPath : Array (String × Option String)
  /-- `PATH` and `HOME` for a terminal client. -/
  ptyPath : Array String
  /-- What the fake ssh was last given. -/
  sshLog : System.FilePath
  /-- What the far host's transport was last given. -/
  queryLog : System.FilePath
  /-- What the older host's transport was last given. -/
  olderLog : System.FilePath
  /-- What linger wrote the prior host's `serve`. -/
  priorInput : System.FilePath
  /-- The remotes file under `HOME`. -/
  remotes : System.FilePath
  /-- What the remotes file says between checks: the suite's hosts. -/
  configured : String
  /-- The older host's transport, whose linger does not speak `serve`. -/
  older : String

/-- `body`, the remotes file naming only the hosts of `lines`, each a line of it, a host alone
reached through ssh; then the remotes file names the suite's hosts again (`Hosts.configured`). -/
private def Hosts.naming {α : Type} (h : Hosts) (lines : List String) (body : IO α) : IO α := do
  IO.FS.writeFile h.remotes (String.intercalate "\n" lines ++ "\n")
  try
    body
  finally
    IO.FS.writeFile h.remotes h.configured

/-- Run `args` here, the far host's transport log emptied first: its status, its output, its
error output, and whether the transport ran `linger serve` and nothing else. -/
private def Hosts.viaServe (h : Hosts) (e : Env) (args : Array String) :
    IO (UInt32 × String × String × Bool) := do
  IO.FS.writeFile h.queryLog ""
  let (rc, out, err) ← e.cliEnv h.procPath args
  return (rc, out, err, (← readArgs h.queryLog) == served)

/-- What a listing showed that the transport of one of its hosts, its holder, held (`holdLines`,
`heldListing`). -/
private structure Held where
  /-- The listing's words, after `linger`. -/
  args : Array String
  /-- Whether its holder held it before its deadline, and then answered and ended while it was
  held. -/
  held : Bool
  /-- Its exit status, once it ended. -/
  code : Option UInt32
  /-- What it wrote to its standard output. -/
  out : String
  /-- What it wrote to its standard error. -/
  err : String
  /-- The hold's directory, where each host's transport wrote its pid as it started
  (`HOST.started`). -/
  dir : System.FilePath
  /-- How many listings ran: one more for each whose deadline came before its holder held it. -/
  runs : Nat

/-- The `runs`th listing `args`, under the environment `env` and in `cwd`, else the home, which the
transport of `holder` holds once each host of `after` has started (`holdLines`): once the listing is
held, the suite waits for its holder to answer and end, which the held listing cannot reap, so that
its end stays to be seen, and then continues the listing. A listing whose deadline came before its
holder could hold it ended unheld, or retired its holder as the holder held it, so that the holder
never answered: it was not held. -/
private def heldOnce (e : Env) (env : Array (String × Option String)) (args : Array String)
    (cwd : Option System.FilePath) (holder : String) (after : List String) (slug : String)
    (runs : Nat) : IO Held := do
  let dir := (System.FilePath.mk e.dir) / "held" / s!"{slug}-{runs}"
  IO.FS.createDirAll dir
  let listing ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args, cwd := some ((cwd.map (·.toString)).getD e.home),
            env :=
              e.procEnv ++ env ++
                #[("REMOTE_TEST_HOLD", some dir.toString), ("REMOTE_TEST_HOLDER", some holder),
                  ("REMOTE_TEST_AFTER", some (" ".intercalate after))],
            stdin := .null, stdout := .piped, stderr := .piped }
  let out ← IO.asTask listing.stdout.readToEnd Task.Priority.dedicated
  let err ← IO.asTask listing.stderr.readToEnd Task.Priority.dedicated
  -- a held listing ends only once continued, and one not yet reaped keeps its pid
  let reaped ← IO.mkRef false
  try
    let _ ←
      await "the listing to be held by its transport, or end" do
          return (← stopped listing.pid) || (← hasEnded listing.pid)
    let mut held := false
    if ← stopped listing.pid then
      let pid := (← readText (dir / "holder.pid")).trimAscii.toString.toNat?.getD 0
      if pid > 0 then
        let ended ← await "the listing's holder to answer and end" (hasEnded (UInt32.ofNat pid))
        held := ended && (← (dir / "answered").pathExists)
      discard <| Os.Shell.signalChild listing.pid Os.Shell.sigcont
    let code ← awaitProcess listing "the listing to end"
    reaped.set true
    let out := (← IO.wait out).toOption.getD ""
    let err := (← IO.wait err).toOption.getD ""
    return { args, held, code, out, err, dir, runs }
  finally
    unless ← reaped.get do
      discard <| Os.Shell.signalChild listing.pid Os.Shell.sigcont
      reapOrKill listing 0

/-- `heldOnce` until a listing is held and what it printed is not `late`, a new one starting only
within the hang guard of the first: a listing whose deadline came before its holder could hold
it, as a loaded host can make it, tells nothing of the holder's answer, and one whose host's own
listing came back before a daemon there answered (`recordsLate`) tells nothing of that daemon's,
so another runs. -/
private def heldListing (e : Env) (env : Array (String × Option String)) (args : Array String)
    (holder : String) (after : List String) (slug : String) (cwd : Option System.FilePath := none)
    (late : String → Bool := fun _ => false) : IO Held := do
  let deadline := (← Os.Shell.monotonicMs) + hangMs
  let mut run ← heldOnce e env args cwd holder after slug 1
  while (!run.held || late run.out) && (← Os.Shell.monotonicMs) < deadline do
    run ← heldOnce e env args cwd holder after slug (run.runs + 1)
  return run

/-- What a check of held listings says of them, each after its words, when more than one ran for
it or none was held (`runsNote`); nothing otherwise. -/
private def heldNote (runs : List Held) : String :=
  let notes :=
    runs.filterMap fun run =>
      let note := runsNote run.runs run.held
      if note.isEmpty then none else some s!"{" ".intercalate run.args.toList}: {note}"
  if notes.isEmpty then "" else s!" ({"; ".intercalate notes})"

/-- `ls -r`: each host's rows through its `serve`, of the hosts the remotes file names, of an
unreachable host and one whose linger does not speak `serve` no row, which `ls -r` says, exiting 1,
and the chooser, which shows what the other hosts listed, and what a hostile `serve` lists dropped
or scrubbed. Each listing a check reads a host's answer from is held by that host's
transport until the host has answered, once every other host of the listing has started
(`heldListing`), so that its deadline cannot pass first, however long a loaded host takes to start
the far linger or a shell. -/
private def listingChecks (e : Env) (h : Hosts) : IO Unit := do
  let (drc, _, derr) ← h.naming [devHost, devHost] (e.cliEnv h.procPath #["ls", "-r"])
  expect (drc != 0 && has derr dupMsg) "a remotes file that names a host twice errors loudly"
  let (plain, porcelain) ←
    h.naming [devHost, deadHost] do
        let plain ← heldListing e h.procPath #["ls", "-r"] devHost [deadHost] "pair"
        let porcelain ←
          heldListing e h.procPath #["ls", "-r", "--porcelain"] devHost [deadHost] "pair-porcelain"
              (late := recordsLate [s!"alpha@{devHost}"])
        return (plain, porcelain)
  let out := plain.out
  let pout := porcelain.out
  let recs := records pout
  let status ← h.far.field "alpha" "status"
  expect (plain.held && has out "localsess" && has out s!"alpha@{devHost}")
      s!"a remote listing lists local sessions alongside the remote ones{heldNote [plain]}"
  expect (porcelain.held && status.isSome && rowField pout s!"alpha@{devHost}" "status" == status)
      s!"a host's session is listed as name@host, with the status its linger reports\
        {heldNote [porcelain]}"
  expect
      (plain.held && porcelain.held && plain.code == some 1 && porcelain.code == some 1 &&
        has plain.err (unheard deadHost) &&
        has porcelain.err (unheard deadHost) &&
        !has out s!"@{deadHost}" &&
        sessionsOnly pout &&
        !recs.any (fun kv => kv.1 == "name" && kv.2.endsWith s!"@{deadHost}"))
      s!"an unreachable host lists nothing, not even a row of its own, and ls -r says that it gave no answer and exits 1 ({plain.code}, {porcelain.code}, {plain.err}){heldNote [plain, porcelain]}"
  -- the chooser takes a listing that a host listed nothing of, as `ls -r` answers it, and shows
  -- what the other hosts listed: the local session, whatever the far host answered in time
  let (chooserShown, chooserRc) ←
    h.naming [devHost, deadHost] do
        let c ← e.spawnEnv h.ptyPath #["attach"] 100 24
        try
          let shown ← c.awaitText (← IO.mkRef ByteArray.empty) (fun out => hasText out "localsess")
          if shown then
            c.type "\x03"
          return (shown, ← c.awaitExit)
        finally
          c.bye (sendDetach := false)
  expect (chooserShown && chooserRc == 130)
      s!"the chooser opens with a host that lists nothing, showing what the others listed, until cancelled ({chooserShown}, {chooserRc})"
  IO.FS.writeFile h.sshLog ""
  let named ←
    h.naming [devHost] (heldListing e h.procPath #["ls", "-r", "--porcelain"] devHost [] "named")
  expect
      (named.held && named.code == some 0 &&
        (← readArgs h.sshLog) == ["-T", "--", devHost] ++ served)
      s!"ls -r runs linger serve through ssh -T on a host the remotes file names with no command, and exits 0 once every host listed ({named.code}){heldNote [named]}"
  let (evil, evilPorcelain) ←
    h.naming [evilHost] do
        let evil ← heldListing e h.procPath #["ls", "-r"] evilHost [] "evil"
        let evilPorcelain ←
          heldListing e h.procPath #["ls", "-r", "--porcelain"] evilHost [] "evil-porcelain"
        return (evil, evilPorcelain)
  let eout := evil.out
  let epout := evilPorcelain.out
  let erecs := records epout
  expect
      (evil.held && evilPorcelain.held && !has eout "/etc/passwd" &&
        erecs.filter (·.1 == "name") ==
          [("name", "localsess"), ("name", s!"{goodName}@{evilHost}")])
      s!"invalid remote names are dropped without manufacturing another target\
        {heldNote [evil, evilPorcelain]}"
  expect
      (evil.held && evilPorcelain.held && !has eout "\x1b" &&
        rowField epout s!"{goodName}@{evilHost}" "cmd" == some "vim[31mINJECT")
      s!"remote display escape sequences are scrubbed{heldNote [evil, evilPorcelain]}"
  IO.FS.writeFile h.olderLog ""
  let (older, olderPorcelain) ←
    h.naming [s!"old {h.older}"] do
        let older ← heldListing e h.procPath #["ls", "-r"] "old" [] "old"
        let olderPorcelain ←
          heldListing e h.procPath #["ls", "-r", "--porcelain"] "old" [] "old-porcelain"
        return (older, olderPorcelain)
  let opout := olderPorcelain.out
  expect
      (older.held && olderPorcelain.held && older.code == some 1 && olderPorcelain.code == some 1 &&
        !has older.out "@old" &&
        sessionsOnly opout &&
        has older.err (refused "old") &&
        has olderPorcelain.err (refused "old") &&
        (← readArgs h.olderLog) == served)
      s!"a host whose linger does not speak serve lists nothing, and ls -r says why and exits 1 ({older.code}, {olderPorcelain.code}){heldNote [older, olderPorcelain]}"

/-- Every command on `name@far` runs `serve` there and answers as the far linger does. -/
private def verbChecks (e : Env) (h : Hosts) : IO Unit := do
  let (startRc, _, _, startServed) ← h.viaServe e #["start", "work@far", "/bin/sh"]
  let started ← await "work to be listed" (return (← h.far.field "work" "status").isSome)
  expect (startRc == 0 && startServed && started)
      "start name@host starts the session on its host through its serve"
  let farBy ← h.far.field "work" "started_by"
  expect (farBy == some "cli")
      s!"start name@host records its starter there as a start here would: cli, for the command line ({farBy})"
  let (sendRc, _, _, sendServed) ← h.viaServe e #["send", "work@far", "echo SENT-$((6*7))\r"]
  let screen ← IO.mkRef ""
  let captured ←
    await "a capture of work@far to show SENT-42" do
        let (_, shown, _) ← e.cliEnv h.procPath #["capture", "work@far"]
        screen.set shown
        return has shown "SENT-42"
  let (_, _, _, captureServed) ← h.viaServe e #["capture", "work@far"]
  expect (sendRc == 0 && sendServed && captured && captureServed)
      "send name@host types into the far session, and capture name@host shows its screen"
  let (historyRc, history, _, historyServed) ← h.viaServe e #["capture", "--history", "work@far"]
  expect (historyRc == 0 && historyServed && has history "SENT-42")
      "capture --history name@host shows the far session's history"
  let ((listRc, listed, _, listServed), _) ←
    readThrough ["work@far"] (h.viaServe e #["ls", "--porcelain", "work@far"])
        (recordsLate ["work@far"] ·.2.1)
  let cmd ← h.far.field "work" "cmd"
  let (humanRc, human, _) ← e.cliEnv h.procPath #["ls", "work@far"]
  expect
      (listRc == 0 && listServed && cmd.isSome && rowField listed "work@far" "cmd" == cmd &&
        humanRc == 0 &&
        has human "work@far")
      "ls name@host gives the far session's record, named name@host"
  let (resizeRc, _, _, resizeServed) ← h.viaServe e #["resize", "work@far", "120", "40"]
  let sized ←
    await "the far session work to be 120 by 40" do
        return (← h.far.info "work" "cols") == some "120" &&
            (← h.far.info "work" "rows") == some "40"
  expect (resizeRc == 0 && resizeServed && sized) "resize name@host sizes the far session"
  let (renameRc, _, _, renameServed) ← h.viaServe e #["rename", "work@far", "moved"]
  let renamed ← h.far.field "moved" "status"
  let old ← h.far.field "work" "status"
  expect (renameRc == 0 && renameServed && renamed.isSome && old.isNone)
      "rename name@host renames the far session"
  let (detachRc, _, _, detachServed) ← h.viaServe e #["detach", "moved@far"]
  let runs ← h.far.field "moved" "status"
  expect (detachRc == 0 && detachServed && runs.isSome)
      "detach name@host detaches the far session's clients, the session running on"
  let (endsRc, _, _) ←
    e.cliEnv h.procPath #["start", "ends@far", "/bin/sh", "-c", "sleep 1; exit 7"]
  let (waitRc, _, _, waitServed) ← h.viaServe e #["wait", "ends@far"]
  expect (endsRc == 0 && waitRc == 7 && waitServed)
      s!"wait name@host answers as the far program ended ({waitRc})"
  IO.FS.writeBinFile s!"{h.far.dir}/rs.ckpt"
      (Linger.Session.Checkpoint.saveBytes ⟨Terminal.Vt.Vt.init 40 5, h.far.dir, [], none⟩)
  let (resumeRc, _, _, resumeServed) ← h.viaServe e #["resume", "rs@far"]
  let resumed ← await "rs to run its program" (return (← h.far.info "rs" "pid").isSome)
  expect (resumeRc == 0 && resumeServed && resumed) "resume name@host resumes the far saved session"
  let (killRc, _, _, killServed) ← h.viaServe e #["kill", "moved@far"]
  let gone ← await "moved to be gone" (return (← h.far.field "moved" "status").isNone)
  expect (killRc == 0 && killServed && gone) "kill name@host ends the far session"
  let (missingRc, _, missingErr, missingServed) ← h.viaServe e #["kill", "nosuch@far"]
  expect
      (missingRc == 127 && missingServed && has missingErr "linger: far: " &&
        has missingErr "nosuch")
      s!"a far linger's answer is the command's, and what it said is said as its host's ({missingRc})"
  let sink := s!"{e.dir}/sink"
  let ready := s!"{e.dir}/sink.ready"
  let payload := ByteArray.mk #[0, 3, 10, 27, 127, 195, 169, 255]
  let (sinkRc, _, _) ←
    e.cliEnv h.procPath
        #["start", "sink@far", "/bin/sh", "-c",
          s!"stty raw -echo && : > {shellQuote ready} && exec head -c {payload.size} > {shellQuote sink}"]
  let armed ← await s!"{ready} to exist" (System.FilePath.pathExists ready)
  IO.FS.writeFile h.queryLog ""
  let sender0 ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["send", "sink@far", "-"], env := e.procEnv ++ h.procPath,
            stdin := .piped, stdout := .null, stderr := .inherit }
  let sender ←
    do
      let (input, child) ← sender0.takeStdin
      input.write payload
      input.flush
      pure child
  let senderRc ← waitOrKill sender hangMs
  let arrived ←
    await "the far sink to hold the payload" do
        return ((← (IO.FS.readBinFile sink).toBaseIO).toOption.map (·.toList)) ==
            some payload.toList
  expect
      (sinkRc == 0 && armed && senderRc == some 0 && arrived && (← readArgs h.queryLog) == served)
      "send name@host - delivers standard input byte-exact, NUL and invalid UTF-8 included"
  h.far.killAll #["ends", "rs", "sink"]

/-- An attach on `name@host` is the local attach client, its daemon the host's `session/attach`,
which takes the size of its terminal and what is typed there as it begins once the host let it in.
-/
private def attachChecks (e : Env) (h : Hosts) : IO Unit := do
  let (termRc, _, _) ← e.cliEnv h.procPath #["start", "term@far", "/bin/sh"]
  IO.FS.writeFile h.queryLog ""
  let c ← e.spawnEnv h.ptyPath #["attach", "term@far"] 100 24
  let acc ← IO.mkRef ByteArray.empty
  c.type "echo EARLY-"
  c.type "$((6*7))\r"
  let early ← c.awaitText acc (fun out => hasText out "EARLY-42")
  expect early
      "what is typed as an attach on name@host begins reaches the far session, in order, once the \
        host lets the attach in"
  let sized ←
    await "the far session term to be 100 by 24" do
        return (← h.far.info "term" "cols") == some "100" &&
            (← h.far.info "term" "rows") == some "24"
  expect sized "a far session takes the size of the terminal an attach on name@host begins on"
  let prompted ← c.awaitText acc (fun out => hasText out "$ ")
  c.type "echo TRANSPORT-$((40+2))\r"
  let answered ← c.awaitText acc (fun out => hasText out "TRANSPORT-42")
  c.type "printf '\\033]2;remote-editor\\007'\r"
  let titled ←
    c.awaitText acc fun out =>
        let title := ((Terminal.Vt.Vt.init 100 24).feed out.toList).windowTitle
        has title "term@far" && has title "remote-editor"
  c.detach
  let attachRc ← c.awaitExit
  let shown := (← acc.get) ++ (← drain c.fd hangMs)
  c.bye (sendDetach := false)
  let live ← h.far.field "term" "status"
  let clients ← h.far.field "term" "clients"
  expect (termRc == 0 && prompted && answered && (← readArgs h.queryLog) == served)
      "an attach on name@host types into the far session and shows its output, through its serve"
  expect titled "a remote attach's title names name@host and the far program's title"
  expect (attachRc == 0 && live.isSome && clients != some "1")
      s!"the detach key leaves a remote attach, the far session running ({attachRc})"
  expect
      (hasBytes shown (Terminal.Render.leaveAnsi 100) &&
        ((Terminal.Vt.Vt.init 100 24).feed shown.toList).windowTitle.isEmpty)
      "a remote attach hands the terminal back and clears the title"
  let w ← e.spawnEnv h.ptyPath #["attach", "--read-only", "term@far"] 100 24
  let wacc ← IO.mkRef ByteArray.empty
  let painted ← w.awaitText wacc (fun out => hasText out "TRANSPORT-42")
  let (roRc, _, _) ← e.cliEnv h.procPath #["send", "term@far", "echo RO-$((2*3))\r"]
  let watched ← w.awaitText wacc (fun out => hasText out "RO-6")
  w.type "echo TYPED-$((3*3))\r"
  -- what the session prints after the keys were typed shows whether they reached it
  let (doneRc, _, _) ← e.cliEnv h.procPath #["send", "term@far", "echo DONE-$((1+1))\r"]
  let done ← w.awaitText wacc (fun out => hasText out "DONE-2")
  w.detach
  let watchRc ← w.awaitExit
  w.bye (sendDetach := false)
  let (_, screen, _) ← e.cliEnv h.procPath #["capture", "term@far"]
  expect
      (painted && roRc == 0 && watched && doneRc == 0 && done && watchRc == 0 &&
        !has screen "TYPED-9")
      "a read-only attach on name@host shows the far session and types nothing into it"
  let k ←
    e.spawnEnv h.ptyPath
        #["attach", "made@far", "/bin/sh", "-c", "printf '%s|%s|\\n' \"$1\" \"$2\"; exec sleep 600",
          "sh", "two words", "a'b\"c"]
        100 24
  let kacc ← IO.mkRef ByteArray.empty
  let made ← k.awaitText kacc (fun out => hasText out "two words|a'b\"c|")
  k.detach
  let madeRc ← k.awaitExit
  k.bye (sendDetach := false)
  expect (made && madeRc == 0)
      "an attach on name@host that starts the session runs exactly its command's words"
  -- a far session that ended shows its final screen, then ends as its program did, and stays
  -- there, as its host's `serve`, which attaches for the client, discards nothing
  -- (`Recovery.visit`)
  let (overRc, _, _) ←
    e.cliEnv h.procPath #["start", "over@far", "/bin/sh", "-c", "echo FAR-FINAL-$((6*7)); exit 7"]
  let (overWaitRc, _, _) ← e.cliEnv h.procPath #["wait", "over@far"]
  let farCkpt := s!"{h.far.dir}/over.ckpt"
  let kept ← awaitPath farCkpt
  let o ← e.spawnEnv h.ptyPath #["attach", "over@far"] 100 24
  let oacc ← IO.mkRef ByteArray.empty
  let final ← o.awaitText oacc (fun out => hasText out "FAR-FINAL-42")
  let overAttachRc ← o.awaitExit
  o.bye (sendDetach := false)
  let stays ← System.FilePath.pathExists farCkpt
  expect (overRc == 0 && overWaitRc == 7 && kept && final && overAttachRc == 7 && stays)
      s!"an attach on name@host of a far session that ended shows its final screen, ends as its \
        program did and stays saved there (wait {overWaitRc}, kept={kept}, final={final}, attach \
        {overAttachRc}, stays={stays})"
  discard <| e.cliEnv h.procPath #["kill", "over@far"]
  IO.FS.writeFile h.sshLog ""
  let s ← e.spawnEnv h.ptyPath #["attach", s!"term@{devHost}"] 100 24
  let sacc ← IO.mkRef ByteArray.empty
  let sshShown ← s.awaitText sacc (fun out => hasText out "RO-6")
  s.detach
  let sshRc ← s.awaitExit
  s.bye (sendDetach := false)
  expect (sshShown && sshRc == 0 && (← readArgs h.sshLog) == ["-T", "--", devHost] ++ served)
      "an attach through ssh runs ssh -T, with no terminal at the far end"
  IO.FS.writeFile h.sshLog ""
  let u ← e.spawnEnv h.ptyPath #["attach", s!"term@{userHost}"] 100 24
  let uacc ← IO.mkRef ByteArray.empty
  let userShown ← u.awaitText uacc (fun out => hasText out "RO-6")
  u.detach
  let _ ← u.awaitExit
  u.bye (sendDetach := false)
  expect (userShown && (← readArgs h.sshLog) == ["-T", "--", userHost] ++ served)
      "user@host round-trips through the first-at split"
  let lost ← e.spawnEnv h.ptyPath #["attach", s!"x@{deadHost}"] 100 24
  let lostBytes ← drain lost.fd hangMs
  let lostRc ← lost.awaitExit
  lost.bye (sendDetach := false)
  expect (lostRc == 1 && !hasText lostBytes "remote-lost")
      s!"an attach to a host that does not answer is refused, and nothing its transport wrote reaches the terminal ({lostRc})"
  let o ← e.spawnEnv h.ptyPath #["attach", "--", "--read-only@far"] 100 24
  let optionBytes ← drainToEnd o.fd "the end of a remote attach of an option-like name"
  let optionRc ← o.awaitExit
  o.bye (sendDetach := false)
  let optionLive ← h.far.field "--read-only" "status"
  expect (optionRc == 2 && hasText optionBytes "invalid session name" && optionLive.isNone)
      s!"a remote attach reads an option-like word after `--` as a name, which the host gives no \
        new session ({optionRc})"
  for args in [#["attach", "term@far"], #["attach", "--read-only", "term@far"]] do
    IO.FS.writeFile h.queryLog ""
    let (rc, _, _) ← e.cliEnv h.procPath args
    expect (rc != 0 && (← readArgs h.queryLog).isEmpty)
        s!"remote {repr args} requires terminal input and output"
  h.far.killAll #["term", "made"]

/-- The bytes the `session/output` updates among `lines` carry, in order. -/
private def outputOf (lines : Array String) : ByteArray :=
  lines.foldl
    (fun acc line =>
      match Json.parse line with
      | .ok message =>
        if (message.member? "method").bind Json.text? == some "session/output" then
          match
            (((message.member? "params").bind (·.member? "data")).bind Json.text?).bind
              (Linger.App.Serve.Base64.decode ·.toList) with
          | some bytes => acc ++ ByteArray.mk bytes.toArray
          | none => acc
        else acc
      | .error _ => acc)
    ByteArray.empty

/-- Who types the line a resume offers, at an attach on `name@host` as at one on its own host:
nobody where an Enter waits in the terminal as the attach begins, since the host hears what was
typed before the terminal's size, without which a session offers no line (`Offer.next`), even over
a link that hands it each line half a second after the one before; and with nothing typed, its
client, once. The far session's shell keeps what it is given (`Env.resumeKeeping`). -/
private def offerChecks (e : Env) (h : Hosts) : IO Unit := do
  let line := "echo ran"
  -- resumes the far session `name`, which has the line to offer
  let resumed (name : String) : IO (UInt32 × String) := do
    Linger.Session.Suites.Resume.saveWith h.far name [("ran", line)]
    h.far.resumeKeeping name
  let slow := s!"{e.dir}/paced"
  writeProgram slow
      (fakeTransport e.bin s!"{slow}.log" h.far.dir
        "while IFS= read -r line; do\n  printf '%s\\n' \"$line\"\n  sleep 0.5\n\
          done | answer \"$@\"\nexit\n")
  let env ← e.ptyEnvWith h.ptyPath
  let (rc, kept) ← resumed "entered"
  h.naming [s!"paced {slow}"] do
      let (pid, fd) ←
        launch
            (spawnPtyGuarded 100 24 e.home "/bin/sh"
              #["-c", "read go; exec \"$0\" attach entered@paced", e.bin] (env := some env))
      let entered : Client := { pid, fd }
      entered.type "go\r\r"
      let first ← awaitKept kept "\n"
      -- a session that has its client's size has offered the line by then, where it does
      let sized ←
        await "the far session entered to be 100 wide"
            (return (← h.far.info "entered" "cols") == some "100")
      entered.type "x"
      let after ← awaitKept kept "\nx"
      entered.type "y"
      let last ← awaitKept kept "\nxy"
      entered.bye
      expect (rc == 0 && first && sized && after && last)
          s!"an Enter typed before an attach on name@host began runs nothing a resume offers \
            there, nor is the line at the prompt ({rc}, {sized}, {(← keptText kept).quote})"
  let (rc, kept) ← resumed "idle"
  let idle ← e.spawnEnv h.ptyPath #["attach", "idle@far"] 100 24
  let typed ← awaitKept kept (pasted line)
  idle.type "x"
  let once ← awaitKept kept (pasted line ++ "x")
  idle.bye
  expect (rc == 0 && typed && once)
      s!"with nothing typed, the line a resume offers is at the prompt of an attach on name@host, \
        once ({rc}, {(← keptText kept).quote})"
  h.far.killAll #["entered", "idle"]

/-- `serve` reaches a remote session as the command line does: its `session/attach` of
`name@host` converses with the host's `session/attach`, keys in, output out, and a detach. -/
private def serveChecks (e : Env) (h : Hosts) : IO Unit := do
  let (startRc, _, _) ← e.cliEnv h.procPath #["start", "served@far", "/bin/sh"]
  let child0 ←
    launch <|
        spawnGuarded
          { cmd := e.bin, args := #["serve"], env := e.procEnv ++ h.procPath, stdin := .piped,
            stdout := .piped, stderr := .null }
  let (handle, child) ← child0.takeStdin
  let input ← IO.mkRef (some handle)
  let lines ← IO.mkRef (#[] : Array String)
  let out := child.stdout
  let reader ←
    IO.asTask
        (do
          let mut reading := true
          while reading do
            let line ← out.getLine
            if line.isEmpty then
              reading := false
            else
              lines.modify (·.push (line.dropSuffix "\n").copy))
        Task.Priority.dedicated
  let say (line : String) : IO Unit := do
    if let some handle← input.get then
      handle.putStr (line ++ "\n")
      handle.flush
  let sees (text : String) : IO Bool :=
    await s!"'{text}' in what the host's serve wrote" (return hasText (outputOf (← lines.get)) text)
  try
    say
        "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":{\"clientInfo\":{\"name\":\"remote-suite\"},\"protocolVersion\":\"1\"}}"
    say "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}"
    say
        "{\"id\":2,\"jsonrpc\":\"2.0\",\"method\":\"session/attach\",\"params\":{\"name\":\"served@far\"}}"
    say
        "{\"id\":3,\"jsonrpc\":\"2.0\",\"method\":\"session/resize\",\"params\":{\"cols\":80,\"rows\":24,\"subscription\":2}}"
    let prompted ← sees "$ "
    say
        s!"\{\"id\":4,\"jsonrpc\":\"2.0\",\"method\":\"session/input\",\"params\":\{\"data\":\"{Linger.App.Serve.Base64.encode "echo SERVED-$((5*5))\r".toUTF8.toList}\",\"subscription\":2}}"
    let typed ← sees "SERVED-25"
    say
        "{\"id\":5,\"jsonrpc\":\"2.0\",\"method\":\"session/detach\",\"params\":{\"subscription\":2}}"
    let detached ←
      await "serve to answer request 5, session/detach, done" do
          return (← lines.get).any fun line => has line "\"id\":5" && has line "\"done\""
    let live ← h.far.field "served" "status"
    say
        "{\"id\":6,\"jsonrpc\":\"2.0\",\"method\":\"session/start\",\"params\":{\"args\":[\"600\"],\"name\":\"begun@far\",\"program\":\"sleep\"}}"
    let begun ←
      await "serve to answer request 6, session/start, done" do
          return (← lines.get).any fun line => has line "\"id\":6" && has line "\"done\""
    let begunBy ← h.far.field "begun" "started_by"
    -- `serve` reads its input's end once nothing holds the handle, and ends once its attach let go
    input.set none
    let exited ← awaitProcess child "serve to end once its input has"
    expect (startRc == 0 && prompted && typed && detached && live.isSome && exited == some 0)
        s!"serve attaches to a session on a host as the command line does, through its host's serve, and ends when its input does ({exited})"
    expect (begun && begunBy == some "remote-suite")
        s!"serve's session/start of name@host records there the name its client gave, as a start here would ({begunBy})"
  finally
    input.set none
    -- a child the check already reaped counts as finished
    reapOrKill child hangMs
    discard <| IO.wait reader
    h.far.killAll #["served", "begun"]

/-- What an attach on `name@host` types reaches the far session's program whole while that session's
worker is stopped: a paste of a mebibyte, which the attach writes the host's `serve` as
notifications, which await no answer, and which that types on the session's keyboard, as it does
what an attach there types. -/
private def burstChecks (e : Env) (h : Hosts) : IO Unit := do
  let name := "burst"
  let got := s!"{h.far.dir}/{name}.typed"
  let payload := String.ofList ((List.range 1048576).map fun i => Char.ofNat (97 + i % 26))
  let (started, _, _) ←
    h.far.cli
        #["start", name, "/bin/sh", "-c",
          s!"stty raw -echo; echo burst-ready; exec cat > {shellQuote got}"]
  let c ← e.spawnEnv h.ptyPath #["attach", s!"{name}@far"] 100 24
  try
    let painted ← c.awaitText (← IO.mkRef ByteArray.empty) (hasText · "burst-ready")
    let typed ←
      h.far.withDaemon name fun worker => do
          try
            let halted ←
              if ← worker.signal Os.Shell.sigstop then
                await s!"the worker of {name} to stop" (stopped worker.pid)
              else
                pure false
            let pasted ← c.paste payload "the attach on name@host to take a paste"
            let whole ←
              await "the paste to reach the far session's program" do
                  return (← (System.FilePath.metadata got).toBaseIO).toOption.any
                      (·.byteSize.toNat == payload.utf8ByteSize)
            return halted && pasted && whole && (← stopped worker.pid)
          finally
            discard <| worker.signal Os.Shell.sigcont
    let same := (← (readText got).toBaseIO).toOption == some payload
    expect (started == 0 && painted && typed == some true && same)
        s!"a paste into an attach on name@host reaches the far session's program whole while the \
          session's worker is stopped ({started}, {painted}, {typed}, {same})"
    c.detach
    discard <| c.awaitExit
  finally
    c.bye (sendDetach := false)
    h.far.killAll #[name]

/-- The most an attach on `name@host` takes of a paste while its host reads nothing: what its client
holds (`Attach.holdCap`) and the read that filled it (`Attach.readCap`), the one read its relay
holds, since a relay reads its client's line no further while a read waits
(`Linger.App.Serve.relay`, `Wire.inputChunk`), and what its line and the transport's pipe keep,
which the system sizes: half the hold again bounds them here, where all but the hold came to
208384 bytes on Linux (2026-12). -/
private def heldMost : Nat :=
  Linger.Session.Attach.holdCap + Linger.Session.Attach.readCap + Linger.Session.Wire.inputChunk +
    Linger.Session.Attach.holdCap / 2

/-- What an attach on `name@host` types waits where it was typed while the host reads nothing, and
none of it is lost: the host's `serve` stopped, the attach takes of a paste what it holds
(`Attach.holdCap`) and what its line, its bridge and the transport's pipe keep, no more than a
relay that holds one read lets it (`heldMost`), and reads its terminal no further; once the host
reads again it takes the rest, though the far session's program reads nothing yet; and once that
program reads, it reads every byte of the paste, in order. The host is the far one, through a
transport that writes down the id of the `serve` it becomes. -/
private def heldChecks (e : Env) (h : Hosts) : IO Unit := do
  let name := "held"
  let got := s!"{h.far.dir}/{name}.typed"
  let go := s!"{h.far.dir}/{name}.go"
  let stalled := s!"{e.dir}/stalled"
  let served := s!"{stalled}.pid"
  writeProgram stalled
      (fakeTransport e.bin s!"{stalled}.log" h.far.dir
        s!"echo $$ > {shellQuote served}.tmp && mv {shellQuote served}.tmp {shellQuote served}\n")
  -- more than the attach, its line, its bridge and the transport's pipe keep, in an order that
  -- shows a byte lost or moved
  let paste :=
    ByteArray.mk
      ((Array.range (4 * Linger.Session.Attach.holdCap)).map fun i => UInt8.ofNat (0x21 + i % 89))
  let (started, _, _) ←
    h.far.cli
        #["start", name, "/bin/sh", "-c",
          s!"stty raw -echo; echo held-ready; until [ -e {shellQuote go} ]; do sleep 0.05; done; \
            exec cat > {shellQuote got}"]
  h.naming [s!"stalled {stalled}"] do
      let c ← e.spawnEnv h.ptyPath #["attach", s!"{name}@stalled"] 100 24
      try
        let painted ← c.awaitText (← IO.mkRef ByteArray.empty) (hasText · "held-ready")
        let some host := (← readText served).trimAscii.toString.toNat?.map (·.toUInt32)
          | throw (IO.userError "the transport of the stalled host wrote no id")
        let took ← IO.mkRef 0
        let (halted, kept) ←
          try
            let halted ←
              if ← e.signalOwn host Os.Shell.sigstop then
                await "the stalled host's serve to stop" (stopped host)
              else
                pure false
            let kept ←
              await "the attach on name@host to take what it holds of a paste" do
                  let before ← took.get
                  let more ← c.fill (paste.extract before paste.size) 1000
                  took.set (before + more)
                  return Linger.Session.Attach.holdCap ≤ before + more
            pure (halted, kept)
          finally
            discard <| e.signalOwn host Os.Shell.sigcont
        let held ← took.get
        let rest ←
          c.put (paste.extract held paste.size)
              "the attach on name@host to take the rest of a paste"
        let unread := !(← System.FilePath.pathExists got)
        IO.FS.writeFile go ""
        let whole ←
          await "the far session's program to read the paste" do
              return (← (System.FilePath.metadata got).toBaseIO).toOption.any
                  (·.byteSize.toNat ≥ paste.size)
        let read := (← (IO.FS.readBinFile got).toBaseIO).toOption.getD .empty
        c.detach
        let code ← c.awaitExit
        expect
            (started == 0 && painted && halted && kept && held < paste.size && held ≤ heldMost &&
              rest &&
              unread &&
              whole &&
              read == paste &&
              code == 0)
            s!"an attach on name@host whose host reads nothing holds a paste back once it keeps \
              {held} of its {paste.size} bytes, {heldMost} at most, takes the rest once the host \
              reads, and the far session's program, which read nothing meanwhile, then reads all \
              of it, in order ({started}, {painted}, {halted}, {kept}, {rest}, {unread}, {whole}; \
              read {read.size}, the same: {read == paste}; exit {code})"
      finally
        c.bye (sendDetach := false)
        h.far.killAll #[name]

/-- The methods of the messages written to the file at `path`, a message a line, in order. -/
private def methodsIn (path : System.FilePath) : IO (List String) := do
  let text ←
    (try
        IO.FS.readFile path
      catch _ =>
        pure "")
  return (text.splitOn "\n").filterMap fun line =>
      (Json.parse line).toOption.bind fun message => (message.member? "method").bind Json.text?

open Linger.App.Suites.Serve (Peer request notification named answerOf resultSaid) in
/-- A host whose `serve` says that it is of the build before `Serve.Remote.floor` is refused with
one message and left as it is. It is the prior host, whose `serve` answers `done` whatever it is
asked and keeps what linger writes it: a command, a send of standard input as it comes and an
attach, and an attach and a table of `serve`'s, write it the handshake and nothing after it, and
`ls -r`, whose call changes nothing there, lists nothing of it, says the same and exits 1. -/
private def floorChecks (e : Env) (h : Hosts) : IO Unit := do
  let floor := Linger.App.Serve.Remote.floor
  let target := s!"x@{priorHost}"
  -- what `act` gives, and whether linger meanwhile wrote the host the handshake and nothing more
  let greeted {α : Type} (act : IO α) : IO (α × Bool) := do
    IO.FS.writeFile h.priorInput ""
    let found ← act
    return (found, (← methodsIn h.priorInput) == ["initialize", "initialized"])
  let ((killRc, _, killErr), killAlone) ← greeted (e.cliEnv h.procPath #["kill", target])
  let ((sendRc, _, sendErr), sendAlone) ← greeted (e.cliEnv h.procPath #["send", target, "-"])
  let ((attachRc, shown), attachAlone) ←
    greeted do
        let a ← e.spawnEnv h.ptyPath #["attach", target] 100 24
        try
          let shown ← drain a.fd hangMs
          return (← a.awaitExit, shown)
        finally
          a.bye (sendDetach := false)
  let said := refused priorHost ++ "\n"
  expect
      (killRc == 1 && killErr == said && killAlone && sendRc == 1 && sendErr == said && sendAlone &&
        attachRc == 1 &&
        hasText shown (refused priorHost) &&
        attachAlone)
      s!"a kill, a send of standard input and an attach on a host of a build before {floor} are refused, each with one message, and write the host nothing past the handshake ({killRc}, {killErr}, {killAlone}, {sendRc}, {sendErr}, {sendAlone}, {attachRc}, {attachAlone})"
  let p ← launch (Peer.start e #["serve"] h.procPath)
  try
    p.say
        (request 1 "initialize"
          (.obj
            [("clientInfo", .obj [("name", .str "remote-suite")]), ("protocolVersion", .str "1")]))
    p.say (notification "initialized")
    let ask (id : Nat) (method : String) : IO (Option Json × Bool) :=
      greeted do
        p.say (request id method (named target))
        p.answer id
    let (attached, attachAlone) ← ask 2 "session/attach"
    let (tabled, tableAlone) ← ask 3 "session/table"
    let exited ← p.close
    let isRefused (answer : Option Json) : Bool :=
      answerOf answer == some ("notDone", "1") &&
        resultSaid answer == [Linger.App.Serve.Remote.refusal priorHost]
    expect (isRefused attached && attachAlone && isRefused tabled && tableAlone && exited == some 0)
        s!"serve refuses an attach and a table of a session on a host of a build before {floor}, each with one message, and writes the host nothing past the handshake ({attached.map Json.render}, {attachAlone}, {tabled.map Json.render}, {tableAlone}, {exited})"
  finally
    p.input.set none
    -- a peer the check already reaped counts as finished
    reapOrKill p.child hangMs
  let listed ←
    h.naming [priorHost]
        (heldListing e h.procPath #["ls", "-r", "--porcelain"] priorHost [] "prior")
  expect
      (listed.held && listed.code == some 1 && listed.err == said && !has listed.out priorHost &&
        sessionsOnly listed.out)
      s!"ls -r lists nothing of a host of a build before {floor}, says once that it is refused and exits 1 ({listed.code}, {listed.err}){heldNote [listed]}"

open Linger.App.Suites.Serve (Peer request notification named onAttach answerOf errorOf textAt?) in
/-- What is refused before anything runs on a host, or by the host. -/
private def refusalChecks (e : Env) (h : Hosts) : IO Unit := do
  IO.FS.writeFile h.olderLog ""
  let (killRc, _, killErr) ← e.cliEnv h.procPath #["kill", "x@old"]
  expect (killRc == 1 && has killErr (refused "old") && (← readArgs h.olderLog) == served)
      s!"a command on a host whose linger does not speak serve is refused, saying so ({killRc})"
  let (spelledKillRc, _, spelledKillErr) ← e.cliEnv h.procPath #["kill", s!"x@{spelledHost}"]
  -- each listing held by its host's transport until the host has answered (`heldListing`)
  let spelledList ←
    h.naming [spelledHost]
        (heldListing e h.procPath #["ls", "-r", "--porcelain"] spelledHost [] "spelled")
  let spelledListed := spelledList.out
  expect
      (spelledKillRc == 0 && spelledList.held && spelledList.code == some 0 &&
        rowField spelledListed s!"{goodName}@{spelledHost}" "state" == some "live")
      s!"a host whose serve spells its JSON otherwise than canonical text is read as any JSON text is: a command on it is answered, and ls -r lists its session ({spelledKillRc}, {spelledKillErr}, {spelledList.code}, {spelledList.err}){heldNote [spelledList]}"
  let a ← e.spawnEnv h.ptyPath #["attach", "x@old"] 100 24
  let reply ← drain a.fd hangMs
  let attachRc ← a.awaitExit
  a.bye (sendDetach := false)
  expect (attachRc == 1 && hasText reply (refused "old"))
      s!"an attach on a host whose linger does not speak serve is refused, saying so ({attachRc})"
  for name in
    ["work@", hostileName ++ "@" ++ devHost, "work\x01;printf REMOTE-INJECTED@" ++ devHost,
      "work\x01$(printf REMOTE-INJECTED)@" ++ devHost, "work\x01 'two words'@" ++ devHost,
      "work\nprintf REMOTE-INJECTED@" ++ devHost] do
    IO.FS.writeFile h.sshLog ""
    let c ← e.spawnEnv h.ptyPath #["attach", name] 100 24
    let reply ← drain c.fd hangMs
    expect
        ((← c.awaitExit) == 2 && (← readArgs h.sshLog).isEmpty &&
          hasText reply "invalid session name")
        s!"invalid remote target is rejected before SSH: {repr name}"
    c.bye (sendDetach := false)
  let tag := s!"{goodName}@{devHost}"
  for args in
    [#["resize", tag, "0", "40"], #["set", tag, "x=ok", "=bad"], #["unset", tag, ""],
      #["wait", tag, "-bad name"], #["run", tag], #["send", tag],
      #["attach", "--read-only", tag, "sh"], #["capture", tag, "--history"]] do
    IO.FS.writeFile h.sshLog ""
    let (rc, _, _) ← e.cliEnv h.procPath args
    expect (rc == 2 && (← readArgs h.sshLog).isEmpty)
        s!"invalid arguments have no remote effects: {repr args}"

/-- The resident size by which a command may grow, in KiB, while a host writes messages it reads and
does not keep: `hostLineCap`, the most linger holds of a line a host writes. -/
private def capKiB : Nat := Linger.App.Serve.hostLineCap / 1024

/-- The resident size by which linger may grow, in KiB, while a host writes a line longer than
`hostLineCap`: half of it. linger drops what it held of the line once the line passes the cap, and
its allocator then gives back what it held at once (`eagerPurge`), so that it grows by a few MiB,
where a reader that kept the cap's worth of the line until its end would grow by all of it. -/
private def overKiB : Nat := Linger.App.Serve.hostLineCap / 2 / 1024

/-- The allocator the checks of a line longer than `hostLineCap` run linger with, so that its
resident size counts what linger keeps and not what its allocator caches: Lean's runtime allocates
through mimalloc, which gives the system back the memory of a block linger frees only once it has
kept it for its purge delay, a second as Lean's runtime sets it, and then only at a later call, so
that the cap's worth of a line linger read and dropped could stay in its resident size; with no
delay it gives it back as linger frees it. The checks of lines within the cap run linger as it
runs, since no block of theirs comes near the cap. -/
private def eagerPurge : Array (String × Option String) := #[("MIMALLOC_PURGE_DELAY", some "0")]

/-- `eagerPurge`, as the entries of a terminal's environment (`Env.spawnEnv`). -/
private def eagerPurgePty : Array String := #["MIMALLOC_PURGE_DELAY=0"]

/-- Shell lines that write the file at `path` `times` times over, as one `cat` does, which a loaded
host runs as fast as an unloaded one, where a `cat` for each would take seconds to start. -/
private def catTimes (path : String) (times : Nat) : String :=
  s!"  cat {" ".intercalate (List.replicate times (shellQuote path))}\n"

/-- A transport to the host `bound`, whose `serve` writes the file `opening`, then what the shell
lines `junk` write, then the file `closing`, and then reads its input to its end. It records in
`log` the resident size of its parent, linger, in KiB (`procWords`), before `opening` and once
`junk` has written, when linger has read all of it but what the pipe still holds, and while linger
still reads what the host writes. -/
private def boundTransport (opening junk closing log : String) : String :=
  transportFor "bound"
    (s!"  before={procWords "\"$PPID\"" "VmRSS" "rss"}\n" ++ s!"  cat {shellQuote opening}\n" ++
      junk ++
      s!"  after={procWords "\"$PPID\"" "VmRSS" "rss"}\n" ++
      s!"  printf '%s %s\\n' $before $after > {shellQuote log}\n" ++
      s!"  cat {shellQuote closing}\n" ++
      "  cat > /dev/null\n")

/-- How much linger's resident size grew, in KiB, as a bound host recorded it in `log`
(`boundTransport`), the log emptied after; none when the host recorded none. -/
private def grewKiB (log : System.FilePath) : IO (Option Nat) := do
  let text ← readText log
  IO.FS.writeFile log ""
  match (text.trimAscii.toString.splitOn " ").filterMap (·.toNat?) with
  | [before, after] =>
    return some (after - before)
  | _ =>
    return none

/-- What a host writes that linger reads and does not keep: a line longer than `hostLineCap`, which
is no message, whether a command or an attach reads it, messages that answer neither its handshake
nor its call, of which a command keeps none, lines that are no JSON, of which a listing keeps none,
and more than 64 KiB of its transport's standard error, of which linger keeps the end, which tells
why the transport failed; a host's answer on a line longer than `lineCap`, `serve`'s own cap, and
within `hostLineCap`, which linger reads whole; and a transport whose program does not exist is told
by its path. Each host whose writing linger must not keep records how much linger's resident size
grew while it wrote (`boundTransport`): by less than a cap while a command reads messages it does
not keep (`capKiB`), less than half a cap after a line longer than the cap, linger running with an
allocator that gives back what it frees at once (`overKiB`, `eagerPurge`), and less than half of
the lines that are no JSON a listing reads.
-/
private def boundChecks (e : Env) (h : Hosts) : IO Unit := do
  let root := System.FilePath.mk e.dir / "bound"
  IO.FS.createDirAll root
  let script (name body : String) : IO String := do
    let path := root / name
    writeProgram path body
    return path.toString
  let file (name text : String) : IO String := do
    IO.FS.writeFile (root / name) text
    return (root / name).toString
  let log := root / "rss.log"
  let killed := resultLine 2 (.obj [("answer", .str "done"), ("code", .int 0)])
  let welcome ← file "welcome" welcomeLine
  let ended ← file "killed" ("\n" ++ killed)
  -- 4 MiB that no newline ends, which 64 times over make a line of 256 MiB, four times the cap
  let endlessLine := catTimes (← file "endless-part" ("".pushn 'x' 4194304)) 64
  let endless ← script "endless" (boundTransport welcome endlessLine ended log.toString)
  let (endlessRc, _, endlessErr) ←
    h.naming [s!"bound {endless}"] (e.cliEnv (h.procPath ++ eagerPurge) #["kill", "x@bound"])
  let endlessGrew ← grewKiB log
  expect (endlessRc == 0 && endlessGrew.any (· < overKiB))
      s!"a line a host's serve writes longer than {Linger.App.Serve.hostLineCap} bytes is no message, of which a command holds at most that many bytes and none once the line passes them, and the host's answer after it is read ({endlessRc}, {endlessGrew} KiB grown, under {overKiB}, {endlessErr})"
  -- a capture's answer on a line of 2 MiB and more, longer than `serve`'s own cap
  let shownBytes := "".pushn 'y' 1572864
  let answerLine :=
    resultLine 2
      (.obj
        [("answer", .str "done"), ("code", .int 0),
          ("data", .str (Linger.App.Serve.Base64.encode shownBytes.toUTF8.toList))])
  let capturing ←
    script "capturing"
        (transportFor "bound"
          (s!"  cat {shellQuote welcome} {shellQuote (← file "captured" answerLine)}\n" ++
            "  cat > /dev/null\n"))
  let (captureRc, captureOut, captureErr) ←
    h.naming [s!"bound {capturing}"] (e.cliEnv h.procPath #["capture", "x@bound"])
  expect (captureRc == 0 && captureOut == shownBytes)
      s!"a host's answer on a line of {answerLine.utf8ByteSize} bytes, longer than serve's own cap of {Linger.App.Serve.lineCap} and within {Linger.App.Serve.hostLineCap}, is heard whole ({captureRc}, {captureOut.utf8ByteSize} bytes shown, {captureErr})"
  let zeros :=
    "{\"jsonrpc\":\"2.0\",\"method\":\"x/y\",\"params\":[" ++
      ",".intercalate (List.replicate 32750 "0") ++
      "]}\n"
  let notified ← file "zeros" zeros
  let many ←
    script "many"
        (boundTransport welcome (catTimes notified 192) (← file "answer" killed) log.toString)
  let (manyRc, _, manyErr) ← h.naming [s!"bound {many}"] (e.cliEnv h.procPath #["kill", "x@bound"])
  let manyGrew ← grewKiB log
  expect (manyRc == 0 && manyGrew.any (· < capKiB))
      s!"a command keeps none of the messages a host's serve writes that answer neither its handshake nor its call, 192 notifications of 64 KiB, and reads its answer after them ({manyRc}, {manyGrew} KiB grown, {manyErr})"
  let block := String.join (List.replicate 64 ("".pushn 'x' 65535 ++ "\n"))
  let junk ← file "junk" block
  -- 24 MiB of lines that are no JSON, by half of which a listing may grow: one that read the host's
  -- output whole would grow by all of them, and a loaded host can write them in a listing's patience
  let junkTimes := 6
  let junkBytes := junkTimes * block.utf8ByteSize
  let listing ←
    script "listing"
        (boundTransport welcome (catTimes junk junkTimes)
          (← file "listed" (listLine [[("name", "x"), ("state", "live")]])) log.toString)
  -- a listing whose deadline came before the host had written all it writes, as a loaded host can
  -- make it, lists nothing of the host, and another runs
  let (listRc, listed, listGrew, listings) ←
    h.naming [s!"bound {listing}"] do
        let deadline := (← Os.Shell.monotonicMs) + hangMs
        let mut run ← e.cliEnv h.procPath #["ls", "-r", "--porcelain"]
        let mut grew ← grewKiB log
        let mut runs := 1
        while
          rowField run.2.1 "x@bound" "state" != some "live" &&
            (← Os.Shell.monotonicMs) < deadline do
          run ← e.cliEnv h.procPath #["ls", "-r", "--porcelain"]
          grew ← grewKiB log
          runs := runs + 1
        return (run.1, run.2.1, grew, runs)
  let listedState := rowField listed "x@bound" "state"
  let listKiB := junkBytes / 2 / 1024
  expect (listRc == 0 && listedState == some "live" && listGrew.any (· < listKiB))
      s!"a listing keeps none of the lines a host's serve writes that are no JSON, {junkBytes / 1048576} MiB of them, and lists the host's sessions after them ({listRc}, {listedState}, {listGrew} KiB grown, under {listKiB}, {listings} listings)"
  let screen :=
    Json.render
        (.obj
          [("jsonrpc", .str "2.0"), ("method", .str "session/output"),
            ("params",
              .obj
                [("data", .str (Linger.App.Serve.Base64.encode "BOUND-SCREEN".toUTF8.toList)),
                  ("subscription", .int 2)])]) ++
      "\n"
  let attaching ←
    script "attaching"
        (boundTransport
          (←
            file "attached"
                (welcomeLine ++ resultLine 2 (.obj [("answer", .str "done"), ("code", .int 0)])))
          endlessLine (← file "screen" ("\n" ++ screen)) log.toString)
  let (painted, attachRc, attachGrew) ←
    h.naming [s!"bound {attaching}"] do
        let c ← e.spawnEnv (h.ptyPath ++ eagerPurgePty) #["attach", "x@bound"] 100 24
        try
          let painted ← c.awaitText (← IO.mkRef ByteArray.empty) (hasText · "BOUND-SCREEN")
          c.detach
          let rc ← c.awaitExit
          return (painted, rc, ← grewKiB log)
        finally
          c.bye (sendDetach := false)
  expect (painted && attachRc == 0 && attachGrew.any (· < overKiB))
      s!"a line a host's serve writes on an attach's stream longer than {Linger.App.Serve.hostLineCap} bytes is no message, of which the attach holds at most that many bytes and none once the line passes them, and the stream after it is shown ({painted}, {attachRc}, {attachGrew} KiB grown, under {overKiB})"
  let noisy ←
    script "noisy"
        (transportFor "noisy"
          ("  echo NOISY-FIRST-WORDS >&2\n" ++ "  i=0\n" ++ "  while [ \"$i\" -lt 2048 ]; do\n" ++
            "    echo 'NOISY-FILLER: a line the transport writes to its standard error' >&2\n" ++
            "    i=$((i + 1))\n" ++
            "  done\n" ++
            "  echo NOISY-LAST-WORDS >&2\n" ++
            "  exit 3\n"))
  let (noisyRc, _, noisyErr) ←
    h.naming [s!"noisy {noisy}"] (e.cliEnv h.procPath #["kill", "x@noisy"])
  expect
      (noisyRc == 1 && has noisyErr "linger: noisy: NOISY-LAST-WORDS" &&
        !has noisyErr "NOISY-FIRST-WORDS" &&
        has noisyErr "no answer from linger serve on 'noisy'")
      s!"a transport that fails having written more than 64 KiB to its standard error is told by the end of what it wrote, line by line, and then that its host did not answer ({noisyRc}, {noisyErr.length} bytes said)"
  let missing := (root / "no-such-transport").toString
  let (missingRc, _, missingErr) ←
    h.naming [s!"missing {missing}"] (e.cliEnv h.procPath #["kill", "x@missing"])
  expect
      (missingRc == 1 &&
        has missingErr
          s!"linger: missing: could not execute '{missing}': No such file or directory" &&
        has missingErr "no answer from linger serve on 'missing'")
      s!"a transport whose program does not exist is told by its path, in the operating system's words, and then that its host did not answer ({missingRc}, {missingErr})"

/-- A command at a host waits for the host's answer, a kill's as long as its session takes to end,
and tells, as a local one does and once, that it waits for it when the host's `serve` writes that it
still works on it (`Effect.pending`), but for a `wait`, which says nothing of a session that runs on:
a fake host shakes hands, writes that notice twice, and answers `done`, once the check saw the
command tell it. -/
private def waitingChecks (e : Env) (h : Hosts) : IO Unit := do
  let root := (System.FilePath.mk e.dir) / "transport"
  let go := root / "waiting.go"
  let pending :=
    (Linger.App.Serve.Effect.line? Linger.App.Serve.Effect.pending).map ExactJSON.Value.render
  let lines := root / "waiting.lines"
  IO.FS.writeFile lines (welcomeLine ++ pending.getD "" ++ "\n" ++ pending.getD "" ++ "\n")
  let answer := root / "waiting.answer"
  IO.FS.writeFile answer (resultLine 2 (.obj [("answer", .str "done"), ("code", .int 0)]))
  let waiting := root / "waiting"
  writeProgram waiting
      ("#!/bin/sh\n" ++ s!"cat {shellQuote lines.toString}\ncat > /dev/null\n" ++
        s!"until [ -e {shellQuote go.toString} ]; do sleep 0.05; done\n" ++
        s!"cat {shellQuote answer.toString}\n")
  h.naming [s!"waiting {waiting}"] do
      let kill ← e.beside #["kill", "x@waiting"] h.procPath
      let told ← kill.says (killWaits "x@waiting")
      IO.FS.writeFile go ""
      let (code, said) ← kill.finish "the kill at a host that still works on it to end"
      expect (told && code == some 0 && (said.splitOn (killWaits "x@waiting")).length == 2)
          s!"a kill at a host that writes that it still works on it says once that it waits for the session, and answers as the host does ({code}, {said.trimAscii})"
      IO.FS.removeFile go
      let line := Linger.App.client.waitingSays "x@waiting" true
      let resize ← e.beside #["resize", "x@waiting", "80", "24"] h.procPath
      let told ← resize.says line
      IO.FS.writeFile go ""
      let (code, said) ← resize.finish "the resize at a host that still works on it to end"
      expect (told && code == some 0 && (said.splitOn line).length == 2)
          s!"a resize at a host that writes that it still works on it says once that it asked the session and waits for it, and answers as the host does ({code}, {said.trimAscii})"
      -- the notices come before the answer, so that the wait has read both once it ends
      let (code, _, said) ← e.cliEnv h.procPath #["wait", "x@waiting"]
      expect (code == 0 && said.isEmpty)
          s!"a wait at a host that writes that it still works on it says nothing of it ({code}, {said.trimAscii})"

/-- Shell lines with which a transport, as it answers, records under the prefix `probe` what it
was started with: where `/proc` tells them, the signals a program it starts blocks and ignores,
which the shell hands on as it was given them, though it ignores SIGQUIT itself, the opt-out of
transparent huge pages that program holds, whether its environment is its parent's, linger's, and
its session and linger's; then the names of the descriptors a program it starts holds, that
program's own among them, its words, its directory, its id, and its process group and linger's. -/
private def probeLines (probe : String) : String :=
  s!"  probe={shellQuote probe}\n" ++ "  if [ -r /proc/self/status ]; then\n" ++
    "    grep -E '^Sig(Blk|Ign):' /proc/self/status > \"$probe.signals\"\n" ++
    "    grep '^THP_enabled:' /proc/self/status > \"$probe.thp\"\n" ++
    "    if cmp -s /proc/$$/environ \"/proc/$PPID/environ\"; then same=yes; else same=no; fi\n" ++
    "    printf '%s\\n' \"$same\" > \"$probe.environment\"\n" ++
    "    { ps -o sid= -p $$; ps -o sid= -p \"$PPID\"; } > \"$probe.session\"\n" ++
    "  fi\n" ++
    "  ls /dev/fd/ > \"$probe.descriptors\"\n" ++
    "  printf '%s\\n' \"$0\" \"$@\" > \"$probe.words\"\n" ++
    "  pwd -P > \"$probe.directory\"\n" ++
    "  printf '%s\\n' \"$$\" > \"$probe.pid\"\n" ++
    "  { ps -o pgid= -p $$; ps -o pgid= -p \"$PPID\"; } > \"$probe.group\"\n"

/-- The lines a transport recorded in the file `what` under the prefix `probe` (`probeLines`),
each trimmed, empty ones left out. -/
private def probed (probe what : String) : IO (List String) := do
  return ((← readText s!"{probe}.{what}").splitOn "\n").filterMap fun line =>
      let line := line.trimAscii.toString
      if line.isEmpty then none else some line

/-- Whether the lines a transport recorded of its signals, `SigBlk` and `SigIgn` as `/proc` writes
them, say that it blocks none and ignores none. -/
private def unmasked (lines : List String) : Bool :=
  lines.length == 2 &&
    lines.all fun line =>
      match line.splitOn ":" with
      | [_, mask] =>
        let mask := mask.trimAscii.toString
        !mask.isEmpty && mask.all (· == '0')
      | _ => false

/-- What a transport sees as it starts, a listing's, which leads a session and process group of its
own, and a command's, which stays in linger's, each through `Command.talk`: linger's words, its
directory and no descriptor but its standard three, and, where `/proc` tells them, linger's
environment, every signal at its default and none blocked, as before linger kept a transport's
pipes itself, but for the SIGPIPE Lean's runtime ignores, which a transport no longer inherits,
and, on a kernel with transparent huge pages, the opt-out of them linger holds cleared. -/
private def startChecks (e : Env) (h : Hosts) : IO Unit := do
  let root := System.FilePath.mk e.dir / "start"
  IO.FS.createDirAll root
  let transport (name answer : String) : IO String := do
    let path := root / name
    IO.FS.writeFile (root / s!"{name}.answer") answer
    writeProgram path
        (transportFor "probe"
          (probeLines path.toString ++
            s!"  cat {shellQuote (root / s!"{name}.answer").toString}\n" ++
            "  cat > /dev/null\n"))
    return path.toString
  let listing ← transport "listing" (welcomeLine ++ listLine [[("name", "x"), ("state", "live")]])
  let command ←
    transport "command"
        (welcomeLine ++ resultLine 2 (.obj [("answer", .str "done"), ("code", .int 0)]))
  let listed ←
    h.naming [s!"probe {listing}"]
        (heldListing e h.procPath #["ls", "-r", "--porcelain"] "probe" [] "probe")
  let (commandRc, _, commandErr) ←
    h.naming [s!"probe {command}"] (e.cliEnv h.procPath #["kill", "x@probe"])
  let here := (← IO.FS.realPath e.home).toString
  let measured ← System.FilePath.pathExists "/proc/self/status"
  let mut portable := listed.held && commandRc == 0
  let mut proc := true
  let mut huge := true
  let mut seen : List String := []
  let mut opted : List (List String) := []
  for (path, isolated) in [(listing, true), (command, false)] do
    let descriptors ← probed path "descriptors"
    let words ← probed path "words"
    let directory ← probed path "directory"
    let pid ← probed path "pid"
    let group ← probed path "group"
    let session ← probed path "session"
    let signals ← probed path "signals"
    let environment ← probed path "environment"
    let grouped :=
      match pid, group with
      | [pid], [own, linger] => if isolated then own == pid && own != linger else own == linger
      | _, _ => false
    let sessioned :=
      match pid, session with
      | [pid], [own, linger] => if isolated then own == pid else own == linger
      | _, _ => false
    portable :=
      portable && words == [path, "linger", "serve"] && descriptors.length == 4 &&
        descriptors.take 3 == ["0", "1", "2"] &&
        directory == [here] &&
        grouped
    proc := proc && unmasked signals && environment == ["yes"] && sessioned
    let thp ← probed path "thp"
    huge := huge && thp == ["THP_enabled:\t1"]
    seen := seen ++ [s!"{descriptors} {group} {session} {signals} {environment}"]
    opted := opted ++ [thp]
  expect portable
      s!"a transport starts with linger's words, in its directory, holding no descriptor but its standard three, a listing's leading a process group of its own and a command's in linger's ({listed.held}, {commandRc}, {commandErr}, {seen}){heldNote [listed]}"
  expectMeasured measured (!measured || proc)
      s!"a transport starts with linger's environment, every signal at its default and none blocked, a listing's in a session of its own and a command's in linger's ({seen})"
  let unshown ← hugePagesUnshown
  expectMeasured unshown.isNone (unshown.isSome || huge)
      s!"a transport starts with the opt-out of transparent huge pages linger holds cleared: \
        THP_enabled 1 ({hugePagesSaid unshown s!"{opted}"})"

/-- A transport that refuses `serve`, exiting 2 as a linger without it does, once it has read the
handshake and written 1 MiB to each of its outputs, as a host's shell that greets at length can: a
transport starts with SIGPIPE at its default, so that it would end by that signal, its refusal
unheard, had linger closed either output before it ended. Linger reads both to their end first,
and hears the refusal, for a command and for `ls -r`. -/
private def pipeChecks (e : Env) (h : Hosts) : IO Unit := do
  let root := System.FilePath.mk e.dir / "pipe"
  IO.FS.createDirAll root
  let loud := root / "loud"
  writeProgram loud
      (transportFor "loud"
        ("  read -r hello\n" ++ s!"  kib={"".pushn 'x' 1023}\n" ++ "  i=0\n" ++
          "  while [ \"$i\" -lt 1024 ]; do\n" ++
          "    printf '%s\\n' \"$kib\"\n" ++
          "    printf '%s\\n' \"$kib\" >&2\n" ++
          "    i=$((i + 1))\n" ++
          "  done\n" ++
          "  exit 2\n"))
  let (killRc, _, killErr) ← h.naming [s!"loud {loud}"] (e.cliEnv h.procPath #["kill", "x@loud"])
  expect (killRc == 1 && has killErr (refused "loud"))
      s!"a transport that refuses serve once it has written 1 MiB to each of its outputs is refused, saying so: linger reads both to their end before its status ({killRc}, {killErr.length} bytes said)"
  -- a listing whose deadline came before the host had written all it writes, as a loaded host can
  -- make it, says only that the host gave no answer, and another runs
  let (listRc, said, listings) ←
    h.naming [s!"loud {loud}"] do
        let deadline := (← Os.Shell.monotonicMs) + hangMs
        let mut run ← e.cliEnv h.procPath #["ls", "-r", "--porcelain"]
        let mut runs := 1
        while !has run.2.2 (refused "loud") && (← Os.Shell.monotonicMs) < deadline do
          run ← e.cliEnv h.procPath #["ls", "-r", "--porcelain"]
          runs := runs + 1
        return (run.1, run.2.2, runs)
  let refused := has said (refused "loud")
  expect (listRc == 1 && refused)
      s!"a transport that refuses serve once it has written 1 MiB to each of its outputs is refused by ls -r, saying so: the listing reads both to their end before its status ({listRc}, {refused}, {listings} listings)"

/-- The remotes file: each line a host and the command that runs linger there, its words never
quoted, and a line with no one meaning refused before any command runs. -/
private def fileChecks (e : Env) (h : Hosts) (remotes : System.FilePath) (query : String)
    (configured : String) : IO Unit := do
  -- a listing waits for each host a bounded time, then says which it missed: held by the far
  -- host's transport once the stalled and the failing hosts have started (`heldListing`), it lists
  -- the far host's answer however long a loaded host takes to start the far linger, and retires
  -- the stalled host's command, which wrote its pid as it started, at its deadline
  let listing ← heldListing e h.procPath #["ls", "-r"] "far" ["slow", "down"] "file"
  let retired ←
    match (← readText (listing.dir / "slow.started")).trimAscii.toString.toNat? with
    | some pid =>
      await s!"process {(UInt32.ofNat pid)} to end" (return !(← Os.Shell.alive (UInt32.ofNat pid)))
    | none =>
      pure false
  let human := listing.out
  let (_, porcelain, _) ← e.cliEnv h.procPath #["ls", "-r", "--porcelain"]
  expect
      (listing.held && listing.code == some 1 && has listing.err (unheard "slow") &&
        has listing.err s!"linger: down: {downSays}" &&
        has listing.err (unheard "down") &&
        !has human "@slow" &&
        !has human "@down" &&
        has human "alpha@far" &&
        sessionsOnly porcelain &&
        !(records porcelain).any
            (fun kv => kv.1 == "name" && (kv.2.endsWith "@slow" || kv.2.endsWith "@down")) &&
        retired)
      s!"a host whose command does not answer within the bounded wait lists nothing, and ls -r says what its command wrote on standard error and that it gave no answer, exits 1 and retires its command ({listing.code}, {listing.err}){heldNote [listing]}"
  IO.FS.writeFile remotes s!"far {query} | extra\n"
  IO.FS.writeFile h.queryLog ""
  let piped ← heldListing e h.procPath #["ls", "-r", "--porcelain"] "far" [] "piped"
  expect
      (piped.held && (← readArgs h.queryLog) == ["|", "extra"] ++ served && piped.code == some 1 &&
        has piped.err (unheard "far"))
      s!"a remotes line's command is every word after its host, a | among them{heldNote [piped]}"
  for (shape, bad) in
    [("HOST COMMAND, then HOST COMMAND", s!"far {query}\nfar {query}"),
      ("a control character in a word", s!"far {query} \x01")] do
    IO.FS.writeFile remotes (bad ++ "\n")
    IO.FS.writeFile h.queryLog ""
    let (listRc, _, listErr) ← e.cliEnv h.procPath #["ls", "-r"]
    let (infoRc, _, infoErr) ← e.cliEnv h.procPath #["ls", "--porcelain", "alpha@far"]
    expect
        (listRc != 0 && has listErr "far" && infoRc != 0 && has infoErr "far" &&
          (← readArgs h.queryLog).isEmpty)
        s!"a remotes file with no one meaning is refused before any command runs: {shape}"
  IO.FS.writeFile remotes configured

/-- Only a nonempty HOME configures hosts, and `ls` reads its options in its row's order. -/
private def homeChecks (e : Env) (h : Hosts) : IO Unit := do
  expect
      (Linger.App.Api.parse ["ls", "-r", "--porcelain"] == some (.list (.every true true)) &&
        Linger.App.Api.parse ["ls", "-r"] == some (.list (.every false true)) &&
        Linger.App.Api.parse ["ls", "--porcelain", "-r"] == none)
      "ls reads -r before --porcelain, in its row's order, and in no other"
  expect
      (Linger.App.Api.parse ["ls", "-r", devHost] == none &&
        Linger.App.Api.parse ["ls", "-r", s!"{devHost},{deadHost}"] == none &&
        Linger.App.Api.parse ["ls", "--porcelain", "--remote"] == none &&
        Linger.App.Api.parse ["ls", "--remote", devHost] == none &&
        Linger.App.Api.parse ["ls", "work", "-r"] == none &&
        Linger.App.Api.parse ["ls", "-r", "--typo"] == none)
      "ls -r takes no host, the remotes file names them, and spells -r one way, takes no names with it and rejects unknown options"
  -- The one home configures hosts (`Paths.home`, `remotesFile_eq_none_iff`): HOME when it is an
  -- absolute path, else the account's, whose file no check reads, so each run here sets HOME.
  -- Decoy files under the working, XDG and temporary directories would run SSH if a fallback
  -- read them where the home has none; world-writable `/tmp` itself is left to the theorem.
  let decoys := (System.FilePath.mk e.dir) / "decoys"
  let home := decoys / "home"
  let bare := decoys / "bare"
  IO.FS.createDirAll bare
  for dir in
    [home / ".config", decoys / "cwd" / ".config", decoys / "xdg", decoys / "tmp" / ".config"] do
    IO.FS.createDirAll (dir / "linger")
    IO.FS.writeFile (dir / "linger" / "remotes") s!"{devHost}\n"
  for (label, value) in [("set", home), ("without a remotes file", bare)] do
    IO.FS.writeFile h.sshLog ""
    let env :=
      h.procPath ++
        #[("HOME", some value.toString), ("XDG_CONFIG_HOME", some (decoys / "xdg").toString),
          ("TMPDIR", some (decoys / "tmp").toString)]
    let cwd := decoys / "cwd"
    if value == home then
      -- held by the configured host's transport until the host has answered (`heldListing`)
      let listed ← heldListing e env #["ls", "-r"] devHost [] "home" (some cwd)
      let ssh ← readArgs h.sshLog
      expect
          (listed.held && listed.code == some 0 && has listed.out "localsess" &&
            ssh.contains devHost &&
            has listed.out s!"alpha@{devHost}")
          s!"ls -r reads the remotes file under a set HOME{heldNote [listed]}"
    else
      -- no host is configured, so no transport runs that could hold the listing
      let listed ←
        outputGuarded
            { cmd := e.bin, args := #["ls", "-r"], cwd := some cwd, env := e.procEnv ++ env }
      let ssh ← readArgs h.sshLog
      expect
          (listed.exitCode == 0 && has listed.stdout "localsess" && ssh.isEmpty &&
            !has listed.stdout s!"@{devHost}")
          s!"ls -r with a HOME {label} reads no other remotes file and runs no SSH"

/-- The file a fake host's transport `name`, under `root`, records its process id in as it starts
(`scripted`). -/
private def pidFile (root : System.FilePath) (name : String) : String :=
  (root / s!"{name}.pid").toString

/-- A fake host's transport, the script `name` under `root`, which records its process id
(`pidFile`) and then runs the shell commands `body`. -/
private def scripted (root : System.FilePath) (name body : String) :
    IO Linger.Target.Remote.Transport := do
  let path := root / name
  writeProgram path
      ("#!/bin/sh\n" ++ s!"printf '%s' \"$$\" > {shellQuote (pidFile root name)}\n" ++ body)
  return { command := [path.toString] }

/-- Whether the fake host's transport `name`, under `root`, recorded its process id and is gone,
reaped (`scripted`). -/
private def scriptEnded (root : System.FilePath) (name : String) : IO Bool := do
  let some pid := (← readText (pidFile root name)).trimAscii.toString.toNat? | return false
  if pid == 0 then
    return false
  return !(← Os.Shell.alive pid.toUInt32)

/-- What a command asked of a host came to, and how long it took, in milliseconds. -/
private def timed (act : IO Linger.App.Remote.Asked) : IO (Linger.App.Remote.Asked × Nat) := do
  let began ← Os.Shell.monotonicMs
  let asked ← act
  return (asked, (← Os.Shell.monotonicMs) - began)

/-- What a command does of a host whose `serve` gives no answer within the wait for it, each call
here waiting two seconds (`Linger.App.Remote.ask`, `Linger.App.Remote.stream`): a kill on a host
that shook hands, reads its call and answers nothing gives up once its wait passed, having written
its call, tells the transport's last words and ends it, well within the bound on a transport's end
(`Linger.App.Remote.endMs`); a send whose call is longer than a pipe holds, on a host that shook
hands and then never reads, gives up writing it at the deadline, having written some of it; a
streamed send gives up on a host that shook hands and never answered its send, having written it;
one on a host that never answered the handshake, and a kill there, give up having written nothing of
their call; and a transport that shares this process's terminal is sent SIGTERM before it is killed,
so that it puts its terminal back. Each transport records its id as it starts, so that the check
sees it ended. -/
private def overdueChecks (e : Env) : IO Unit := do
  let root := System.FilePath.mk e.dir
  let script := scripted root
  let ended := scriptEnded root
  let waitMs := 2000
  let wait : String → Option Nat := fun _ => some waitMs
  -- none of these calls is one whose host's silence linger takes for a lost link
  let dead := Linger.App.Serve.remote.deadMs
  let welcome := root / "welcome"
  IO.FS.writeFile welcome welcomeLine
  let mute ←
    script "mute"
        s!"cat {shellQuote welcome.toString}\necho MUTE-LAST-WORDS >&2\ncat > /dev/null\nexec sleep 600\n"
  let deaf ← script "deaf" s!"cat {shellQuote welcome.toString}\nexec sleep 600\n"
  let unshaking ← script "unshaking" "exec sleep 600\n"
  let welcomer ←
    script "welcomer" s!"cat {shellQuote welcome.toString}\ncat > /dev/null\nexec sleep 600\n"
  let marked := root / "termed"
  let shared ←
    script "shared"
        -- a shell runs its trap at once in a `wait`, and only after a program it runs otherwise
        (s!"trap 'printf termed > {shellQuote marked.toString}; exit 0' TERM\n" ++
          "while :; do sleep 1 < /dev/null > /dev/null 2>&1 & wait $!; done\n")
  let params : ExactJSON.Value := .tableOf [("name", .string "x")]
  let (killed, killMs) ←
    timed (Linger.App.Remote.ask mute false "suite" "session/kill" params wait dead)
  let muteEnded ← ended "mute"
  expect
      (killed.overdue == some ("session/kill", true) && killed.errors == ["MUTE-LAST-WORDS"] &&
        waitMs ≤ killMs &&
        killMs < waitMs + Linger.App.Remote.endMs &&
        muteEnded)
      s!"a kill on a host that shook hands, reads its call and answers nothing gives up once its wait passed, having written its call, tells the transport's last words and ends it ({killed.overdue}, {killed.errors}, {killMs} ms, ended {muteEnded})"
  let big : ExactJSON.Value :=
    .tableOf [("data", .string ("".pushn 'a' 262144)), ("name", .string "x")]
  let (sent, sendMs) ← timed (Linger.App.Remote.ask deaf false "suite" "session/send" big wait dead)
  let deafEnded ← ended "deaf"
  expect
      (sent.overdue == some ("session/send", true) && waitMs ≤ sendMs &&
        sendMs < waitMs + Linger.App.Remote.endMs &&
        deafEnded)
      s!"a send whose call is longer than a pipe holds, on a host that shook hands and then never reads, gives up writing it at the deadline, having written some of it, and ends the transport ({sent.overdue}, {sendMs} ms, ended {deafEnded})"
  let typed ← IO.mkRef [some "typed".toUTF8]
  let read : IO (Option ByteArray) :=
    typed.modifyGet fun
      | chunk :: rest => (chunk, rest)
      | [] => (none, [])
  let (streamed, streamMs) ← timed (Linger.App.Remote.stream welcomer false "suite" "x" read wait)
  let welcomerEnded ← ended "welcomer"
  let (unshaken, unshakenMs) ←
    timed (Linger.App.Remote.stream unshaking false "suite" "x" (pure none) wait)
  let unshakingEnded ← ended "unshaking"
  let (unasked, unaskedMs) ←
    timed (Linger.App.Remote.ask unshaking false "suite" "session/kill" params wait dead)
  expect
      (streamed.overdue == some ("session/send", true) && waitMs ≤ streamMs && welcomerEnded &&
        unshaken.overdue == some ("session/send", false) &&
        waitMs ≤ unshakenMs &&
        unshakingEnded &&
        unasked.overdue == some ("session/kill", false) &&
        waitMs ≤ unaskedMs)
      s!"a streamed send gives up on a host that shook hands and never answered its send, having written it, and it and a kill on one that never answered the handshake, having written nothing of their call ({streamed.overdue}, {streamMs} ms, {unshaken.overdue}, {unshakenMs} ms, {unasked.overdue}, {unaskedMs} ms, ended {welcomerEnded} {unshakingEnded})"
  let (listed, listMs) ←
    timed (Linger.App.Remote.ask shared true "suite" "sessions/list" params wait dead)
  let sharedEnded ← ended "shared"
  let termed := (← readText marked) == "termed"
  expect
      (listed.overdue == some ("sessions/list", false) && termed && sharedEnded &&
        listMs < waitMs + Linger.App.Remote.endGraceMs + Linger.App.Remote.endMs)
      s!"a transport that shares linger's terminal and gave no answer in time is sent SIGTERM before it is killed, so that it puts its terminal back ({listed.overdue}, termed {termed}, ended {sharedEnded}, {listMs} ms)"

/-- What a `wait` does of a host whose link goes quiet as it waits for its answer
(`Serve.remote.deadMs`), each wait here taking a host's silence of `silenceMs`, rather than
`Patience.remoteWaitMs`, for a lost link: on a host that shook hands and then wrote nothing, it
gives up once the host was silent that long, tells the transport's last words and that the host
wrote nothing, ends the transport, and finds the wait late, which exits 124, and a kill given up on
so says that it cannot tell what was done there; on one that writes that it still works on the wait
(`Effect.pending`) more often than that, it is never cut, however long it waits for the answer; and
lines the host wrote before linger looks keep the link, even once the silence passed. Each transport
records its id as it starts, so that the check sees it ended. -/
private def deadChecks (e : Env) : IO Unit := do
  let root := System.FilePath.mk e.dir
  let script := scripted root
  let ended := scriptEnded root
  let silenceMs := 4000
  let dead (ms : Nat) : String → Option Nat := fun method =>
    (Linger.App.Serve.remote.deadMs method).map fun _ => ms
  let answerMs := Linger.App.Serve.remote.answerMs
  let file (name text : String) : IO String := do
    let path := root / name
    IO.FS.writeFile path text
    return shellQuote path.toString
  let pending :=
    (Linger.App.Serve.Effect.line? Linger.App.Serve.Effect.pending).map ExactJSON.Value.render
  let notice := pending.getD "" ++ "\n"
  let answer := resultLine 2 (.obj [("answer", .str "done"), ("code", .int 0)])
  let welcomed ← file "welcome" welcomeLine
  let noticed ← file "notice" notice
  let answered ← file "answer" answer
  -- the welcome, a notice and the answer, written at once, before linger looks for the notice
  let atOnce ← file "at-once" (welcomeLine ++ notice ++ answer)
  let params : ExactJSON.Value := .tableOf [("name", .string "x")]
  let ask (transport : Linger.Target.Remote.Transport) (ms : Nat) (method := "session/wait") :
    IO (Linger.App.Remote.Asked × Nat) :=
    timed (Linger.App.Remote.ask transport false "suite" method params answerMs (dead ms))
  let isDone (asked : Linger.App.Remote.Asked) : Bool :=
    asked.heard matches .answered .done _ && asked.overdue.isNone && !asked.dead
  let silent ←
    script "silent"
        s!"cat {welcomed}\necho SILENT-LAST-WORDS >&2\ncat > /dev/null\nexec sleep 600\n"
  let (lost, lostMs) ← ask silent silenceMs
  let silentEnded ← ended "silent"
  let gaveUp := lost.gaveUp "far"
  let code : Option UInt32 :=
    gaveUp.map fun (found, _) => Linger.App.cli.code (Linger.App.cli.answer found)
  let says := gaveUp.map (·.2)
  expect
      (lost.dead && lost.overdue == some ("session/wait", true) &&
        lost.errors == ["SILENT-LAST-WORDS"] &&
        silenceMs ≤ lostMs &&
        lostMs < silenceMs + Linger.App.Remote.endMs &&
        silentEnded &&
        code == some 124 &&
        says == some ["far: SILENT-LAST-WORDS", Linger.App.Serve.Remote.deadWords "far" false])
      s!"a wait on a host that shook hands and then wrote nothing gives up once it was silent that long, tells the transport's last words and that the host wrote nothing, ends the transport and finds the wait late, which exits 124 ({lost.dead}, {lost.overdue}, {lost.errors}, {lostMs} ms, ended {silentEnded}, {code}, {says})"
  let quiet ← script "quiet" s!"cat {welcomed}\ncat > /dev/null\nexec sleep 600\n"
  let (left, leftMs) ← ask quiet silenceMs "session/kill"
  let untold := Linger.App.cli.code (Linger.App.cli.answer .untold)
  let leftSays :=
    (left.gaveUp "far").map fun (found, says) =>
      (Linger.App.cli.code (Linger.App.cli.answer found), says)
  expect
      (left.dead && silenceMs ≤ leftMs &&
        leftSays == some (untold, [Linger.App.Serve.Remote.deadWords "far" true]))
      s!"a kill on a host that shook hands and then wrote nothing gives up as a wait does, and says that it cannot tell what was done there ({left.dead}, {left.overdue}, {leftMs} ms, {leftSays})"
  let noticing ←
    script "noticing"
        (s!"cat {welcomed}\ncat > /dev/null\n" ++
          s!"for n in 1 2 3 4 5 6 7 8 9 10 11 12; do sleep 0.5; cat {noticed}; done\n" ++
          s!"cat {answered}\n")
  let (kept, keptMs) ← ask noticing silenceMs
  expect (isDone kept && silenceMs ≤ keptMs)
      s!"a wait on a host that writes that it still works on the wait more often than its silence is never cut, however long it waits for the answer ({kept.dead}, {kept.overdue}, {keptMs} ms)"
  let ready ← script "ready" s!"cat {atOnce}\ncat > /dev/null\n"
  let (read, _) ← ask ready 0
  expect (isDone read)
      s!"a wait reads the lines its host wrote before it looks, even once the silence passed, and keeps the link ({read.dead}, {read.overdue})"

/-- What a pipe holds of typed bytes as the lines that carry them (`Serve.Remote.forwarded`), at
most: base64's three bytes in four of the 64 KiB a pipe holds. What a host's transport took whole
and its `serve` never read is no byte an attach tells of, and no more than this. -/
private def pipeTyped : Nat := 65536 * 3 / 4

/-- A paste of `size` bytes for the checks of what an attach on `name@host` types, in an order that
shows a byte lost, moved or come twice, none of them the marker that ends what a far program read
(`readOf`). -/
private def pasteOf (size : Nat) : ByteArray :=
  ByteArray.mk ((Array.range size).map fun i => UInt8.ofNat (0x21 + i % 89))

/-- Shell lines with which a transport of the checks (`fakeTransport`) answers as its host does and
lets through the host's welcome alone until the file `go` is there: the host's `serve` lets an
attach in, and the attach does not hear of it until a check says so. What holds the lines back ends
once the transport is gone, as the programs of a transport that was ended do. -/
private def gateLines (go : String) : String :=
  "answer \"$@\" | {\n" ++ "  IFS= read -r welcome\n" ++ "  printf '%s\\n' \"$welcome\"\n" ++
    s!"  until [ -e {shellQuote go} ] || ! kill -0 $$ 2>/dev/null; do sleep 0.05; done\n" ++
    "  exec cat\n" ++
    "}\n" ++
    "exit\n"

/-- Shell lines with which a transport of the checks (`fakeTransport`) writes its process id, which
the far `serve` it becomes keeps, to the file `path`, by rename, so that one that is there is
whole. -/
def pidLines (path : String) : String :=
  s!"echo $$ > {shellQuote path}.tmp && mv {shellQuote path}.tmp {shellQuote path}\n"

/-- How many bytes typed for `target`, a session at a host, an attach whose terminal showed `said`
told were not sent (`Linger.App.client.unsentSays`), none when it told of none. -/
private def toldUnsent (target : String) (said : ByteArray) : Option Nat :=
  let text := String.ofList ((said.data.toList.filter (· < 0x80)).map fun b => Char.ofNat b.toNat)
  (text.splitOn "linger: ").findSome? fun line =>
    ((line.splitOn " ").head?.bind String.toNat?).filter fun n =>
      has line (Linger.App.client.unsentSays target n)

/-- What the program of the far session `name`, which writes what it reads to the file `got`, read
of an attach that is gone from the session, once it read the `owed` bytes it is to read of it at
least: a marker typed at its keyboard then (`send`), which is no byte of a paste (`pasteOf`), ends
what the program read of the attach, and all before the marker is that. None where the session keeps
a client, or where the marker is not the last byte its program read. -/
private def readOf (far : Env) (name got : String) (owed : Nat) : IO (Option ByteArray) := do
  let read : IO ByteArray := return (← (IO.FS.readBinFile got).toBaseIO).toOption.getD .empty
  unless ← far.awaitClients name 0 do
    return none
  discard <| await s!"the program of {name} to read {owed} bytes" (return owed ≤ (← read).size)
  let (sent, _, _) ← far.cli #["send", name, "~"]
  let marked ←
    await s!"the program of {name} to read the marker typed after its attach" do
        return (← read).data.back? == some 0x7E
  unless sent == 0 && marked do
    return none
  let bytes ← read
  return some (bytes.extract 0 (bytes.size - 1))

/-- Where the checks of what an attach on `name@host` types run (`relayChecks`): a linger here
whose home, and so whose remotes file, is their own, since the suite's other checks rewrite theirs
as they run (`Hosts.naming`), and a far linger of their own, which each host's transport, a script
a check writes, runs. -/
private structure Relayed where
  /-- The linger here. -/
  here : Env
  /-- The far linger's namespace. -/
  far : Env

/-- The transport of the host `host`, the script the remotes file names for it. -/
private def Relayed.via (r : Relayed) (host : String) : String := s!"{r.here.dir}/{host}.via"

/-- Write the transport of the host `host`, which runs the far linger once it ran the shell lines
`first` (`fakeTransport`). -/
private def Relayed.reach (r : Relayed) (host : String) (first : String := "") : IO Unit :=
  writeProgram (r.via host) (fakeTransport r.here.bin s!"{r.via host}.log" r.far.dir first)

/-- Start the far session `name`, whose program writes what it reads, its terminal raw, to the file
`got`: whether it runs. -/
private def Relayed.reader (r : Relayed) (name got : String) : IO Bool := do
  let (started, _, _) ←
    r.far.cli
        #["start", name, "/bin/sh", "-c",
          s!"stty raw -echo; echo {name}-ready; exec cat > {shellQuote got}"]
  return started == 0 && (← r.far.awaitCapture name s!"{name}-ready")

/-- The id of the far `serve` the transport of a host became, which the transport wrote to the file
`path` (`pidLines`). -/
def servedBy (path : String) : IO UInt32 := do
  let some pid := (← readText path).trimAscii.toString.toNat?
    | throw (IO.userError s!"a host's transport wrote no id to {path}")
  return pid.toUInt32

/-- Stop the far `serve` whose id is `serve`, one of the suite's own (`Env.signalOwn`): whether it
stopped. -/
private def Relayed.halt (r : Relayed) (serve : UInt32) : IO Bool := do
  if ← r.here.signalOwn serve Os.Shell.sigstop then
    await s!"the far serve {serve} to stop" (stopped serve)
  else
    pure false

/-- What is typed at an attach on `name@host` before its host let it in, by a person who left before
the host did, is typed at the far program once the host lets the attach in, whole and in order, and
none of it is told as unsent: the attach's terminal was handed back, and the far program had read
nothing, when the host's answer came. The host lets the attach in, as its transport holds the answer
(`gateLines`), once the check says so, within the bound on a bridge's end (`Remote.endMs`); a play
whose host was heard later than that, which tells what it did not type, is played again
(`inTime`). -/
private def gatedChecks (r : Relayed) : IO Unit :=
  inTime fun play tell => do
    let name := s!"gated{play}"
    let host := s!"gate{play}"
    let target := s!"{name}@{host}"
    let got := s!"{r.far.dir}/{name}.typed"
    let go := s!"{r.via host}.go"
    r.reach host (gateLines go)
    let paste := pasteOf 3000
    let reads ← r.reader name got
    let c ← r.here.spawnEnv #[] #["attach", target] 100 24
    try
      let raw ←
        await s!"the attach on {target} to make its terminal raw"
            (return (← Os.Shell.echoOf c.fd) == some false)
      let typed ← c.put paste s!"the attach on {target} to take what is typed before it is let in"
      c.detach
      let back ←
        await s!"the attach on {target} to hand its terminal back"
            (return (← Os.Shell.echoOf c.fd) == some true)
      -- the path: the person left, and the far program, whose host's answer waits, read nothing
      let unread := ((← (IO.FS.readBinFile got).toBaseIO).toOption.getD .empty).isEmpty
      IO.FS.writeFile go ""
      let said ←
        drainToEnd c.fd s!"the attach on {target} to end" (ms := Linger.App.Remote.endMs + hangMs)
      let code ← c.awaitExit s!"the attach on {target} to exit"
      let told := (toldUnsent target said).getD 0
      let read ← readOf r.far name got (paste.size - told)
      let exact :=
        read.any fun read => read == paste.extract 0 read.size && read.size + told == paste.size
      tell (read == some paste) (reads && raw && typed && back && unread && code == 0 && exact)
          (expect ·
            s!"what is typed at an attach on name@host before its host lets it in, by a person \
              who left before the host did, is typed at the far program, whole and in order, once \
              the host lets the attach in ({reads}, {raw}, {typed}, {back}, unread then {unread}; \
              exit {code}, told unsent {told}, the far program read {read.map (·.size)} of \
              {paste.size}, each byte typed there or told: {exact})")
    finally
      IO.FS.writeFile go ""
      c.bye (sendDetach := false)
      r.far.killAll #[name]

/-- An attach on `name@host` whose host never lets it in waits for it, once its person left, as long
as a bridge's end lasts (`Remote.endMs`) and no longer than that and a client's leaving
(`Attach.leaveMs`), and tells that all that was typed was not sent, none of which the far program
read. A play that only lasted longer is played again (`inTime`). -/
private def shutChecks (r : Relayed) : IO Unit :=
  inTime fun play tell => do
    let name := s!"ungated{play}"
    let host := s!"shut{play}"
    let target := s!"{name}@{host}"
    let got := s!"{r.far.dir}/{name}.typed"
    let go := s!"{r.via host}.go"
    r.reach host (gateLines go)
    let paste := pasteOf 3000
    let reads ← r.reader name got
    let c ← r.here.spawnEnv #[] #["attach", target] 100 24
    try
      let raw ←
        await s!"the attach on {target} to make its terminal raw"
            (return (← Os.Shell.echoOf c.fd) == some false)
      let typed ← c.put paste s!"the attach on {target} to take what is typed before it is let in"
      let since ← Os.Shell.monotonicMs
      c.detach
      let back ←
        await s!"the attach on {target} to hand its terminal back"
            (return (← Os.Shell.echoOf c.fd) == some true)
      let said ←
        drainToEnd c.fd s!"the attach on {target} to end" (ms :=
            Linger.Session.Attach.leaveMs + Linger.App.Remote.endMs + hangMs)
      let code ← c.awaitExit s!"the attach on {target} to exit"
      let stayed := (← Os.Shell.monotonicMs) - since
      let told := toldUnsent target said
      let read ← readOf r.far name got 0
      tell (stayed < Linger.App.Remote.endMs + Linger.Session.Attach.leaveMs)
          (reads && raw && typed && back && code == 0 && told == some paste.size &&
            read == some .empty &&
            Linger.App.Remote.endMs ≤ stayed)
          (expect ·
            s!"an attach on name@host whose host never lets it in waits for it as long as a \
              bridge's end lasts once its person left, no longer than that and a client's \
              leaving, and tells that all that was typed was not sent, none of which the far \
              program read ({reads}, {raw}, {typed}, {back}; exit {code} after {stayed} ms, told \
              unsent {told} of {paste.size}, the far program read {read.map (·.size)})")
    finally
      IO.FS.writeFile go ""
      c.bye (sendDetach := false)
      r.far.killAll #[name]

/-- An attach on `name@host` whose host takes nothing more, its `serve` stopped, left by its person
with a paste on its way, waits for the host as long as a bridge's end lasts (`Remote.endMs`) and no
longer than that and a client's leaving (`Attach.leaveMs`), and tells of what was typed that the
host did not take: all of the paste but what the transport's pipe took (`pipeTyped`), none of which
the far program read. A play that only lasted longer is played again (`inTime`). -/
private def stuckChecks (r : Relayed) : IO Unit :=
  inTime fun play tell => do
    let name := s!"left{play}"
    let host := s!"stuck{play}"
    let target := s!"{name}@{host}"
    let got := s!"{r.far.dir}/{name}.typed"
    let pid := s!"{r.via host}.pid"
    r.reach host (pidLines pid)
    let paste := pasteOf 100000
    let reads ← r.reader name got
    let c ← r.here.spawnEnv #[] #["attach", target] 100 24
    try
      let painted ← c.awaitText (← IO.mkRef ByteArray.empty) (hasText · s!"{name}-ready")
      let serve ← servedBy pid
      try
        let halted ← r.halt serve
        let pasted ← c.put paste s!"the attach on {target} to take a paste"
        let since ← Os.Shell.monotonicMs
        c.detach
        let said ←
          drainToEnd c.fd s!"the attach on {target} to end" (ms :=
              Linger.Session.Attach.leaveMs + Linger.App.Remote.endMs + hangMs)
        let code ← c.awaitExit s!"the attach on {target} to exit"
        let stayed := (← Os.Shell.monotonicMs) - since
        let told := toldUnsent target said
        let read ← readOf r.far name got 0
        tell (stayed < Linger.App.Remote.endMs + Linger.Session.Attach.leaveMs)
            (reads && painted && halted && pasted && code == 0 &&
              (told.any fun told => paste.size ≤ told + pipeTyped && told ≤ paste.size) &&
              read == some .empty &&
              Linger.App.Remote.endMs ≤ stayed)
            (expect ·
              s!"an attach on name@host whose host takes nothing more, left by its person, waits \
                for the host as long as a bridge's end lasts, no longer than that and a client's \
                leaving, and tells of what was typed that the host did not take, all but what its \
                transport's pipe took, none of which the far program read ({reads}, {painted}, \
                {halted}, {pasted}; exit {code} after {stayed} ms, told unsent {told} of \
                {paste.size}, the far program read {read.map (·.size)})")
      finally
        discard <| r.here.signalOwn serve Os.Shell.sigcont
    finally
      c.bye (sendDetach := false)
      r.far.killAll #[name]

/-- An attach on `name@host` whose transport dies while the attach holds a paste back, its host's
`serve` having read nothing of it, ends sooner than a client's leaving lasts (`Attach.leaveMs`),
since the relay ends its client's line, and tells of all its terminal took of the paste but what
the transport's pipe took (`pipeTyped`), none of which the far program read. It says that its
connection to the host is lost (`Remote.lost`) and exits 1, as an attach here that lost its session
does, though its host let it in and answered so. The transport is the far `serve` itself, which the
check kills. A play that only lasted longer is played again (`inTime`). -/
private def lostChecks (r : Relayed) : IO Unit :=
  inTime fun play tell => do
    let name := s!"cut{play}"
    let host := s!"lost{play}"
    let target := s!"{name}@{host}"
    let got := s!"{r.far.dir}/{name}.typed"
    let pid := s!"{r.via host}.pid"
    r.reach host (pidLines pid)
    -- more than the attach, its line, its bridge and the transport's pipe keep
    let paste := pasteOf (4 * Linger.Session.Attach.holdCap)
    let reads ← r.reader name got
    let c ← r.here.spawnEnv #[] #["attach", target] 100 24
    try
      let painted ← c.awaitText (← IO.mkRef ByteArray.empty) (hasText · s!"{name}-ready")
      let serve ← servedBy pid
      try
        let halted ← r.halt serve
        let took ← IO.mkRef 0
        let kept ←
          await s!"the attach on {target} to take what it holds of a paste" do
              let before ← took.get
              let more ← c.fill (paste.extract before paste.size) 1000
              took.set (before + more)
              return Linger.Session.Attach.holdCap ≤ before + more
        let held ← took.get
        let since ← Os.Shell.monotonicMs
        -- the path: the transport dies with the paste held back
        let killed ← r.here.signalOwn serve Os.Shell.sigkill
        let said ←
          drainToEnd c.fd s!"the attach on {target} to end" (ms :=
              Linger.Session.Attach.leaveMs + Linger.App.Remote.endMs + hangMs)
        let code ← c.awaitExit s!"the attach on {target} to exit"
        let stayed := (← Os.Shell.monotonicMs) - since
        let told := toldUnsent target said
        let mourned := hasText said Linger.App.Remote.lost
        let read ← readOf r.far name got 0
        tell (stayed < Linger.Session.Attach.leaveMs)
            (reads && painted && halted && kept && held < paste.size && killed && mourned &&
              code == 1 &&
              (told.any fun told => held ≤ told + pipeTyped && told ≤ held) &&
              read == some .empty)
            (expect ·
              s!"an attach on name@host whose transport dies while it holds a paste back ends, \
                sooner than a client's leaving lasts, saying that its connection to the host is \
                lost and exiting 1, as an attach that lost its session does, and tells of all its \
                terminal took of the paste but what the transport's pipe took, none of which the \
                far program read ({reads}, {painted}, {halted}, {kept}, {killed}; said so \
                {mourned}, exit {code} after {stayed} ms, told unsent {told} of the {held} its \
                terminal took, the far program read {read.map (·.size)})")
      finally
        discard <| r.here.signalOwn serve Os.Shell.sigcont
    finally
      c.bye (sendDetach := false)
      r.far.killAll #[name]

/-- An attach on `name@host` that types to a far session with no keyboard, here one whose keyboard's
file is gone, which took a line until then, is refused as the terminal's attach is on that host, in
its words (`Api.noKeyboard`) and with its status, and the far session keeps no client of either; and
one that does not type, `--read-only`, is let in and shows the session. -/
private def unkeyedChecks (r : Relayed) : IO Unit := do
  let name := "unkeyed"
  let host := "plain"
  let target := s!"{name}@{host}"
  let words := Linger.App.Api.noKeyboard name
  r.reach host
  let (started, _, _) ←
    r.far.cli #["start", name, "/bin/sh", "-c", "echo UNKEYED-$((6*7)); exec sleep 600"]
  try
    let up ← r.far.awaitCapture name "UNKEYED-42"
    -- the path: the file removed is the far session's keyboard, which took a line until then
    let took := (← (r.far.line name >>= Os.Shell.close).toBaseIO).toOption.isSome
    IO.FS.removeFile s!"{r.far.dir}/{name}.keys"
    -- whether an attach said the words of the refusal, and its status once it did: one that is
    -- let in runs on, and is not waited for
    let refusal (c : Verify.Harness.Client) (what : String) : IO (Bool × Int64) := do
      try
        let said ←
          c.awaitText (← IO.mkRef ByteArray.empty) (hasText · words) (what :=
              s!"{what} to be refused")
        return (said,
            ←
              if said then
                c.awaitExit s!"{what} to exit"
              else
                pure (-1))
      finally
        c.bye (sendDetach := false)
    let (thereSaid, thereCode) ←
      refusal (← r.far.spawn #["attach", name]) s!"the attach of {name} on its host"
    let (hereSaid, hereCode) ←
      refusal (← r.here.spawnEnv #[] #["attach", target] 100 24) s!"the attach on {target}"
    let kept := (← r.far.info name "clients") == some "0"
    let watcher ← r.here.spawnEnv #[] #["attach", "--read-only", target] 100 24
    let (shown, left) ←
      try
        let shown ← watcher.awaitNeedle "UNKEYED-42"
        watcher.detach
        pure (shown, ← watcher.awaitExit s!"the watcher on {target} to exit")
      finally
        watcher.bye (sendDetach := false)
    expect
        (started == 0 && up && took && thereSaid && thereCode == 1 && hereSaid &&
          hereCode == thereCode &&
          kept &&
          shown &&
          left == 0)
        s!"an attach on name@host that types to a far session with no keyboard, {name}.keys \
          removed there, is refused as the terminal's attach is on that host, in its words and \
          with its status, and a read-only one shows the session ({started}, {up}, took a line \
          {took}; there {thereSaid}, exit {thereCode}; here {hereSaid}, exit {hereCode}; {kept}, \
          {shown}, watcher {left})"
  finally
    r.far.killAll #[name]

/-- What is typed at an attach on `name@host` is written its host or told (`remote_typed_told`), of
hosts whose transports the checks hold, and such an attach is refused where the terminal's is: what
was typed before a host let the attach in (`gatedChecks`) or never did (`shutChecks`), a leave while
the host takes nothing (`stuckChecks`), a transport that dies under a paste (`lostChecks`) and a far
session with no keyboard (`unkeyedChecks`). The checks have a home, and so a remotes file, of their
own, which names each host a play of them reaches, and a far linger of their own (`Relayed`). -/
private def relayChecks (e : Env) : IO Unit := do
  let root := System.FilePath.mk e.dir
  let here ← Env.at e.bin e.dir (root / "home").toString
  let r : Relayed := { here, far := { here with dir := (root / "far").toString } }
  makeClosed r.far.dir
  let hosts :=
    "plain" ::
      (List.range 5).flatMap fun play =>
        [s!"gate{play}", s!"shut{play}", s!"stuck{play}", s!"lost{play}"]
  let config := root / "home" / ".config" / "linger"
  IO.FS.createDirAll config
  IO.FS.writeFile (config / "remotes")
      (String.intercalate "\n" (hosts.map fun host => s!"{host} {r.via host}") ++ "\n")
  gatedChecks r
  shutChecks r
  stuckChecks r
  lostChecks r
  unkeyedChecks r

/-- The checks of the suite's hosts: a fake `ssh` and a far linger on `PATH`, a `HOME` of the
suite's own, so no check reads the user's remotes file, and the far linger also reached through the
command a remotes file names. -/
private def hostChecks (e : Env) : IO Unit := do
  let root := System.FilePath.mk e.dir
  let fakebin := root / "fakebin"
  let home := root / "home"
  let transport := root / "transport"
  let far : Env := { e with dir := (root / "far").toString }
  for dir in [fakebin, home / ".config" / "linger", transport] do
    IO.FS.createDirAll dir
  makeClosed far.dir
  let script (path : System.FilePath) (body : String) : IO String := do
    writeProgram path body
    return path.toString
  let sshLog := root / "ssh.log"
  let evil := root / "evil.json"
  IO.FS.writeFile evil evilLines
  let spelledFile := root / "spelled.json"
  IO.FS.writeFile spelledFile spelledLines
  let prior := root / "prior.json"
  IO.FS.writeFile prior priorLines
  let priorInput := root / "prior.in"
  discard <|
      script (fakebin / "ssh")
        (fakeSsh sshLog.toString evil.toString spelledFile.toString prior.toString
          priorInput.toString)
  discard <| script (fakebin / "linger") (farLinger e.bin far.dir)
  let queryLog := transport / "query.log"
  let olderLog := transport / "older.log"
  let query ←
    script (transport / "query")
        (fakeTransport e.bin queryLog.toString far.dir ("host=far\n" ++ holdLines))
  let older ← script (transport / "older") (olderLinger olderLog.toString)
  let stall ← script (transport / "stall") (transportFor "slow" "  exec sleep 600\n")
  let failing ←
    script (transport / "failing") (transportFor "down" s!"  echo '{downSays}' >&2\n  exit 3\n")
  let remotes := home / ".config" / "linger" / "remotes"
  let configured :=
    String.intercalate "\n"
        ["# the remote suite's hosts", "", s!"far {query}", s!"old\t{older}", s!"slow {stall}",
          s!"  down {failing}  ", devHost] ++
      "\n"
  IO.FS.writeFile remotes configured
  let newPath := s!"{fakebin}:{(← IO.getEnv "PATH").getD "/usr/bin:/bin"}"
  let hosts : Hosts :=
    { far, procPath := #[("PATH", some newPath), ("HOME", some home.toString)],
      ptyPath := #[s!"PATH={newPath}", s!"HOME={home}"], sshLog, queryLog, olderLog, priorInput,
      remotes, configured, older }
  e.typeInEnv hosts.procPath "localsess" #["echo local-content"]
  let (alphaRc, _, _) ← far.cli #["start", "alpha", "sleep", "600"]
  try
    expect (alphaRc == 0) "the far linger starts a session of its own"
    listingChecks e hosts
    verbChecks e hosts
    attachChecks e hosts
    offerChecks e hosts
    serveChecks e hosts
    burstChecks e hosts
    heldChecks e hosts
    floorChecks e hosts
    refusalChecks e hosts
    boundChecks e hosts
    waitingChecks e hosts
    startChecks e hosts
    pipeChecks e hosts
    fileChecks e hosts remotes query configured
    homeChecks e hosts
  finally
    e.killAll #["localsess"]
    far.killAll
        #["alpha", "work", "moved", "ends", "rs", "sink", "term", "made", "--read-only", "entered",
          "idle", "served"]

/-- The hermetic remote suite: the checks of its hosts (`hostChecks`), and beside them
(`together`) the discovery checks, which wait out the deadline of hosts that never answer, the
checks of hosts that give no answer in time (`overdueChecks`), those of hosts whose link goes
quiet as a wait waits (`deadChecks`) and those of what an attach on `name@host` types, which wait
out a bridge's end (`relayChecks`), each in a directory of their own (`Env.apart`). -/
def run : IO UInt32 :=
  Env.suite "remote" fun e => do
    let discovery ← e.apart "discovery"
    let overdue ← e.apart "overdue"
    let dead ← e.apart "dead"
    let relayed ← e.apart "relayed"
    together
        [discoveryChecks discovery, hostChecks e, overdueChecks overdue, deadChecks dead,
          relayChecks relayed]

end Linger.Target.Suites.Remote
