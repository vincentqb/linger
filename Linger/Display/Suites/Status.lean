module

public import Verify.Harness
import Linger.App.CoreCode.Client
import Linger.Session.CoreCode.Record

public section

/-! # Linger.Display.Suites.Status — the status column, the unread mechanism end to end

`unseen` is a property of the SESSION — new lines entered its history while nobody was
watching — so the two transitions that matter are: attaching marks a session seen, and lines
that enter the history while detached mark it unread again; this pins them against the
rendered porcelain rather than against the internals. A session is `⣷` only while its program
declares progress (`checkDeclared`), and a line rewritten in place or a title adds no line
(`checkRedraw`). An ask is the same kind of property: a bell or a
notification with nobody watching makes the session list `⚑`, first, until someone looks
(`checkAsks`). The two are a row's first column and what the session is its second, each
read from its own signals (`checkColumns`).

The comparisons are against the `Status` constructors (through `Env.status`, which
reads `Listing.statusOf`) and against `Status.mark` and `Status.icon` themselves, so renaming
one is a compile error rather than an assertion passing against a column that no longer exists.
`Linger.Session.Suites.Watch` covers the one transition this suite never exercises:
`linger attach --read-only` also marks a session seen. -/

namespace Linger.Display.Suites.Status

open Verify.Harness
open Linger.Display.Status (Status Attention icon)

/-- `linger ls --summary` against `waiting`'s state dir, under `hangMs`, which only a hang
outlasts: the exit code (`none` once it had to be killed), elapsed milliseconds and stdout. -/
private def summaryWithin (waiting : Env) : IO (Option UInt32 × Nat × String) := do
  let start ← Os.Shell.monotonicMs
  let command ←
    launch
        (spawnGuarded
          { cmd := waiting.bin, args := #["ls", "--summary"], env := waiting.procEnv,
            stdout := .piped, stderr := .null })
  let code ← waitOrKill command hangMs
  if code.isNone then
    hung "ls --summary to end"
  return (code, (← Os.Shell.monotonicMs) - start, ← command.stdout.readToEnd)

/-- The reply window `ls --summary` gives its peers, all of them together, in milliseconds:
linger's client's `summaryMs`, the hang bound (`patient`). -/
def summaryWindowMs : Nat := Linger.App.client.summaryMs

/-- How many peers never answer in `deadlineRun`: forty, so that a summary that waited out the
reply window once per peer would take forty windows. -/
def stalledPeers : Nat := 40

/-- `summaryWithin` against fresh fake daemons at the sockets `names` in `waiting`'s state dir:
`ready` answers, and the rest send a plausible partial reply and never finish it. A fake daemon
ends after two conversations, so each summary gets its own, at the paths the previous ones left. -/
private def summaryAmong (waiting : Env) (names : Array String) (ready : String) :
    IO (Option UInt32 × Nat × String) := do
  let self ← IO.appPath
  for name in names do
    for path in [s!"{waiting.dir}/{name}.sock", s!"{waiting.dir}/{name}.ready"] do
      if ← System.FilePath.pathExists path then
        IO.FS.removeFile path
  let servers : Array (IO.Process.Child { stdout := .null, stderr := .null }) ←
    names.mapM fun name =>
        launch
          (IO.Process.spawn
            { cmd := self.toString,
              args :=
                #["--info-server", s!"{waiting.dir}/{name}.sock", s!"{waiting.dir}/{name}.ready",
                  if name == ready then "unread-info" else "timeout"],
              stdout := .null, stderr := .null })
  try
    for name in names do
      unless
        ←
          await s!"{waiting.dir}/{name}.ready to exist"
              (System.FilePath.pathExists s!"{waiting.dir}/{name}.ready") do
        throw (IO.userError s!"status info server {name} did not become ready")
    summaryWithin waiting
  finally
    for server in servers do
      reapOrKill server 0

/-- What one summary among stalled peers gave (`deadlineRun`): its exit code, `none` once it had to
be killed, the milliseconds it took, what it printed, and whether every peer's socket was still
in place after it. -/
structure DeadlineRun where
  /-- The summary's exit code, `none` once it had to be killed. -/
  code : Option UInt32
  /-- The milliseconds from its spawn to its end. -/
  ms : Nat
  /-- What it printed. -/
  output : String
  /-- Whether every peer's socket was still in place after it. -/
  retained : Bool

/-- One `ls --summary` among `stalledPeers` peers that never answer and one that does, in a fresh
state directory `slug` below `e`'s. Four stalled peers are fake daemons that send a plausible
partial reply and never finish it; the rest are listeners that never accept, whose connections
the kernel queues. The responsive peer sorts after the four, so a summary that waited for each
peer in turn would reach it only after four reply windows, and would end only after
`stalledPeers` of them, past the hang guard; one that asked them one at a time within one shared
window would never count it, since the first takes the whole window. -/
def deadlineRun (e : Env) (slug : String) : IO DeadlineRun := do
  let waiting := { e with dir := s!"{e.dir}/{slug}" }
  makeClosed waiting.dir
  let unfinished := #["first", "second", "third", "fourth"]
  let ready := "zz-ready"
  -- `zz-ready` sorts before `zzz-…`, and after the four unfinished peers.
  let quiet :=
    (List.range (stalledPeers - unfinished.size)).toArray.map fun i =>
      s!"zzz-{if i < 10 then "0" else ""}{i}"
  let listeners ← IO.mkRef (#[] : Array UInt32)
  try
    for name in quiet do
      listeners.modify (·.push (← Os.Shell.unixListen s!"{waiting.dir}/{name}.sock"))
    let (code, ms, output) ← summaryAmong waiting (unfinished.push ready) ready
    let retained ←
      (unfinished.push ready ++ quiet).allM fun name =>
          System.FilePath.pathExists s!"{waiting.dir}/{name}.sock"
    return { code, ms, output, retained }
  finally
    for listener in ← listeners.get do
      Os.Shell.close listener

/-- Stalled sockets precede a responsive peer and follow it (`deadlineRun`): the summary ends, under
the hang guard, counts none of the stalled peers, which no load makes answer, and leaves every
peer's socket in place. That it ends within one shared window rather than one per peer, and counts
the responsive peer, which answers within that window only when the host lets it, are costs of
time: `Linger.Session.Suites.Perf`'s. -/
def checkDeadline (e : Env) : IO Unit := do
  let run ← deadlineRun e "waiting"
  let counted := Linger.Display.Status.summary [.unread] ++ "\n"
  expect (run.code == some 0 && (run.output == "" || run.output == counted))
      s!"a summary among {stalledPeers} stalled peers ends and counts none of them \
        ({run.output.trimAscii})"
  expect run.retained "prompt leaves unanswered peers' sockets in place"

/-- Fill a listener without accepting. A reply timeout cannot help a blocking
connect here; the sampling command must decline the connection promptly. Nonblocking
connects fill the queue without timing: each one is queued until the queue is full, and the
next is refused at once, so the fixture knows it is full rather than guessing from a connect
that is slow. A summary that connected blocking would wait until this check closes the
listener, past `hangMs`. -/
def checkBacklog (e : Env) : IO Unit := do
  let waiting := { e with dir := s!"{e.dir}/backlog" }
  makeClosed waiting.dir
  let path := s!"{waiting.dir}/full.sock"
  let listener ← Os.Shell.unixListen path
  let queued ← IO.mkRef (#[] : Array UInt32)
  try
    let mut refused := false
    for _ in List.range 1024 do
      match ← Os.Shell.unixConnect path true with
      | .ok fd =>
        queued.modify (·.push fd)
      | .error _ =>
        refused := true
        break
    let held := (← queued.get).size
    let (code, elapsed, output) ← summaryWithin waiting
    expect (refused && held > 0)
        s!"fixture fills the pending Unix connection queue ({held} queued, then refused)"
    expect (code == some 0) s!"prompt does not wait for a full Unix connection queue ({elapsed} ms)"
    expect (output == "") "a busy connection, which cannot answer, counts no attention"
    expect (← System.FilePath.pathExists path)
        "prompt retains a busy listener without claiming its name lock"
  finally
    Os.Shell.close listener
    for fd in ← queued.get do
      Os.Shell.close fd

/-- Whether `linger ls --summary` comes to print `expected`, under the hang guard: a daemon writes
what it sees to its name's end record on a thread of its own, a moment after it sees it. -/
private def summaryBecomes (e : Env) (expected : String) : IO Bool :=
  await s!"ls --summary to print {expected}" do
    let (code, text, _) ← e.cli #["ls", "--summary"]
    return code == 0 && text == expected

/-- The mark a session whose program asks for you lists with. -/
private def asksGlyph : String := String.singleton (Linger.Display.Status.mark .asked)

/-- The porcelain name of that attention. -/
private def asksName : String := Linger.Display.Status.attentionName .asked

/-- The row of session `name` in a plain `linger ls` in which its daemon answered (`Env.rows`), or
`""` when none lists it. -/
private def rowOf (e : Env) (name : String) : IO String := do
  let rows ← e.rows [name]
  return (rows.find? fun row => rowName row == name).getD ""

/-- Whether session `name`'s history comes to show `marker`, under the hang guard: what its program
printed before the marker has reached its daemon. Reading the history is an export, not a look,
so it leaves an ask as it was. -/
private def printed (e : Env) (name marker : String) : IO Bool :=
  await s!"capture of {name} to show {marker}"
    (return has (← e.out #["capture", "--history", name]) marker)

/-- Send the lines `lines`, joined by newlines, as one datagram to the socket `NOTIFY_SOCKET`
names, as `sd_notify` does: exit 0 once it was sent whole, 1 when it was not, and 2 with no
`NOTIFY_SOCKET`. The notification check's program runs it when the host has no
`systemd-notify`. -/
def notifyProbe (lines : List String) : IO UInt32 := do
  let some path ← IO.getEnv "NOTIFY_SOCKET" | return 2
  return if ← Os.Shell.dgramSend path ("\n".intercalate lines).toUTF8 then 0 else 1

/-- A program says it is ready, and gives its status, through the socket its `NOTIFY_SOCKET`
names, as systemd's services do (`fields_from_owners`): `systemd-notify --ready --status=hi`, or, on a
host without it, the suite's own sender, makes `ls NAME --porcelain` say `ready true` and
`status_text hi`, and a row with no title show the status as its caption. The same words printed
to the terminal say nothing. The socket is a file of the live session alone: it is there while
the session runs, and gone once a kill ends it. -/
def checkNotify (e : Env) : IO Unit := do
  let sender ←
    if
        (←
              IO.Process.output
                  { cmd := "sh", args := #["-c", "command -v systemd-notify"] }).exitCode ==
          0 then
      pure "systemd-notify --ready --status=hi"
    else
      pure s!"{shellQuote (← IO.appPath).toString} --notify READY=1 STATUS=hi"
  let _ ← e.cli #["start", "notifier", "sh", "-c", s!"{sender}; echo sent-$((1+1)); exec sleep 600"]
  let sent ← printed e "notifier" "sent-2"
  let ready ← await "notifier to be ready" (return (← e.info "notifier" "ready") == some "true")
  let status ← e.info "notifier" "status_text"
  let row ← rowOf e "notifier"
  expect (sent && ready && status == some "hi" && has row " hi ")
      s!"a program that notifies is ready with its status, which its row shows: {status} {row}"
  e.typeIn "printer" #["printf", "'READY=1\\nSTATUS=printed\\n'", "&&", "echo", "p-$((1+1))"]
  let printedOut ← printed e "printer" "p-2"
  expect
      (printedOut && (← e.info "printer" "ready") == some "false" &&
        (← e.info "printer" "status_text").isNone)
      "what a program prints to its terminal says nothing of its readiness"
  let socket := s!"{e.dir}/notifier.notify"
  let live ← System.FilePath.pathExists socket
  e.killAll #["notifier", "printer"]
  let gone ← await s!"{socket} to go" (return !(← System.FilePath.pathExists socket))
  expect (live && gone) "the notification socket is the live session's, gone once it ends"

/-- What a program owns comes from its own output alone (`fields_from_owners`): a client that types the
sequences that would title its window, post a notification, ring the bell and mark a command, to a
program that does not echo them, changes none of what it owns, and the program writing the same
sequences does. The program reads every line it is sent and answers `synced` to one, so the check
reads the fields once it has read what came before. -/
def checkInputUnowned (e : Env) : IO Unit := do
  let marks :=
    "\x1b]2;owned-title\x07\x1b]9;owned-notice\x07\x07\x1b]133;C;cmdline_url=owned-cmd\x07" ++
      "\x1b]133;D;3\x07"
  let script :=
    s!"stty -echo; echo ready-$((1+1)); while read -r line; do \
      case \"$line\" in sync) echo synced-$((1+1));; emit) printf '%s' {shellQuote marks};; \
      esac; done"
  let _ ← e.cli #["start", "typed", "sh", "-c", script]
  let ready ← printed e "typed" "ready-2"
  let _ ← e.cli #["send", "typed", marks ++ "\n"]
  let _ ← e.cli #["send", "typed", "sync\n"]
  let synced ← printed e "typed" "synced-2"
  let fields := ((← e.reading "typed" #["ls", "--porcelain", "--", "typed"]).record).getD []
  let untouched :=
    ["title", "notice", "lastcmd", "lastexit"].all (fun k => fields.lookup k |>.isNone) &&
      fields.lookup "attention" != some asksName
  expect (ready && synced && untouched) s!"a client's input sets nothing the program owns: {fields}"
  let _ ← e.cli #["send", "typed", "emit\n"]
  -- the program writes the sequences at once, and its daemon may read them in parts, answering
  -- between them: the check waits for the record to show each one
  let owned := fun (fields : List (String × String)) =>
    fields.lookup "title" == some "owned-title" && fields.lookup "notice" == some "owned-notice" &&
      fields.lookup "lastcmd" == some "owned-cmd" &&
      fields.lookup "lastexit" == some "3" &&
      fields.lookup "attention" == some asksName
  let shown ← IO.mkRef ([] : List (String × String))
  let set ←
    await "the record of typed to show each sequence its program wrote" do
        let fields := ((← e.reading "typed" #["ls", "--porcelain", "--", "typed"]).record).getD []
        shown.set fields
        return owned fields
  expect set s!"the program's own output sets each of them: {← shown.get}"
  e.killAll #["typed"]

/-- A program asks for you when it rings the bell or posts a desktop notification, OSC 9 or
OSC 777, and its session lists `⚑`, first, until someone looks: an attach, or output while a
client is attached. A notification's text is in `info`, the porcelain and the row. Each marker a
command prints is computed by the shell, so the echo of the typed command cannot show it. -/
def checkAsks (e : Env) : IO Unit := do
  e.typeIn "a-out" #["seq", "100", "&&", "echo", "out-$((1+1))"]
  e.typeIn "z-bell" #["printf", "'\\a'", "&&", "echo", "bell-$((1+1))"]
  let rang ← printed e "z-bell" "bell-2"
  expect (rang && (← e.field "z-bell" "attention") == some asksName)
      "a program that rings the bell asks for you"
  let unread ← printed e "a-out" "out-2"
  let rows ← e.rows ["z-bell", "a-out"]
  expect
      (unread && rows.length == 2 && (rows.headD "").startsWith asksGlyph &&
        rowName (rows.headD "") == "z-bell" &&
        (rows.getD 1 "").startsWith (String.singleton (Linger.Display.Status.mark .unread)) &&
        rowName (rows.getD 1 "") == "a-out")
      s!"a session that asks lists first, before one with unseen output: {rows}"
  let _ ← await "a-out to be unread" (return (← e.attention "a-out") == .unread)
  expect (← summaryBecomes e (Linger.Display.Status.summary [.asked, .unread] ++ "\n"))
      "summary counts the ask with its own glyph"
  e.typeIn "n9" #["printf", "'\\033]2;fix parser\\007'"]
  let _ ← e.cli #["send", "n9", "printf '\\033]9;edit src/Foo.lean?\\007' && echo n9-$((1+1))\n"]
  let posted ← printed e "n9" "n9-2"
  expect
      (posted && (← e.info "n9" "notice") == some "edit src/Foo.lean?" &&
        (← e.field "n9" "notice") == some "edit src/Foo.lean?")
      "an OSC 9 notification's text is in info and the porcelain"
  let row ← rowOf e "n9"
  expect (row.startsWith asksGlyph && has row "fix parser  edit src/Foo.lean?")
      s!"the row shows the notification's text right after the caption: {row}"
  e.typeIn "n777"
      #["printf", "'\\033]777;notify;Claude;needs you\\033\\\\'", "&&", "echo", "n777-$((1+1))"]
  let posted ← printed e "n777" "n777-2"
  expect
      (posted && (← e.field "n777" "attention") == some asksName &&
        (← e.info "n777" "notice") == some "Claude: needs you")
      "an OSC 777 notification asks, with its title and body"
  e.typeIn "prog" #["printf", "'\\033]9;4;1;50\\007'", "&&", "echo", "prog-$((1+1))"]
  let reported ← printed e "prog" "prog-2"
  let quiet := (← e.field "prog" "attention") != some asksName && (← e.info "prog" "notice").isNone
  let _ ← e.cli #["send", "prog", "printf '\\033]9;done\\033\\\\'\n"]
  let notified ←
    await "prog to carry the notice done" (return (← e.info "prog" "notice") == some "done")
  expect (reported && quiet && notified && (← e.field "prog" "attention") == some asksName)
      "a ConEmu progress report (OSC 9;4) asks nothing, and a notification after it does"
  let asked := (← e.field "n9" "attention") == some asksName
  let c ← e.spawn #["attach", "n9"] 80 24
  let _ ← c.awaitFrame "the attach to n9 to draw its first frame"
  c.detach
  let _ ← await "n9 to count 0 clients" (return (← e.info "n9" "clients") == some "0")
  c.bye (sendDetach := false)
  expect
      (asked && (← e.field "n9" "attention") != some asksName && (← e.info "n9" "notice").isNone &&
        !has (← rowOf e "n9") "edit src/Foo.lean?")
      "attaching clears the ask and its text"
  e.typeIn "seen-bell" #["true"]
  let watcher ← e.spawn #["attach", "seen-bell"] 80 24
  let _ ← await "seen-bell to count 1 client" (return (← e.info "seen-bell" "clients") == some "1")
  let _ ← e.cli #["send", "seen-bell", "printf '\\a' && echo seen-$((1+1))\n"]
  let shown ← watcher.awaitNeedle "seen-2"
  watcher.detach
  let _ ← await "seen-bell to count 0 clients" (return (← e.info "seen-bell" "clients") == some "0")
  watcher.bye (sendDetach := false)
  let unasked := (← e.field "seen-bell" "attention") != some asksName
  let _ ← e.cli #["send", "seen-bell", "printf '\\a'\n"]
  let away ←
    await "seen-bell to ask once nobody is attached"
        (return (← e.field "seen-bell" "attention") == some asksName)
  expect (shown && unasked && away)
      "a bell while a client is attached leaves no ask, and one after it leaves does"
  e.killAll #["a-out", "z-bell", "n9", "n777", "prog", "seen-bell"]

/-- A `/bin/sh` command that prints the OSC 133 mark `body`, ended by BEL. -/
private def mark (body : String) : String := s!"printf '\\033]133;{body}\\007'"

/-- What `info` and the porcelain report of session `name`'s last command's ending since a look:
its command line and its exit status, each in both. -/
private def endingOf (e : Env) (name : String) :
    IO (Option String × Option String × Option String × Option String) := do
  return (← e.info name "lastcmd", ← e.info name "lastexit", ← e.field name "lastcmd",
      ← e.field name "lastexit")

/-- Nothing reported of a command's ending. -/
private def untold : Option String × Option String × Option String × Option String :=
  (none, none, none, none)

/-- A shell that marks its commands with OSC 133 reports each command's ending: a `D` after a
`C` with nobody attached is told in `info`, the porcelain and the row, with the command line the
`C` gave, URL-encoded or quoted as `printf %q` quotes it, and the status the `D` gave, until
someone looks; a later `C` replaces it, a `D` with no `C` since the last `D` or `A` tells
nothing, and the session's status stays its own. The session's shell is `/bin/sh`, which prints
the marks with `printf`; each marker a command prints is computed by the shell, so the echo of
the typed command cannot show it. -/
def checkEndings (e : Env) : IO Unit := do
  e.typeIn "mk"
      #[s!"{mark "A;click_events=1"}; {mark "B"}; {mark "C;cmdline_url=make%%20test"}; (exit 2); \
            printf '\\033]133;D;%s\\007' $?; {mark "D;5"}; {mark "A"}; echo mk-$((1+1))"]
  let ran ← printed e "mk" "mk-2"
  let told ← endingOf e "mk"
  expect (ran && told == (some "make test", some "2", some "make test", some "2"))
      s!"a command that ends with 2 while nobody watches is in info and the porcelain, and a D \
        with no C after it tells nothing: {told}"
  let row ← rowOf e "mk"
  expect (has row "make test: exit 2") s!"the row shows the command line and its exit status: {row}"
  let status ← e.state "mk"
  expect (status == .idle)
      s!"a command's ending leaves the session's own state: {Linger.Display.Status.name status}"
  let before ← endingOf e "mk"
  let c ← e.spawn #["attach", "mk"] 80 24
  let _ ← c.awaitFrame "the attach to mk to draw its first frame"
  c.detach
  let _ ← await "mk to count 0 clients" (return (← e.info "mk" "clients") == some "0")
  c.bye (sendDetach := false)
  expect
      (before.1 == some "make test" && (← endingOf e "mk") == untold &&
        !has (← rowOf e "mk") "exit")
      "attaching clears the ending"
  let _ ←
    e.cli
        #["send", "mk",
          s!"{mark "C;cmdline=make\\\\ check\\\\;\\\\ ls"}; (exit 1); \
            printf '\\033]133;D;%s\\007' $?; echo mk-$((2+2))\n"]
  let quoted ← printed e "mk" "mk-4"
  let checked ← endingOf e "mk"
  expect (quoted && checked == (some "make check; ls", some "1", some "make check; ls", some "1"))
      s!"a command line quoted as printf %q quotes it is read unquoted: {checked}"
  let _ ← e.cli #["send", "mk", s!"{mark "C;cmdline_url=sleep%%201"}; echo mk-$((3+3))\n"]
  let replaced ← printed e "mk" "mk-6"
  expect (replaced && checked.1.isSome && (← endingOf e "mk") == untold)
      "a later C replaces an ending nobody saw"
  let _ ← e.cli #["send", "mk", s!"{mark "A"}; {mark "D;0"}; echo mk-$((4+4))\n"]
  let prompted ← printed e "mk" "mk-8"
  expect (prompted && (← endingOf e "mk") == untold) "a D with no C since the last A tells nothing"
  e.typeIn "plain" #["(exit 3);", "echo", "plain-$((1+1))"]
  let plain ← printed e "plain" "plain-2"
  expect (plain && (← endingOf e "plain") == untold && !has (← rowOf e "plain") "exit")
      "a shell that marks nothing reports no ending"
  e.killAll #["mk", "plain"]

/-- What three listings give of a directory whose one session is `s`, without `lastsave`. -/
structure EndedLook where
  /-- The rows of `ls --porcelain s`. -/
  named : List (List (String × String))
  /-- The rows of `ls --porcelain`. -/
  every : List (List (String × String))
  /-- What `ls --summary` prints. -/
  summary : String
  deriving BEq

/-- A look as a check's line says it: of each row, how its session stands. -/
private def EndedLook.said (look : EndedLook) : String :=
  let stands := fun (rows : List (List (String × String))) =>
    rows.map fun row =>
      row.filter fun kv => ["state", "status", "attention", "exit", "signal", "saved"].contains kv.1
  s!"ls s {stands look.named}, ls {stands look.every}, summary {look.summary.trimAscii}"

/-- The three listings of the directory of `e`, asked at once. -/
private def endedLook (e : Env) : IO EndedLook := do
  let asked ←
    [#["ls", "--porcelain", "s"], #["ls", "--porcelain"], #["ls", "--summary"]].mapM fun args =>
        (e.cli args).asTask .dedicated
  let read ← asked.mapM fun task => return (← IO.ofExcept (← IO.wait task)).2.1
  let rows := fun (text : String) =>
    (listingRecords text).map fun row => row.filter (·.1 != "lastsave")
  return { named := rows (read.getD 0 ""), every := rows (read.getD 1 ""),
           summary := read.getD 2 "" }

/-- Whether a look finds the session `s` ended with status 7, a result nobody saw, saved. -/
private def EndedLook.unseen (look : EndedLook) : Bool :=
  look.named == look.every && look.every.length == 1 &&
    look.every.all
      (fun row =>
        row.lookup "name" == some "s" && row.lookup "state" == some "resumable" &&
          row.lookup "exit" == some "7" &&
          Linger.Display.Listing.statusOf row == ⟨.unread, .exitedBad⟩) &&
    look.summary == Linger.Display.Status.summary [.unread] ++ "\n"

/-- A session in a directory of its own, `slug`, whose program reads a line and exits with 7, and
which `ends` ends while the disk holds up its next end record (`plantFifo`), the one on disk saying
that it runs: what its listings give then, what they give once its daemon's last writes landed
(`readFifo`), which are let go on once one waits in its open of the FIFO (`awaitOpen`), and it is
gone, and whether each step on the way was taken. -/
private def endedHeld (e : Env) (slug : String) (ends : Env → IO Bool) :
    IO (EndedLook × EndedLook × Bool) := do
  let own ← e.apart slug
  let socket := s!"{own.dir}/s.sock"
  let fifo := s!"{own.dir}/s.end.tmp"
  let (started, _, _) ← own.cli #["start", "s", "/bin/sh", "-c", "read x; exit 7"]
  let made := (← awaitPath s!"{own.dir}/s.end") && (← plantFifo fifo)
  -- pinned while its program runs, which leads to it
  let daemon ← own.daemon "s"
  try
    let ended ← ends own
    let told ← endedLook own
    let held ← System.FilePath.pathExists socket
    -- a write that has yet to open the FIFO would open a file in its place once it is moved aside,
    -- and the reader would wait for good
    let waits ←
      match daemon with
      | some daemon =>
        awaitOpen daemon.pid
      | none =>
        pure false
    let landed ← readFifo fifo fifo
    let gone ←
      await s!"the daemon of {slug} to be gone" (return !(← System.FilePath.pathExists socket))
    return (told, ← endedLook own,
        started == 0 && made && ended && held && waits && landed == some 0 && gone)
  finally
    if let some daemon := daemon then
      daemon.close
    freeFifo fifo
    own.killAll #["s"]

/-- From the moment a session ended, and while the disk still holds up its daemon's last writes,
each listing shows it as it does once they landed (`saved_listed`): one nobody saw end is a saved
result nobody saw, which the summary counts; one an attach saw end, or a kill ended, has no row, and
`ls` of its name says how it ended; and one a signal to its daemon saved is saved. -/
def checkEndedHeld (e : Env) : IO Unit :=
  together
    [do
      let (told, after, whole) ←
        endedHeld e "unseen" fun own => do
            let (sent, _, _) ← own.cli #["send", "s", "go\n"]
            return sent == 0 && (← own.cli #["wait", "s"]).1 == 7
      expect (whole && told.unseen && told == after)
          s!"a session nobody saw end lists as saved, its result unread, from the moment it ended \
            ({whole}: {told.said}; then {after.said})",
      do
      let (told, after, whole) ←
        endedHeld e "seen" fun own => do
            let viewer ← own.spawn #["attach", "s"]
            try
              let watching ← own.awaitClients "s" 1
              viewer.type "go\r"
              return watching && (← viewer.awaitExit) == 7
            finally
              viewer.bye (sendDetach := false)
      expect
          (whole && told.every.isEmpty && told.summary.isEmpty && told.named.length == 1 &&
            told.named.all (Linger.Display.Listing.statusOf · == ⟨.none, .exitedBad⟩) &&
            told == after)
          s!"a session an attach saw end has no row from the moment it ended, and ls of its name \
            says how it ended ({whole}: {told.said}; then {after.said})",
      do
      let (told, after, whole) ←
        endedHeld e "killed" fun own => return (← own.cli #["kill", "s"]).1 == 0
      expect (whole && told.every.isEmpty && told.summary.isEmpty && told == after)
          s!"a session a kill ended has no row from the moment it ended \
            ({whole}: {told.said}; then {after.said})",
      do
      let (told, after, whole) ←
        endedHeld e "signaled" fun own => do
            let some signaled ← own.withDaemon "s" (·.signal 15) | return false
            discard <| own.cli #["wait", "s"]
            return signaled
      expect
          (whole && told.every.length == 1 && told.named == told.every &&
            told.every.all
              (fun row =>
                row.lookup "state" == some "resumable" && row.lookup "saved" == some "15") &&
            told == after)
          s!"a session a signal to its daemon saved lists as saved from the moment it ended \
            ({whole}: {told.said}; then {after.said})"]

/-- How many sessions end in `checkEndedRounds`, eight of them at a time. -/
def endedRounds : Nat := 24

/-- However a listing falls among a daemon's last writes, it shows a session nobody saw end as a
saved result nobody saw: each of `endedRounds` sessions exits with 7, and as soon as `wait` tells
it, each listing says so. -/
def checkEndedRounds (e : Env) : IO Unit := do
  let wrong ← IO.mkRef ([] : List String)
  parallel 8
      ((List.range endedRounds).map fun round => do
        let own ← e.apart s!"{round}"
        let (started, _, _) ← own.cli #["start", "s", "/bin/sh", "-c", "exit 7"]
        let (waited, _, _) ← own.cli #["wait", "s"]
        let look ← endedLook own
        own.killAll #["s"]
        return if started == 0 && waited == 7 && look.unseen then none
          else some s!"{round}: start {started}, wait {waited}, {look.said}")
      fun
      | .ok said => wrong.modify (said.toList ++ ·)
      | .error err => wrong.modify (toString err :: ·)
  let wrong ← wrong.get
  expect wrong.isEmpty
      s!"each of {endedRounds} sessions that exit with 7 lists as a saved result nobody saw as \
        soon as wait tells it ({wrong.length} do not: {"; ".intercalate (wrong.take 3)})"

/-- Write the end record of the session with the ID `id` in the state directory `dir`, as a daemon
publishes what it sees of a session that runs: with `asks`, that it asks for you, and else output
nobody saw. -/
private def publish (dir id : String) (asks : Bool) : IO Unit :=
  IO.FS.writeBinFile s!"{dir}/{id}.end"
    (ByteArray.mk
      (Linger.Session.Record.encode
          (.running (some { progress := none, running := false, unseen := !asks, asks }))).toArray)

/-- The longest ID, of `x`s, whose socket's path the system takes in the directory `dir` and whose
notification socket's, two bytes longer, it does not: `none` where the longest ID leaves room for
both. -/
private def longestId (dir : String) : IO (Option String) := do
  for short in List.range Linger.Target.Name.maxLen do
    let id := String.ofList (List.replicate (Linger.Target.Name.maxLen - short) 'x')
    let .ok listener ← (Os.Shell.unixListen s!"{dir}/{id}.sock").toBaseIO | continue
    Os.Shell.close listener
    IO.FS.removeFile s!"{dir}/{id}.sock"
    let .ok bound ← (Os.Shell.dgramBind s!"{dir}/{id}.notify").toBaseIO | return some id
    Os.Shell.close bound
    IO.FS.removeFile s!"{dir}/{id}.notify"
    return none
  return none

/-- What `ls --summary` prints of a directory of its own, `sub` below `e`'s, whose one session, with
the ID that `id` gives of that directory, this check plays as one that is ending: it holds the
name's locks, as the session's daemon does (`nameHold`), a fake daemon at its socket answers that
the session ended with a result nobody saw, and its end record still says that it runs and asks for
you, as it does until the daemon's last writes land. Nothing is at the path of its notification
socket. Why no summary ran, where the session could not be played. -/
private def unnotified (e : Env) (sub : String) (id : String → IO (Option String)) : IO String := do
  let own ← e.apart sub
  let some id ← id own.dir | return "no ID leaves room for a socket and none for a notification's"
  let (hold, release) ← nameHold own.dir id
  try
    unless ← hold do
      return "the name's locks were not taken"
    publish own.dir id true
    return (← summaryAmong own #[id] id).2.2
  finally
    discard release

/-- A summary reads a session's end record only on proof that the session has not ended, its
notification socket open, and asks its daemon otherwise: of a session that has no such socket, and
of one whose name leaves its path no room, it counts what the daemon answers, a result nobody saw,
and not the ask its end record still says. -/
def checkUnnotified (e : Env) : IO Unit := do
  let asked := Linger.Display.Status.summary [.unread] ++ "\n"
  let short ← unnotified e "none" fun _ => pure (some "s")
  expect (short == asked)
      s!"a summary asks the daemon of a session that has no notification socket, and counts no ask \
        its end record says ({short.quote})"
  let long ← unnotified e "longest-name" longestId
  expect (long == asked)
      s!"a summary asks the daemon of a session whose name leaves a notification socket no room, \
        and counts no ask its end record says ({long.quote})"

/-- A summary looks at a session's end record last, after its notification socket and its name's
lock, so that what it shows of the record was true at some instant of its call. This check plays a
session whose notification socket is open and whose name's locks it holds, with nothing listening
at its socket, so that the summary waits for the name, as it does while an offline reader holds it.
Meanwhile the record changes, from an ask to output nobody saw, and the session listens, as when a
session ends and another begins under its name between the summary's looks. The summary counts
what the record says then, and never what it said when the summary began. -/
def checkRecordLast (e : Env) : IO Unit := do
  let socket := s!"{e.dir}/s.sock"
  let (hold, release) ← nameHold e.dir "s"
  let notify ← Os.Shell.dgramBind s!"{e.dir}/s.notify"
  let listener ← IO.mkRef (none : Option UInt32)
  try
    closeEverywhere (← Os.Shell.unixListen socket)
    publish e.dir "s" true
    let held ←
      whileHeld hold
          (do
            publish e.dir "s" false
            IO.FS.removeFile socket
            listener.set (some (← Os.Shell.unixListen socket))
            return true)
          stopMs (summaryWithin e)
    let (code, _, text) := held.result
    expect
        (held.taken && held.released && held.outlasted && code == some 0 &&
          text == Linger.Display.Status.summary [.unread] ++ "\n")
        s!"a summary reads a session's end record after its notification socket and its name's \
          lock, and counts what the record says then ({held.taken} {held.released} \
          {held.outlasted} {code}: {text.quote})"
  finally
    if let some fd← listener.get then
      Os.Shell.close fd
    Os.Shell.close notify
    discard release

/-- A summary whose connect a session's socket refuses, as it does between its holder's close of
the socket and the removal of its path, takes the socket for a dead session's only once nobody
holds the name, which it waits for as a listing waits for the name's lock, and then lists the
session by what its last writes left. A session ends with a result nobody saw; this check puts its
socket's path back, nothing listening there, and holds the name's locks for a while, as the holder
does until it has removed the path: the summary waits until they are let go and counts the result,
never lists the session as one that runs, and leaves the path, since a view keeps no name and
removes nothing (`Inventory.localRows`); the listing after it, which keeps the name's lock, removes
it. -/
def checkRefused (e : Env) : IO Unit := do
  let socket := s!"{e.dir}/s.sock"
  let (started, _, _) ← e.cli #["start", "s", "/bin/sh", "-c", "exit 7"]
  let (waited, _, _) ← e.cli #["wait", "s"]
  let gone ← e.letGo "s"
  let (hold, release) ← nameHold e.dir "s"
  try
    closeEverywhere (← Os.Shell.unixListen socket)
    let held ← whileHeld hold release stopMs (summaryWithin e)
    let (code, _, text) := held.result
    let kept ← System.FilePath.pathExists socket
    let (listed, _, _) ← e.cli #["ls"]
    let removed := !(← System.FilePath.pathExists socket)
    expect
        (started == 0 && waited == 7 && gone && held.taken && held.released && held.outlasted &&
          code == some 0 &&
          text == Linger.Display.Status.summary [.unread] ++ "\n" &&
          kept &&
          listed == 0 &&
          removed)
        s!"a summary whose connect a session's socket refuses while its name is held waits for \
          the name, counts the result the session left and leaves the socket's path, which the \
          listing after it removes ({started} {waited} {gone} {held.taken} {held.released} \
          {held.outlasted} {code} {kept} {listed} {removed}: {text.quote})"
  finally
    discard release
    e.killAll #["s"]

/-- How many times a status check reads a session's status while its program holds still. -/
def statusSamples : Nat := 10

/-- Session `name`'s status, read back to back at least `statusSamples` times and over at least
`spanMs`, so the reads cover that much of its program's time. A check that a status holds is a
claim about time, kept as one: load makes each read slower and the span longer, never shorter, so
it can only widen the window in which a flip would show. -/
private def sampleStatus (e : Env) (name : String) (spanMs : Nat) : IO (List Status) := do
  let start ← Os.Shell.monotonicMs
  let mut read := []
  while read.length < statusSamples || (← Os.Shell.monotonicMs) < start + spanMs do
    read := read ++ [← e.status name]
  return read

/-- The names of statuses, as the porcelain gives them: attention, then state. -/
private def names (statuses : List Status) : List String :=
  statuses.map fun st =>
    s!"{Linger.Display.Status.attentionName st.attention}/{Linger.Display.Status.name st.state}"

/-- The words of a `/bin/sh` loop that prints nothing and holds its program where it is until the
file `path` exists, then goes on (`&&`). The suite creates the file once it has read the status the
program holds, so however long a loaded host makes the reads take, they all fall within the
hold. -/
private def holdUntil (path : String) : Array String :=
  #["while", "[", "!", "-e", shellQuote path, "];", "do", "sleep", "0.1;", "done", "&&"]

/-- A program that declares itself busy with ConEmu's progress report, `OSC 9;4;3`, the
indeterminate state, reads `⣷` at every sample while it holds, whatever time passes, and once it
clears the report with `OSC 9;4;0` it reads quiet at every sample, as `progress` says. It holds
the busy state until the samples are read (`holdUntil`). Each marker the program prints is
computed by the shell, so the echo of the typed command cannot show it. A listing taken while the
session's daemon is stopped comes back without its answer, and a reading of it takes listings
until one has it (`Env.reading`), which a check that took one listing for the session's answer
would read as no progress at all. -/
def checkDeclared (e : Env) : IO Unit := do
  let read := s!"{e.dir}/decl.read"
  e.typeIn "decl"
      (#["printf", "'\\033]9;4;3;\\007'", "&&", "echo", "busy-$((1+1))", "&&"] ++ holdUntil read ++
        #["printf", "'\\033]9;4;0;\\007'", "&&", "echo", "done-$((1+1))", "&&", "sleep", "600"])
  let busy ← printed e "decl" "busy-2"
  let progress ← e.info "decl" "progress"
  let during ← sampleStatus e "decl" 6000
  -- a listing taken while the daemon is stopped comes back without its answer, honestly unknown,
  -- and a reading takes listings until one has it, once the daemon goes on
  let daemon ← e.daemon "decl"
  let mut held := (0, none)
  if let some pinned := daemon then
    try
      if ← pinned.signal Os.Shell.sigstop then
        if ← await "the daemon of decl to stop" (stopped pinned.pid) then
          let reading ←
            e.reading "decl" #["ls", "--porcelain", "--", "decl"] (onLate :=
                discard <| pinned.signal Os.Shell.sigcont)
          held := (reading.unanswered, ← reading.field "decl" "progress")
    finally
      try
        discard <| pinned.signal Os.Shell.sigcont
      catch _ =>
        pure ()
      pinned.close
  IO.FS.writeFile read ""
  expect (busy && progress == some "indeterminate" && during.all (·.state == .working))
      s!"a program that declared itself busy reads working while it holds: {progress} \
        {names during}"
  expect (held.1 ≥ 1 && held.2 == some "indeterminate")
      s!"a listing that came back while the daemon was stopped is read again once it answers: \
        {held}"
  let cleared ← printed e "decl" "done-2"
  let progress ← e.info "decl" "progress"
  let after ← sampleStatus e "decl" 3000
  expect (cleared && progress == some "none" && after.all (·.state == .idle))
      s!"a program that cleared its report reads idle, with no flips: {progress} {names after}"
  e.killAll #["decl"]

/-- Each state a program declares has its own state, held until it reports another: an error,
`OSC 9;4;2`, reads `!`, running with an error, a state the summary does not count, a pause,
`OSC 9;4;4`, reads `⣤`, and removing the report reads quiet. The program holds each of the first
two states until the suite has read it (`holdUntil`). -/
def checkStates (e : Env) : IO Unit := do
  let report (state : Nat) : Array String := #["printf", s!"'\\033]9;4;{state};\\007'", "&&"]
  let failedRead := s!"{e.dir}/states-failed.read"
  let pausedRead := s!"{e.dir}/states-paused.read"
  e.typeIn "states"
      (report 2 ++ #["echo", "failed-$((1+1))", "&&"] ++ holdUntil failedRead ++ report 4 ++
        #["echo", "paused-$((2+2))", "&&"] ++
        holdUntil pausedRead ++
        report 0 ++
        #["echo", "cleared-$((3+3))", "&&", "sleep", "600"])
  let failed ← printed e "states" "failed-2"
  let errored ← sampleStatus e "states" 2500
  -- a summary reads a session from what its end record says the daemon saw, and asks the daemon
  -- only while the record does not say it, within a reply window a loaded host can make it miss,
  -- which counts nothing: the summary is read once the record says the program declared an error
  let recorded ←
    await "the end record of states to say that its program declared an error" do
        match ← (IO.FS.readBinFile s!"{e.dir}/states.end").toBaseIO with
        | .ok bytes =>
          return (Linger.Session.Record.published bytes.toList).any (·.progress == some .error)
        | .error _ =>
          return false
  let (_, summary, _) ← e.cli #["ls", "--summary"]
  IO.FS.writeFile failedRead ""
  let counted := recorded && !has summary (String.singleton (icon .errored))
  expect (failed && errored.all (·.state == .errored) && counted)
      s!"a program that declared an error reads running-error, a state, which the summary does \
        not count beside its unread lines: {names errored}"
  let paused ← printed e "states" "paused-4"
  let held ← sampleStatus e "states" 2500
  let progress ← e.info "states" "progress"
  IO.FS.writeFile pausedRead ""
  expect (paused && progress == some "paused" && held.all (·.state == .paused))
      s!"a program that declared a pause reads paused until it reports another state: {progress} \
        {names held}"
  let cleared ← printed e "states" "cleared-6"
  let quiet ← sampleStatus e "states" 1000
  expect (cleared && quiet.all (·.state == .idle)) s!"removing the report reads idle: {names quiet}"
  e.killAll #["states"]

/-- A program that only rewrites one line in place, with a carriage return, and animates its
window title, as an idle agent's status line and a working agent's spinner do, never reads `⣷`,
`∙` or `⚑`: no line enters its history and it declares nothing. It redraws until the suite has
read its status, so every sample falls within the redrawing. -/
def checkRedraw (e : Env) : IO Unit := do
  let read := s!"{e.dir}/redraw.read"
  e.typeIn "redraw"
      #["i=0;", "while", "[", "!", "-e", shellQuote read, "];", "do", "printf", "'\\r t-%s'",
        "$((i+100));", "printf", "'\\033]0;spin %s\\007'", "$i;", "sleep", "0.2;", "i=$((i+1));",
        "done;", "echo;", "echo", "redrawn-$((1+1));", "sleep", "600"]
  let started ← printed e "redraw" "t-1"
  let during ← sampleStatus e "redraw" 4000
  IO.FS.writeFile read ""
  let finished ← printed e "redraw" "redrawn-2"
  expect (started && finished && during.all (· == ⟨.none, .idle⟩))
      s!"a line rewritten in place and an animated title read idle: {names during}"
  e.killAll #["redraw"]

/-- A program that prints a hundred lines with nobody attached, more than the screen holds, puts
new lines in its history: it reads `∙` at every sample, whatever time passes, until an attach. -/
def checkLines (e : Env) : IO Unit := do
  e.typeIn "lines" #["seq", "100", "&&", "echo", "lines-$((1+1))", "&&", "sleep", "600"]
  let printedAll ← printed e "lines" "lines-2"
  let unread ← sampleStatus e "lines" 4000
  let c ← e.spawn #["attach", "lines"] 80 24
  let _ ← c.awaitFrame "the attach to lines to draw its first frame"
  c.detach
  let _ ← await "lines to count 0 clients" (return (← e.info "lines" "clients") == some "0")
  c.bye (sendDetach := false)
  let seen ← e.status "lines"
  expect (printedAll && unread.all (· == ⟨.unread, .idle⟩) && seen == ⟨.none, .idle⟩)
      s!"a hundred lines with nobody attached read unread until an attach: {names unread} \
        then {names [seen]}"
  e.killAll #["lines"]

/-- The text of each row of a terminal of `cols` by `rows` that has shown `output`. -/
private def screenOf (cols rows : Nat) (output : ByteArray) : List String :=
  let vt := (Terminal.Vt.Vt.init cols rows).feedBytes output
  (List.range vt.rowCount).map fun row =>
    String.fromUTF8! (ByteArray.mk (Terminal.Render.rowText (vt.getRow row)).toArray)

/-- The chooser's rows on `screen` that show one of `names`, top to bottom: each one's name and
its three columns after the cursor's four, its mark, a space and its icon, as a row of `ls` begins
(`rowName`). -/
private def chooserRows (names : List String) (screen : List String) : List (String × String) :=
  screen.filterMap fun row =>
    let rest := String.ofList (row.toList.drop 4)
    if names.contains (rowName rest) then some (rowName rest, String.ofList (rest.toList.take 3))
    else none

/-- The titles `bytes` set, in order: the text of each OSC 2, up to the BEL that ends it. -/
private def titlesIn : List UInt8 → List String
  | [] => []
  | b :: rest =>
    if b == 0x1B && rest.take 3 == [0x5D, 0x32, 0x3B] then
      (String.fromUTF8? (ByteArray.mk ((rest.drop 3).takeWhile (· != 0x07)).toArray)).getD "" ::
        titlesIn rest
    else titlesIn rest

/-- The attention summary an attached client's title ends with, after its last ` · `, or `""` for
a title without one. -/
private def summaryIn (title : String) : String :=
  let parts := title.splitOn " · "
  if parts.length < 2 then "" else parts.getLastD ""

/-- The list with each run of equal neighbours kept once. -/
private def runs : List String → List String
  | a :: tail@(b :: _) => if a == b then runs tail else a :: runs tail
  | short => short

/-- How many times `needle` occurs in `hay`, overlapping occurrences counted, added to `count`. -/
private def occurrences (needle hay : List UInt8) (count : Nat := 0) : Nat :=
  match hay with
  | [] => count
  | _ :: rest => occurrences needle rest (if needle.isPrefixOf hay then count + 1 else count)

/-- The sessions of `checkLate`, in the order `ls` lists them. -/
private def lateNames : List String := ["late-a", "late-b", "late-c", "late-d", "late-e", "late-f"]

/-- A session whose daemon is late keeps what it last answered in each view that samples it again
and again (`views_stable`): with its daemon stopped, `late-b`, which asks, keeps its row, its mark
and its icon, and its place first in a chooser, through a listing and the sort the refresh key
starts, and keeps them once its daemon answers again; and a client attached to another session
keeps counting its ask in its title, and tells no second time that it asks once its daemon answers
again, though its end record no longer says what its daemon saw, so that each sample asks the
daemon. Each wait is for a listing or a sample that began after what it waits on: a title set in
`late-c`, which its row in the chooser shows as its caption, as long as the one it has when the
chooser opens, whose column then fits it, a bell another session rings, which the attached client
tells, and a line it echoes. -/
def checkLate (e : Env) : IO Unit := do
  for name in lateNames do
    if name == "late-b" then
      e.typeIn name #["printf", "'\\a'", "&&", "echo", "late-$((1+1))"]
    else if name == "late-c" then
      e.typeIn name #["printf", "'\\033]2;late-mark-0\\007'"]
    else
      e.typeIn name #["true"]
  let rang ← printed e "late-b" "late-2"
  -- the chooser lays its columns out when it sorts, and until it sorts again it cuts a longer
  -- caption (`Picker.Snapshot.keepColumns`), so `late-c` has one as long as those it is given
  let titled ←
    await "late-c's title to be late-mark-0"
        (return (← e.info "late-c" "title") == some "late-mark-0")
  let one := Linger.Display.Status.summary [.asked]
  -- the attached client samples the ask from the record its daemon publishes, so that none of its
  -- samples finds it new
  let published ← summaryBecomes e (one ++ "\n")
  let shown := String.ofList [Linger.Display.Status.mark .asked, ' ', icon .idle]
  let daemon ← e.daemon "late-b"
  let attached ← e.spawn #["attach", "late-d"] 80 24
  let chooser ←
    e.spawnEnv #[s!"XDG_CONFIG_HOME={e.dir}/config", "NO_COLOR=1"] #["attach", "--read-only"] 100 24
  let told ← IO.mkRef ByteArray.empty
  let painted ← IO.mkRef ByteArray.empty
  let rowsOf := fun (bytes : ByteArray) => chooserRows lateNames (screenOf 100 24 bytes)
  let first := fun (bytes : ByteArray) =>
    (rowsOf bytes).length == lateNames.length && (rowsOf bytes).head? == some ("late-b", shown)
  let caption (marker : String) : IO Bool := do
    let _ ← e.cli #["send", "late-c", s!"printf '\\033]2;{marker}\\007'\n"]
    chooser.awaitText painted
        (fun bytes => (screenOf 100 24 bytes).any fun row => has row "late-c" && has row marker)
        (what := s!"the chooser to show {marker}")
  let bell (name : String) : IO Bool := do
    let _ ← e.cli #["send", name, "printf '\\a'\n"]
    attached.awaitText told (hasBytes · (Linger.Display.listing.notification name "")) (what :=
        s!"the attached client to tell that {name} asks")
  try
    let counted ←
      attached.awaitText told (hasText · one) (what := "the attached client's title to count it")
    let listed ← chooser.awaitText painted first (what := "the chooser to list late-b first")
    let mut kept := false
    let mut during := []
    let mut again := false
    let mut rung := false
    let mut resumed := false
    if let some pinned := daemon then
      let sent ← pinned.signal Os.Shell.sigstop
      try
        let halted ←
          if sent then
            await "late-b's daemon to stop" (stopped pinned.pid)
          else
            pure false
        -- its end record no longer says what its daemon saw, so each sample from now on asks the
        -- daemon, which does not answer, rather than read the record
        IO.FS.writeFile s!"{e.dir}/late-b.end" "unreadable"
        -- the refresh key sorts the rows at once, and the listing it starts sorts them again; the
        -- second caption shows once a listing that began after the first ended, so after the sort
        chooser.type "\x0c"
        let captioned ← caption "late-mark-1"
        let recaptioned ← caption "late-mark-2"
        during := rowsOf (← painted.get)
        kept := halted && captioned && recaptioned && first (← painted.get)
        -- a sample that began once late-b's daemon had stopped
        rung ← bell "late-e"
      finally
        try
          discard <| pinned.signal Os.Shell.sigcont
        catch _ =>
          pure ()
      resumed ← await "late-b's daemon to run again" (return !(← stopped pinned.pid))
      let captioned ← caption "late-mark-3"
      let recaptioned ← caption "late-mark-4"
      again := captioned && recaptioned && first (← painted.get)
      rung := rung && (← bell "late-f")
      attached.type "echo late-$((2+2))\r"
      rung := rung && (← attached.awaitText told (hasText · "late-4") (what := "late-4 to show"))
    let rows := rowsOf (← painted.get)
    expect (rang && titled && published && listed && kept)
        s!"a chooser keeps a session whose daemon does not answer where it was, with the row it \
          answered, through a listing and a sort: {during}"
    expect (listed && resumed && again) s!"and keeps it there once its daemon answers again: {rows}"
    let bytes := (← told.get).toList
    -- the titles the client composed, which begin with its session's name: the screen its daemon
    -- replays for an attach sets the program's own title, none here, which the client's follows
    -- at once, and the client's first sample, which wakes no daemon, may come before that screen
    -- ends
    let composed := (titlesIn bytes).filter (·.startsWith "late-d")
    let summaries := (runs (composed.map summaryIn)).dropWhile (· != one)
    let expected := [1, 2, 3].map fun n => Linger.Display.Status.summary (List.replicate n .asked)
    let osc9 := [0x1B, 0x5D, 0x39, 0x3B]
    let repeated := Linger.Display.listing.notification "late-b" ""
    expect
        (counted && resumed && rung && summaries == expected && occurrences osc9 bytes == 2 &&
          occurrences repeated bytes == 0)
        s!"a client attached elsewhere keeps counting the ask of a session whose daemon does not \
          answer, and tells it no second time once its daemon answers again: {summaries}, \
          {occurrences osc9 bytes} notifications"
  finally
    if let some pinned := daemon then
      pinned.close
    try
      chooser.type "\x1b"
    catch _ =>
      pure ()
    chooser.bye (sendDetach := false)
    attached.bye
  e.killAll lateNames.toArray

/-- A summary waits for a live daemon it asks up to the hang bound (`patient`), since it counts
what each session asks and has no `unknown` to show: with the daemon of a session that asks
stopped for a while, and its end record unreadable, so that the summary asks the daemon,
`ls --summary` counts the ask once the daemon answers again. -/
def checkLateSummary (e : Env) : IO Unit := do
  let name := "late-sum"
  try
    e.typeIn name #["printf", "'\\a'", "&&", "echo", "sum-$((1+1))"]
    let rang ← printed e name "sum-2"
    let one := Linger.Display.Status.summary [.asked] ++ "\n"
    let published ← summaryBecomes e one
    let stoppedRun ←
      e.whileDaemonStopped name stopMs do
          IO.FS.writeFile s!"{e.dir}/{name}.end" "unreadable"
          e.cli #["ls", "--summary"]
    let some held := stoppedRun | expect false s!"no daemon answered for {name}"
    let (code, text, _) := held.result
    expect
        (rang && published && held.taken && held.released && held.outlasted && code == 0 &&
          text == one)
        s!"a summary waits for a daemon stopped for a while whose record does not say what it \
          saw, and counts its ask once it answers ({held.taken} {held.released} \
          {held.outlasted} {code}: {text.quote})"
  finally
    e.killAll #[name]

/-- The status suite: attaching marks a session seen and detached output marks it unread. The
checks that wait out a stopped daemon or a window of looks, each of which looks at every session
of its directory, run beside one another, each in a directory of its own (`Env.apart`). -/
def run : IO UInt32 :=
  Env.suite "status" fun e => do
    let (emptyCode, empty, _) ← e.cli #["ls", "--summary"]
    expect (emptyCode == 0 && empty.isEmpty) "empty attention summary prints nothing"
    -- a long-lived child, so nothing exits under us and the row stays classifiable
    -- as unread and idle rather than exited-ok, after more lines than the screen holds, which
    -- enter its history
    e.typeIn "st" #["seq", "100", "&&", "echo", "st-$((1+1))", "&&", "sleep", "600"]
    -- the shell prints nothing after its marker while it sleeps, so once the marker is in the
    -- history, `behind` below counts all the output the shell will print
    let _ ← printed e "st" "st-2"
    -- 1. a session nobody has watched, that has produced output, is unread
    expect (← await "st to be unread" (return (← e.attention "st") == .unread))
        "unwatched output reads unread"
    let unread := Linger.Display.Status.summary [.unread] ++ "\n"
    let before ← e.field "st" "behind"
    expect (← summaryBecomes e unread) "summary counts unread with the shared glyph"
    expect ((← e.field "st" "behind") == before) "summary does not acknowledge unread output"
    -- 2. attaching marks it seen: detach with no further output and it is idle.
    let c ← e.spawn #["attach", "st"] 80 24
    let _ ← c.awaitFrame "the attach to st to draw its first frame"
    c.detach
    let _ ← await "st to count 0 clients" (return (← e.info "st" "clients") == some "0")
    c.bye (sendDetach := false)
    expect ((← e.status "st") == ⟨.none, .idle⟩) "attach marks the session seen"
    expect (← summaryBecomes e "") "idle session does not clutter the summary"
    -- 3. output while detached makes it unread again
    -- the line is echoed by the terminal under the bottom of a full screen, so it enters the history
    let _ ← e.cli #["send", "st", "echo later\n"]
    -- the summary reads its record, which its daemon writes a moment later, and the fixture below
    -- answers one summary only
    expect
        ((← await "st to be unread" (return (← e.attention "st") == .unread)) &&
          (← summaryBecomes e unread))
        "output while away reads unread"
    -- `behind` is `toString (Session.behind s)`, a decimal `Nat`, so parse it
    -- rather than compare the string to "0": `!= "0"` also passes on a field that
    -- stopped being a number at all.
    let behind := ((← e.field "st" "behind").getD "0").toNat?.getD 0
    expect (behind > 0) "behind counts unseen output"
    -- 4. the human column renders one mark for it — `Status.mark`'s own,
    -- which is what `Listing.humanRow` puts at the head of the row.
    let human := "\n".intercalate (← e.rows ["st"])
    expect (has human (String.singleton (Linger.Display.Status.mark .unread)))
        "human listing shows the unread mark"
    -- A real daemon retires when its child exits. Exercise a completed info
    -- reply carrying that exit field without racing the daemon's retirement.
    let self ← IO.appPath
    let failedServer ←
      IO.Process.spawn
          { cmd := self.toString,
            args :=
              #["--info-server", s!"{e.dir}/failed.sock", s!"{e.dir}/failed.ready", "failed-info"],
            stdout := .null, stderr := .null }
    try
      unless
        ←
          await s!"{e.dir}/failed.ready to exist"
              (System.FilePath.pathExists s!"{e.dir}/failed.ready") do
        throw (IO.userError "failed info server did not become ready")
      let failed := (← e.status "failed") == ⟨.unread, .exitedBad⟩
      let mixed := Linger.Display.Status.summary [.unread, .unread] ++ "\n"
      expect (failed && (← summaryBecomes e mixed))
          "summary counts unread output and a result nobody saw that its daemon reports"
    finally
      reapOrKill failedServer 0
      -- a daemon removes its socket when it ends; the fixture's own is removed here
      try
        IO.FS.removeFile s!"{e.dir}/failed.sock"
      catch _ =>
        pure ()
    -- a record is read only while its daemon holds the name: a daemon killed before it could say
    -- how its program ended is counted as not answering, not from what it last wrote
    let program ← e.program "st"
    let daemon ← e.daemon "st"
    let pins := [daemon, program].filterMap id
    try
      for held in pins do
        discard <| (held.signal 9).toBaseIO
    finally
      for held in pins do
        held.close
    expect (daemon.isSome && program.isSome && (← summaryBecomes e ""))
        "a summary counts a killed daemon as not answering, not from what it last wrote"
    e.killAll #["st"]
    checkInputUnowned e
    checkNotify e
    checkAsks e
    -- each of these looks at every session of its directory, and most wait out a stopped daemon
    -- or a window of looks: each runs in a directory of its own, beside the others
    together
        [checkLate (← e.apart "late"), checkLateSummary (← e.apart "late-summary"),
          checkDeclared (← e.apart "declared"), checkRedraw (← e.apart "redraw"),
          checkLines (← e.apart "lines"), checkStates (← e.apart "states"),
          checkEndings (← e.apart "endings"), checkDeadline (← e.apart "deadline"),
          checkBacklog (← e.apart "full"), checkEndedHeld (← e.apart "held"),
          checkEndedRounds (← e.apart "ended"), checkUnnotified (← e.apart "unnotified"),
          checkRecordLast (← e.apart "last"), checkRefused (← e.apart "refused")]

end Linger.Display.Suites.Status
