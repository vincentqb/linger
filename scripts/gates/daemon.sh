# The daemon's modules flattened to one line, for the ties that span their lines (`flat_has`): its
# start, its holder, its worker's loop and its writers.
daemon_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon.lean \
  Linger/Session/WorldCode/Daemon/Hold.lean Linger/Session/WorldCode/Daemon/Loop.lean \
  Linger/Session/WorldCode/Daemon/Writers.lean)"
# Each loop of a daemon, its holder's and its worker's, polls once a round, and reads what is ready
# of the descriptors it polled: read of a list that changed since, one's readiness would be
# another's.
[ "$(code_count '^[[:space:]]+let polled := rt[.]conns$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])poll fds ' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])poll fds ' 'Linger/Session/WorldCode/Daemon/Hold.lean')" -eq 1 ] \
  || fail "a session's holder or its worker polls other than once, in its poll round, which freezes its fd set"
[ "$(code_count '^[[:space:]]+for c in polled do$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "fd construction and readiness must use the same frozen connections"
# A round reads at most `Notify.perRound` of the program's notifications, each of at most
# `Notify.cap` bytes, so that a program that floods its socket holds up a round by that much at
# most. No headline can state it, since the step steps every event it is given.
flat_has "$daemon_code" 'for _ in [[]0:Linger[.]Session[.]Notify[.]perRound[]] do let some bytes ← read fd [(]USize[.]ofNat Linger[.]Session[.]Notify[.]cap[)] [|] continue if bytes[.]isEmpty then break h ← h[.]hear [(][.]read [(][.]notified bytes[.]data[.]toList[)][)]' \
  || fail "a round reads more notifications than Notify.perRound, or more of one than Notify.cap"
# The holder reads its program's terminal a bounded number of times a round, so that a program that
# never stops printing holds up neither its worker's word nor a key: a suite's program prints slower
# than the holder reads.
code_grep '^private def readsPerRound : Nat := 16$' Linger/Session/WorldCode/Daemon/Hold.lean > /dev/null \
  && code_grep 'for _ in [[]0:readsPerRound[]] do$' Linger/Session/WorldCode/Daemon/Hold.lean > /dev/null \
  || fail "a session's holder reads its program's terminal with no bound on the reads of a round"
# What a round did is said to the session's holder before anyone outside sees any of it: a worker
# that ended between the two would have shown what its session then lost, which only a crash at that
# instant shows.
[ "$(awk '/^def settle /,/^  return rt$/ { if (/rt[.]say [(][.]round round[)]/) print "said"; if (/flushConn/) print "shown" }' \
    Linger/Session/WorldCode/Daemon/Loop.lean | tr '\n' ' ')" = 'said shown ' ] \
  && [ "$(code_count 'flushConn' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 2 ] \
  || fail "a worker writes its clients what a round did before it said the round to its holder (settle)"
# Out of descriptors, a daemon tries to take a connection again only a second later: tried at once,
# each try would fail and the loop would spin, which costs a processor and changes no answer.
[ "$(code_count 'acceptAfter := some [(][(]← monotonicMs[)] [+] acceptRetryMs[)]' 'Linger/Session/WorldCode/Daemon/*.lean')" -eq 2 ] \
  && [ "$(code_count 'acceptAfter := some' 'Linger/Session/WorldCode/Daemon/*.lean')" -eq 2 ] \
  || fail "a daemon out of descriptors tries to take a connection again at once (acceptRetryMs)"
# A worker that crashes is gone at once, whatever memory it held: its holder keeps it from dumping a
# core.
[ "$(code_count '(^|[^[:alnum:]_])noCore[.]toBaseIO([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  || fail "a session's holder starts a worker that may dump a core, or keeps another process from it"
# A connection that cannot be set up leaves no descriptor open.
flat_has "$daemon_code" 'try setNonblock conn catch err => close conn throw err' \
  || fail "failed client setup must release its accepted descriptor"
# The driver alone holds the state it steps, and the runtime its effects change holds another
# meanwhile, so that an effect reads the state the driver gives it, never the runtime's.
effects_code="${daemon_code#*private def perform }"
effects_code="${effects_code%%def runEffect *}"
[ -n "$effects_code" ] && [ "$effects_code" != "$daemon_code" ] \
  && ! printf '%s\n' "$effects_code" | grep -qE '(^|[^[:alnum:]_.])rt[.]st([^[:alnum:]_]|$)' \
  || fail "an effect must read the session's state the driver gives it, not the runtime's"
# The program's own signals to a process group: `askProgram`'s two, which its session asks for
# (`stops_exactly`), and the end of a probe of a binary an upgrade names that has not answered in
# its time. A signal elsewhere could end what is not the session's.
group_signals="$(code_grep '(^|[^[:alnum:]_.])(kill|signalGroup) [(]?[[:alpha:]][[:alnum:]_]*[.][[:alpha:]]' \
    'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
[ "$group_signals" = 'Linger/Session/WorldCode/Daemon/Hold.lean: discard <| signalGroup program.pid ask.signal
Linger/Session/WorldCode/Daemon/Hold.lean: discard <| signalGroup program.pid sigcont
Linger/Session/WorldCode/Daemon/Writers.lean: discard <| (signalGroup child.pid 9).toBaseIO' ] \
  || fail "a program module signals a process group other than its session's program as the session asks, and a late probe:
$group_signals"
# No file system holds up a daemon's loop (`loop_off_disk`), its holder's or its worker's: a call
# that can wait on a disk or on another process goes to the writer the session's process names for
# it. Each module lists what it calls of the os package, which waits on neither: polls, reads and
# writes of the descriptors it holds, its signals, its terminal's ioctls, the clocks, an upgrade's
# exec and, the holder's, its terminal's other end, a device, and the start of a worker, whose exec
# the child waits for. Neither reads, writes or looks up a file, writes a standard stream or starts a
# process but that worker or a thread but the packing's, which reads nothing but memory, and the
# worker's calls the closures of the session's files only to hand them to the disk's writer.
# Linger.Session.Suites.Robust stalls the log and a read of the names directory; these see every call.
loop_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon/Loop.lean)"
hold_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon/Hold.lean)"
loop_opens='open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close read poll write writeAll winsizeSet'
hold_opens='open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close setNonblock read poll write accept'
flat_has "$loop_code" 'open Os[.]Shell [(]POLLIN POLLOUT POLLERR POLLHUP closedFd close read poll write writeAll winsizeSet signalRead echoOf monotonicMs realtimeS execImage[)]' \
  && flat_has "$hold_code" 'open Os[.]Shell [(]POLLIN POLLOUT POLLERR POLLHUP closedFd close setNonblock read poll write accept socketPair signalGroup signalChild sigcont signalRead peekNohang reapNohang monotonicMs spawnKeeping spawnReport ptyPeer noCore nap[)]' \
  && [ "$(code_count '(^|[^[:alnum:]_.])open Os([[:space:]]|[.]|$)' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])open Os([[:space:]]|[.]|$)' 'Linger/Session/WorldCode/Daemon/Hold.lean')" -eq 1 ] \
  && [ -z "$(code_grep '(^|[^[:alnum:]_])Os[.]Shell([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon/Loop.lean' \
        'Linger/Session/WorldCode/Daemon/Hold.lean' \
      | sed -E 's/^[^:]+:[0-9]+:[[:space:]]*//' | grep -Fvx -e "$loop_opens" -e "$hold_opens" \
        -e "match ← (Os.Shell.dedicated \"the session's packing\" pack).toBaseIO with" \
      | sed -E -e 's/$/ /' -e 's/Os[.]Shell[.]Pidfd([^.[:alnum:]_])/Pidfd\1/g' \
      | grep -E '(^|[^[:alnum:]_])Os[.]Shell([^[:alnum:]_]|$)')" ] \
  || fail "a daemon's loop calls the os package other than through its list of the calls that wait on no file system"
loop_waits="$(code_grep 'IO[.]FS|IO[.]Process|asTask|dedicated|Task[.]spawn|(^|[^[:alnum:]_])e?print(ln)?([[:space:](!]|$)|(^|[^[:alnum:]_])dbg|getStderr|getStdout|getStdin|(^|[^[:alnum:]_.])(Names|Paths|Resume|Inventory|Checkpoint|Record|Takeover|Migrate)[.]|removeFile|writeFile|setTimes|readFile|readBinFile|createFile|hardLink|createDir|(^|[^[:alnum:]_])(isDir|pathExists|readDir|metadata|walkDir|appPath|appDir|currentDir)([^[:alnum:]_]|$)|(^|[^[:alnum:]_.])(open|export)[[:space:]]+(IO|System)([^[:alnum:]_]|$)' \
    'Linger/Session/WorldCode/Daemon/Loop.lean' 'Linger/Session/WorldCode/Daemon/Hold.lean' \
  | sed -E 's/^[^:]+[/]([A-Za-z]+)[.]lean:[0-9]+:[[:space:]]*/\1: /')"
[ "$loop_waits" = "Loop: match ← (Os.Shell.dedicated \"the session's packing\" pack).toBaseIO with" ] \
  && flat_has "$hold_code" 'let [(]pid, starting[)] ← spawnKeeping [(]exe[.]getD h[.]own[)] words[.]toArray [(]h[.]handed [+][+] conns [+][+] #[[]theirs[]][)] return [(]ours, pid, starting[)]' \
  && flat_has "$hold_code" 'let some starting := h[.]starting [|] return [(]h, none[)] let why ← [(]spawnReport starting[)][.]toBaseIO close starting return [(][{] h with starting := none [}], why[.]toOption[.]join[)]' \
  && [ "$(code_count '(^|[^[:alnum:]_.])(spawnKeeping|spawnReport) ' 'Linger/Session/WorldCode/Daemon/Hold.lean')" -eq 3 ] \
  && flat_has "$loop_code" 'let pack : IO [(]Option ByteArray[)] := IO[.]lazyPure fun _ => M[.]pack rt[.]st rt[.]world' \
  || fail "a daemon's loop touches a file, starts a process but the holder's worker, whose exec it does not wait for, or a thread but the packing's, or writes a standard stream itself:
$loop_waits"
loop_disk="$(code_grep 'rt[.](saveCkpt|dropCkpt|saveFinal|dropFinal|saveRecord|refreshFiles|saveWrite|dropWrite|finalWrite|dropFinalWrite)([^[:alnum:]_]|$)' \
    'Linger/Session/WorldCode/Daemon/Loop.lean' | sed -E 's/^[^:]+:[0-9]+:[[:space:]]*//')"
expected_loop_disk='rt.saveCkpt st asked
rt.dropCkpt
rt.askSave (rt.saveWrite rt.st ask.wall) ask
rt.saveFinal flush st
rt.dropFinal
(rt.finalWrite (Linger.Session.process.fenceFlushes .release .final) st)
let records ← rt.records.ask (.write .record) (rt.saveRecord (.running (some seen)))
return (← rt.askSave (rt.saveWrite st ask.wall) ask, ())
return (← rt.askSave rt.dropWrite (← SaveAsk.now false), ())
let finals ← rt.finals.ask (.write .final) rt.dropFinalWrite
let records ← rt.records.ask (.write .record) (rt.saveRecord r)
let refreshing ← Writers.call .refresh rt.refreshFiles'
[ "$loop_disk" = "$expected_loop_disk" ] \
  || fail "the daemon's loop calls a closure of the session's files other than to hand it to the disk's writer:
$loop_disk"
# The image an upgrade replaces loses no line of its log: from the round that finds the log's writer
# at rest to the exec, the worker's loop says nothing and pumps its session for nothing
# (`log_lines_told`).
replace_spans="$(printf '%s\n' "$loop_code" | sed -n 's/.* private def upgradeTo \(.*\) execImage exe .*/\1/p'
  printf '%s\n' "$loop_code" | sed -n 's/.* unless ← rt[.]replacing do \(.*\) let (rt., why) ← upgradeTo id rt asker exe answered .*/\1/p')"
[ "$(printf '%s\n' "$replace_spans" | grep -c .)" -eq 2 ] \
  && [ "$(code_count 'execImage exe |upgradeTo id rt ' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 2 ] \
  && ! printf '%s\n' "$replace_spans" \
    | grep -Eq '(^|[^[:alnum:]_.])(report|reportNamed|say|refuse|refused|pump|eprint|eprintln|println|print)([^[:alnum:]_]|$)|Writers[.](say|call)' \
  || fail "the worker's loop says something, or pumps its session, between the round that finds its log at rest and an upgrade's exec, so that the image it replaces may lose a line of its log"
# Every wait sleeps through `Os.Shell.nap`, never past its deadline (`wait_ends`), or, with no
# deadline, through `Os.Shell.pause`, which of linger's modules `kill` alone calls, as it waits for
# a program to end. The program is every module but proofs, tests, suites and checks, which run
# apart from it.
sleeps="$(code_grep '(^|[^A-Za-z0-9_.])IO[.]sleep([^A-Za-z0-9_]|$)' 'Linger/*.lean' 'packages/*.lean' \
  | grep -v -e '^Linger/[^/]*/Proofs/' -e '^Linger/[^/]*/Tests/' -e '^Linger/[^/]*/Suites/' \
      -e '^packages/[^/]*/[^/]*/Proofs/' -e '^packages/[^/]*/[^/]*/Tests/' -e '^packages/[^/]*/[^/]*/Suites/' \
      -e '/WorldCode/Checks[.]lean:' \
  | cut -d: -f1 | sort | uniq -c | awk '{ printf "%s:%s ", $2, $1 }')"
[ "$sleeps" = "packages/os/Os/WorldCode.lean:2 " ] \
  || fail "a wait sleeps outside Os.Shell.nap and Os.Shell.pause: $sleeps"
[ "$(code_count '(^|[^A-Za-z0-9_.])pause [0-9]' 'Linger/*.lean')" -eq 1 ] \
  || fail "a wait of linger's modules, but kill's one, sleeps with no deadline"
# A daemon runs no tool (`Os.Lack`): `Tool.run` runs one, and `getcwdOf` runs lsof where there is no
# /proc, so among linger's program modules only the export (`Linger/Import/WorldCode.lean`), which
# the command line runs, asks `getcwdOf`, and none runs a tool itself; a daemon reads a process's
# words and directory with `cmdlineOf` and `dirOf`, which read /proc and run nothing.
tool_bad="$(code_grep '(^|[^[:alnum:]_])(getcwdOf|Tool[.]run)([^[:alnum:]_]|$)' 'Linger/*.lean' \
    'packages/*.lean' ':!packages/os/Os/WorldCode.lean' ':!Linger/Import/WorldCode.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' || true)"
[ -z "$tool_bad" ] || {
  printf '%s\n' "$tool_bad" >&2
  fail "a module a daemon may run asks a tool (Tool.run, getcwdOf); only the export may, Linger/Import/WorldCode.lean"; }
[ "$(code_count '(^|[^[:alnum:]_])(getcwdOf|Tool[.]run)([^[:alnum:]_]|$)' Linger/Import/WorldCode.lean)" -eq 1 ] \
  && code_grep '^[[:space:]]+Os[.]Shell[.]getcwdOf pid[.]toUInt32$' Linger/Import/WorldCode.lean > /dev/null \
  || fail "the export asks getcwdOf for a live session's directory once, and runs no tool itself"
# `termRaw` runs `/bin/stty` and `termRestore` sets a terminal at once (tcsetattr(3)), so only what
# runs on a person's terminal sets one: the attach client (`Linger/Session/WorldCode/Client.lean`)
# and the chooser (`Linger/Selector/WorldCode.lean`), never a daemon, `serve` or the Lean API.
stty_bad="$(code_grep '(^|[^[:alnum:]_])(termRaw|termRestore)([^[:alnum:]_]|$)' 'Linger/*.lean' \
    'packages/*.lean' ':!packages/os/Os/WorldCode.lean' ':!Linger/Session/WorldCode/Client.lean' \
    ':!Linger/Selector/WorldCode.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' \
    ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' || true)"
[ -z "$stty_bad" ] || {
  printf '%s\n' "$stty_bad" >&2
  fail "a module other than the attach client and the chooser sets a terminal (termRaw, termRestore)"; }
# A daemon hears its program end through its signal pipe (`stop_heard`, `Os.Signal.Piped`). Lean's
# runtime reaps each program it starts in the background, by its id, so that linger's own reap of it
# finds none, and on Linux, while a program it started runs, takes SIGCHLD from the pipe's handler.
# So the program starts a program through the runtime at three places alone, which only a command
# runs, never a daemon: `Tool.run`, `spawnDetached` and the chooser's attach. Everything else starts
# its programs on pipes whose ends linger keeps, or on a terminal, and reaps each itself.
runtime_starts="$(code_grep '(^|[^[:alnum:]_])Process[.](spawn|output|run)([^[:alnum:]_]|$)' 'Linger/*.lean' \
    'packages/*.lean' ':!Linger/*/Suites/*' ':!packages/*/Suites/*' ':!Linger/*/WorldCode/Checks.lean' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
os_code="$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode.lean)"
[ "$runtime_starts" = 'Linger/Selector/WorldCode.lean: let child ← IO.Process.spawn { cmd := executable, args := attach target readOnly }
packages/os/Os/WorldCode.lean: IO.Process.spawn
packages/os/Os/WorldCode.lean: IO.Process.spawn' ] \
  && flat_has "$os_code" 'holdingStdio <[|] IO[.]Process[.]spawn [{] cmd := "/bin/sh", args := #[[]"-c", detachScript, "sh", log, mask,' \
  && flat_has "$os_code" 'throw [(]← noThread s!"Tool[.]run for [{]exe[}]"[)] let child ← IO[.]Process[.]spawn [{] cmd := exe, args, cwd := some [(]System[.]FilePath[.]mk "/"[)], env,' \
  || fail "a program starts through Lean's runtime other than in Tool.run, spawnDetached or the chooser's attach, which no daemon runs: $runtime_starts"
# Nor does a declaration that makes or adopts a signal pipe, in a check or a suite as in the
# program, start one through the runtime, itself or by a declaration of the harness that does.
# Each declaration is read alone, from the line in column 0 that begins it to the next, without
# its doc comment, its backticked spans or its comments, as `G_STARTS` and `G_MAKES` say; with
# `G_NAMES`, the names of those that match `G_STARTS` are printed instead.
# shellcheck disable=SC2016  # $0 below is awk's record; single quotes are the point
PIPE_AWK='
BEGIN { mk = ENVIRON["G_MAKES"]; st = ENVIRON["G_STARTS"]; names = ENVIRON["G_NAMES"] }
function flush() {
  if (unit != "" && !doc) {
    if (names != "") {
      if (unit ~ st) {
        h = head; sub(/^.*(def|abbrev|instance)[[:space:]]+/, "", h); sub(/[[:space:]].*$/, "", h)
        print h; hits++ } }
    else if (unit ~ mk && unit ~ st) { printf "%s:%d: %s\n", file, line, head; hits++ } }
  unit = ""; doc = 0 }
FNR == 1 { flush() }
/^([/]-|@[[]|#|((private|protected|public|noncomputable|partial|unsafe|meta)[[:space:]]+)*(def|abbrev|instance|theorem|lemma|opaque|axiom|example|structure|inductive|class|section)([[:space:]]|$)|(namespace|end|mutual)([[:space:]]|$)|(open|variable)[[:space:]])/ {
  flush(); file = FILENAME; line = FNR; head = $0; doc = ($0 ~ /^[/]-/) }
{ code = ""; rest = $0
  sub(/^[[:space:]]*--.*$/, "", rest); sub(/[[:space:]]--[[:space:]].*$/, "", rest)
  while ((i = index(rest, "`")) > 0) {
    j = index(substr(rest, i + 1), "`")
    if (j == 0) break
    code = code substr(rest, 1, i - 1) " "
    rest = substr(rest, i + j + 1) }
  unit = unit " " code rest }
END { flush(); exit (hits > 0 ? 0 : 1) }'
runtime_re='(^|[^[:alnum:]_])Process[.](spawn|output|run)([^[:alnum:]_]|$)'
harness_starts="$(G_NAMES=1 G_STARTS="$runtime_re" awk "$PIPE_AWK" Verify/Harness.lean | sort -u \
  | sed 's/[.]/[.]/g' | paste -s -d '|' -)"
pipe_re='(^|[^[:alnum:]_])(signalPipe|adoptSignalPipe)([^[:alnum:]_]|$)'
lean_files="$(git ls-files -- '*.lean')"
# shellcheck disable=SC2086  # one tracked path per word
pipe_makers="$(G_MAKES="$pipe_re" G_STARTS='.' awk "$PIPE_AWK" $lean_files /dev/null || true)"
# shellcheck disable=SC2086  # one tracked path per word
pipe_bad="$(G_MAKES="$pipe_re" \
    G_STARTS="(^|[^[:alnum:]_.])((IO[.])?Process[.](spawn|output|run)|(Os[.]Shell[.])?(Tool[.]run|spawnDetached)|(Verify[.]Harness[.])?($harness_starts))([^[:alnum:]_]|\$)" \
    awk "$PIPE_AWK" $lean_files /dev/null || true)"
case "$harness_starts" in *spawnGuarded*) ;; *) fail "the gate no longer finds the harness's starts through Lean's runtime (spawnGuarded): $harness_starts" ;; esac
printf '%s\n' "$pipe_makers" | grep -q '^Linger/Session/WorldCode/Daemon[.]lean:' \
  || fail "the gate no longer finds the daemon's making of its signal pipe"
[ -z "$pipe_bad" ] || {
  printf '%s\n' "$pipe_bad" >&2
  fail "a declaration that makes or adopts a signal pipe starts a program through Lean's runtime, whose reaps and SIGCHLD handler take the pipe's"; }
