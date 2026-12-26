# The daemon's modules flattened to one line, for the ties that span their lines (`flat_has`): its
# start, its holder, its worker's loop and its writers.
daemon_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon.lean \
  Linger/Session/WorldCode/Daemon/Hold.lean Linger/Session/WorldCode/Daemon/Loop.lean \
  Linger/Session/WorldCode/Daemon/Writers.lean)"
# The cursor proofs describe pure values. These ties keep the runtime on the
# captured snapshot, bounded advances and one outbox a connection, the outbox
# `outbox_exact` states, which holds what the daemon owes its client. The delivery
# suite separately observes framing, prior/replay/live ordering and exit tails. Each repaint, an
# attach's, follows the size it shows (`clients_follow_size`), and an attach to a session that has
# not ended is told its saves' flags after its repaint (`saves_shown`).
session_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/CoreCode.lean)"
flat_has "$session_code" '[(]s, effs [+][+] focusEffects typist before s [+][+] [[][.]send c[.]id [(]Outbox[.]sized Vt[.]Vt[.]colCount Vt[.]Vt[.]rowCount s[.]vt[)], [.]replay c[.]id [(]Replay[.]start s[.]vt[)], [.]send c[.]id [(][.]saving s[.]told[.]failed s[.]told[.]late[)][]][)]' \
  && flat_has "$session_code" '[(]s, [.]send c[.]id [(]Outbox[.]sized Vt[.]Vt[.]colCount Vt[.]Vt[.]rowCount s[.]vt[)] :: [.]replay c[.]id [(]Replay[.]start s[.]vt[)] :: ending[.]told[.]map [(]Effect[.]send c[.]id[)][)]' \
  || fail "attach no longer captures its resulting snapshot"
code_grep '^[[:space:]]+box : Outbox[.]Box := Session[.]outbox[.]owing [.]empty false$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "each connection must keep what the daemon owes it in one outbox, through linger's outbox"
code_grep '^[[:space:]]+let some box := Session[.]outbox[.]send outbufCap c[.]box m [|] return [(]← rt[.]closeConn c[.]fd, true[)]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "a message the daemon sends a connection must go to its outbox, under outbufCap"
code_grep '^[[:space:]]+[|] [.]replay id plan => do$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "the runtime no longer receives the captured replay plan"
code_grep '^[[:space:]]+return [(]rt[.]setConn [{] c with box := Session[.]outbox[.]repaint c[.]box plan [}], false[)]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "the runtime no longer hands the captured replay plan to the connection's outbox"
code_grep '^[[:space:]]+let rt := [{] rt with paint := paint[.]fill [(]M[.]screen st[)] [}]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && code_grep '^[[:space:]]+st, exiting, .* paint := paint[.]follow [(]M[.]screen st[)] [}]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "a replay or a pump no longer brings the history's paints up to date"
! code_grep 'Replay[.]start|Render[.]restore' 'Linger/Session/WorldCode/Daemon*.lean' \
  || fail "the daemon must consume the captured cursor without constructing another repaint"
code_grep '^[[:space:]]+match Session[.]outbox[.]fill at[?] [(]Replay[.]nextWith paint Linger[.]Session[.]outputChunk[)] c[.]box with$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "replay advancement no longer uses the proved output chunk"
! code_grep 'Replay[.]next ' 'Linger/Session/WorldCode/Daemon*.lean' \
  || fail "the daemon steps a replay without the history's paints"
# Every client's outbox is written at a round's end alone (`settle`), and only once the round's word
# is whole with the session's holder (`Session.talk`): so what a client sees of a round is what the
# next worker takes the session up from, and a worker that ends before it said its round showed
# nobody any of it (`asked_done_once`, `workers_cost_nothing`). The word is said in one place, the
# note of every event the round stepped in it. A restart's repaint shows the session's terminal as
# it stands once its scanner passes no string (`Rt.standing`), which a flush passes the outbox,
# after the events of its round have run. Linger.Session.Suites.Crash kills workers at any instant
# and finds what the program wrote and was typed whole, in order and once.
flat_has "$daemon_code" 'def Rt[.]standing [(]rt : Rt M[)] : Option Terminal[.]Vt[.]Vt := if Linger[.]Session[.]Output[.]passes [(]M[.]scan rt[.]st[)] then none else some [(]M[.]screen rt[.]st[)]' \
  && [ "$(code_count 'flushConn rt[.]paint rt[.]standing' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])(flushConn|writeBox) ' 'Linger/Session/WorldCode/*.lean')" -eq 4 ] \
  || fail "a restart repaints the session's terminal other than as it stands between strings, or begins while the events at hand run"
flat_has "$daemon_code" 'def settle [(]rt : Rt M[)] : IO [(]Rt M[)] := do let note := if rt[.]stepped[.]isEmpty then [.]empty else Session[.]eventNotes[.]note rt[.]stepped[.]toList let round := [{] rt[.]round with note [}] let mut rt := [{] rt with round := [{][}], stepped := #[[][]] [}] if !rt[.]said [|][|] round != [{][}] then rt ← rt[.]say [(][.]round round[)] unless note[.]isEmpty do rt := [{] rt with noted := [(]rt[.]noted[.]1 [+] note[.]size, rt[.]noted[.]2[)], packing := rt[.]packing[.]map fun [(]task, rounds, bytes[)] => [(]task, rounds [+] 1, bytes [+] note[.]size[)] [}] rt := [{] rt with said := true [}] if rt[.]lost then return rt for c in rt[.]conns do if c[.]pending then match ← flushConn rt[.]paint rt[.]standing c with [|] none => rt ← rt[.]closeConn c[.]fd if !c[.]closing then rt := [{] rt with failed := rt[.]failed [+][+] [[]c[.]fd[.]toNat[]] [}] [|] some c => rt := rt[.]setConn c if let some c := rt[.]conn[?] c[.]fd then if c[.]closing [&][&] !c[.]pending then rt ← rt[.]closeConn c[.]fd return rt' \
  && [ "$(code_count '[.]say [(][.]round([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  || fail "a round's end shows a client something of the round before its word is whole with the session's holder, or says a round elsewhere, or one without the note of what it stepped"
# A pump's output is what the items its round took hold: as many as `readAhead` bytes of them, and
# one at least (`Session.worker.takes`, `no_item_sticks`), each what one read of the program's
# terminal gave its holder, at most `chunkCap` bytes, so that the output an outbox holds past its
# first mark, `burst` (`outbox_exact`), is at most a read past `readAhead` and its frames. The
# holder reads the terminal in one place, at most `readsPerRound` reads a round, while it reads
# (`Session.holder.reads`), and once more as the program ends.
[ "$(code_count '(^|[^[:alnum:]_.])read [(]?[[:alnum:]_.]*ptyFd' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && code_grep '^private def readsPerRound : Nat := 16$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && code_grep '^private def chunkCap : Nat := 65536$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && flat_has "$daemon_code" 'for _ in [[]0:readsPerRound[]] do unless h[.]ptyOpen [&][&] [(]last [|][|] Session[.]holder[.]reads h[.]kept[)] do break match ← [(]read h[.]ptyFd [(]USize[.]ofNat chunkCap[)][)][.]toBaseIO with [|] [.]ok [(]some bytes[)] => if bytes[.]isEmpty then break h ← h[.]hear [(][.]read [(][.]ptyOut bytes[.]data[.]toList[)][)]' \
  && [ "$(code_count '[.]ptyOut([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && flat_has "$daemon_code" 'let ahead := if rt[.]alone then rt[.]items[.]first 1 else rt[.]items[.]toList let n := Session[.]worker[.]takes rt[.]waited rt[.]taken [(]ahead[.]map [(]·[.]size[)][)] if n = 0 then return [(]rt, [[][]][)]' \
  && [ "$(code_count 'worker[.]takes([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*')" -eq 1 ] \
  || fail "a session's holder reads the program's terminal other than while it reads, a bounded number of reads a round, or its worker takes more items a round than Session.worker.takes says"
# A worker keeps what its holder tells as it is told (`Rt.hears`): a start, which tells again what
# no round took, takes the place of the items before it. While an item that waited as the worker
# began is the next (`Rt.alone`), the round steps it alone, reads no connection and admits none, so
# that nothing else of the round can end the worker; the worker says so to its holder before it
# steps it, and at no other time, since the holder counts the end of a worker that said it against
# that item (`no_item_sticks`); and what the worker passes over is what `Session.worker.passesOver`
# says, which its log then tells. Linger.Session.Suites.Crash plays the holder to a worker, and ends
# three in a row at one item.
for tie in \
  'def Rt[.]hears [(]rt : Rt M[)] : Hold[.]Told → Rt M [|] [.]start s => [{] rt with items := [.]none, owed := s[.]owed, deaths := s[.]deaths, waited := s[.]waiting, taken := 0 [}] [|] [.]item note => [{] rt with items := rt[.]items[.]push note [}] [|] [.]took bytes => let owed := rt[.]owed - bytes [{] rt with owed, ptyInFull := rt[.]ptyInFull [&][&] owed != 0 [}] [|] [.]mark => [{] rt with marked := true [}]' \
  'private def Rt[.]alone [(]rt : Rt M[)] : Bool := decide [(]rt[.]taken < rt[.]waited[)]' \
  'let events := events[.]flatten let kept := events[.]filter [(]!Session[.]worker[.]passesOver rt[.]deaths rt[.]taken ·[)] if kept[.]length < events[.]length then report s!"[^"]*" let rt ← if rt[.]alone [&][&] !kept[.]isEmpty then rt[.]say [.]alone else pure rt' \
  'return [(][{] rt with items := rt[.]items[.]drop n, taken := rt[.]taken [+] n, ended := rt[.]ended [|][|] ended, round := [{] rt[.]round with took := rt[.]round[.]took [+] n [}] [}], kept[)]' \
  'let waiting := rt[.]alone [|][|] [(]← rt[.]replacing[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a worker keeps what its holder tells, steps an item that waited, or passes one over, other than as Session.worker says: $tie"
done
[ "$(code_count '[.]say [.]alone([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count 'worker[.]passesOver([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*')" -eq 1 ] \
  || fail "a worker says that it steps an item alone, or passes one over, elsewhere than where it takes what waited"
# A worker that crashes is gone at once, whatever memory it held, and so costs its session no longer
# than its start: its holder keeps it, and so each worker, from dumping a core once the program has
# started, which keeps the limit it was given (`Os.Shell.noCore`), before it starts the first.
flat_has "$daemon_code" 'h ← h[.]launch exe conns[.]toArray for fd in conns do close fd while !h[.]over do h ← h[.]round h := [{] h with rounds := ← h[.]rounds[.]after [}]' \
  && [ "$(code_count '(^|[^[:alnum:]_])noCore[.]toBaseIO([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  || fail "a session's holder starts a worker that may dump a core, or keeps another process from it"
# No worker holds its holder's loop up, however stopped or busy it is: the holder's end of their
# channel never blocks, nor does its end of the program's terminal, and what either does not take
# at once waits for a later round (`Holding.flush`, `Holding.feed`). The loop polls the terminal's
# output, the program's notifications and each line people type on only while it reads them
# (`Session.holder.reads`, `Session.holder.hears`), and the keyboard only while it takes a line,
# since a poll that looks for what the round then leaves unread would never sleep. It hears what its
# worker said before what is typed, so that what a `send` was told it gave comes before what is
# typed after (Linger.Session.Suites.Keyboard).
for tie in \
  'let [(]ours, theirs[)] ← socketPair try setNonblock ours' \
  'try Writers[.]beginLoop if let [.]error err← noCore[.]toBaseIO then report s!"[^"]*" setNonblock h[.]ptyFd' \
  'let reads := Session[.]holder[.]reads h[.]kept let pty := [(]if reads then POLLIN else 0[)] [|][|][|] if Session[.]queue[.]owed h[.]input != 0 [&][&] !h[.]hung then POLLOUT else 0' \
  'if reads then h[.]notifyFd[.]getD closedFd else closedFd,' \
  'let admits := h[.]lines[.]length < linesCap && h[.]acceptAfter[.]all [(]now ≥ ·[)] if let some retryAt := h[.]acceptAfter then if now < retryAt then deadlines := retryAt :: deadlines let lines := [(]Session[.]holder[.]hears h[.]kept[)][.]map UInt32[.]ofNat' \
  'if admits then h[.]keysFd[.]getD closedFd else closedFd[]] [+][+] lines[.]toArray' \
  'for fd in lines do if [(]Session[.]holder[.]hears h[.]kept[)][.]contains fd[.]toNat then match ← [(]read fd [(]USize[.]ofNat chunkCap[)][)][.]toBaseIO with [|] [.]ok [(]some bytes[)] => unless bytes[.]isEmpty do h ← h[.]hear [(][.]typed fd[.]toNat bytes[)] [|] _ => h ← h[.]hear [(][.]left fd[.]toNat[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a session's holder may wait for its worker or its program, or polls for what it does not read: $tie"
done

# A logically closed peer still owns its transport until it drains or expires.
# It therefore counts towards admission, and ordinary polls must retire it
# before taking the fd snapshot. Deadlines use Nat and the same grace constant
# as shutdown, the process's `drainTimeoutMs`. A repeated close cannot buy another grace period.
code_grep '^[[:space:]]+closeBy : Option Nat := none$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "transport close deadlines no longer use Nat"
[ "$(code_count '^[[:space:]]+let deadline := [(]← monotonicMs[)] [+] Linger[.]Session[.]process[.]drainTimeoutMs$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "ordinary close and shutdown must share the Nat drain deadline"
code_grep '^[[:space:]]+if c[.]closeBy[.]any [(]now ≥ ·[)] then$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "retired transport expiry no longer checks its fixed deadline"
flat_has "$daemon_code" 'return [(]rt[.]setConn [{] c with closeBy := some deadline, framer := Session[.]framer[.]start [}], true[)]' \
  || fail "logical close no longer reports removal while retaining accepted bytes, or keeps what its framer holds"
awk '
  /^  [|] [.]close id =>/ { inclose = 1 }
  inclose && /if c[.]closing then/ { guarded = 1 }
  inclose && /closeBy := some deadline/ { checked++; if (!guarded) bad = 1 }
  /^  [|] [.]writePty / { inclose = 0 }
  /^def pollRound / { inpoll = 1 }
  inpoll && /let rt ← refreshRound rt now/ { refreshed = 1 }
  inpoll && /let rt ← expireConns rt now/ { expired = 1; if (!refreshed) bad = 1 }
  inpoll && /let polled := rt[.]conns/ { frozen++; if (!expired) bad = 1 }
  /^private def refuse / { inpoll = 0 }
  END { exit (checked != 1 || frozen != 1 || bad) }
' Linger/Session/WorldCode/Daemon/Loop.lean \
  || fail "repeated-close guard, refresh-before-expiry or expire-before-poll-snapshot ordering changed"
code_grep '^[[:space:]]+deadlines := deadline :: deadlines$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "ordinary polling ignores close deadlines"
# A daemon sleeps until its earliest deadline (`poll_wakes`, over the world claim `Poll.Sleeps`,
# which its check and the quiet suite test), the next refresh of the times of the files it keeps
# where a cleaner may clean among them, so that it never sleeps past it (`files_outlast_cleaners`):
# the round's one poll waits the process's `pollTimeout` of the deadlines it gathered, the
# refresh's added last. So does its holder, of its own deadlines: its next worker's start, the next
# try to start its log's thread and, without a signal pipe, its next look at its program and at the
# workers that ended.
printf '%s\n' "$daemon_code" \
  | CG_RE='(^|[[:space:]])deadlines := [(]rt[.]refreshedAt[.]getD now [+] P[.]refreshMs[)] :: deadlines let accepting := .* try revs ← poll fds evts [(]P[.]pollTimeout now deadlines[)] catch err => rt := rt[.]fails([[:space:]]|$)' awk "$CODE_AWK" >/dev/null \
  && flat_has "$daemon_code" 'let mut deadlines : List Nat := [(]h[.]due[.]map [(]·[.]2[)][)][.]toList if let some due := restartAt then deadlines := due :: deadlines -- without a pipe the program.s end, and a worker.s, are asked for if h[.]signals[.]isNone [&][&] [(]h[.]ending[.]isNone [|][|] !h[.]gone[.]isEmpty[)] then deadlines := [(]now [+] if h[.]ptyOpen then 1000 else h[.]reapWaitMs[)] :: deadlines' \
  && [ "$(code_count 'poll fds evts [(]P[.]pollTimeout now deadlines[)]$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ "$(code_count '^[[:space:]]+let P := Linger[.]Session[.]process$' 'Linger/Session/WorldCode/Daemon/*.lean')" -eq "$(code_count '(^|[^[:alnum:]_])let P := ' 'Linger/Session/WorldCode/Daemon/*.lean')" ] \
  || fail "a daemon's poll waits other than Session.process.pollTimeout of its deadlines, the next refresh's among them"
# A failed round ends no session (`failures_survived`): a round of the holder's or of the worker's
# whose poll raises an error, and one of the holder's whose read or write of the program's terminal,
# or ask whether the program ended, does, marks itself failed (`Rounds.fails`) and goes on with what
# it read; a poll that fails finds nothing ready but the signal pipe and the program's pidfd, so
# that the round reads the pipe and asks after the program's end without waiting. After every round
# of the holder's loop, of the worker's and of a release that holds the name, the process naps as
# the session's process says (`Failures.nap`), its log tells the failure as the process says
# (`Failures.tells`), and it gives the session up only as the process says (`Failures.givesUp`),
# which never does (`Rounds.after`). An error the worker's loop has no answer for ends that worker
# alone, whose holder starts another, at once, or, once two in a row failed, ending soon after their
# start (`Failures.soon`, `Holding.died`) or having said no round, after a nap as after a round that
# failed: no other module reads those fields of the process. Linger.Session.Suites.Robust holds a
# daemon to one descriptor, so that its polls fail, and checks that its session survives, its
# program running, and that its log tells the failure once and the recovery once.
for tie in \
  'let mut revs := [(]Array[.]replicate fds[.]size 0[)][.]set! 2 [(]if rt[.]signals[.]isSome then POLLIN else 0[)] try revs ← poll fds evts [(]P[.]pollTimeout now deadlines[)] catch err => rt := rt[.]fails s!"[^"]*"' \
  'let mut revs : Array UInt32 := [(][(]Array[.]replicate fds[.]size 0[)][.]set! 2 [(]if watchSignals then POLLIN else 0[)][)][.]set! 4 [(]if watchTaken then POLLIN else 0[)] try revs ← poll fds evts [(]P[.]pollTimeout now deadlines[)] catch err => h := [{] h with rounds := h[.]rounds[.]fails s!"[^"]*" [}]' \
  '[|] [.]error err => -- the terminal stays open, and the next round reads it again h := [{] h with rounds := h[.]rounds[.]fails s!"[^"]*" [}] break' \
  'match ← [(]programEnd h[.]program[)][.]toBaseIO with [|] [.]error err => -- the program runs on, as far as the holder knows, and a later round asks again h := [{] h with rounds := h[.]rounds[.]fails s!"[^"]*" [}]' \
  'catch err => -- the round fails, and what it did not write waits for the next round.s write h := [{] h with rounds := h[.]rounds[.]fails s!"[^"]*" [}] pure [.]full' \
  'def Rt[.]fails [(]rt : Rt M[)] [(]what : String[)] : Rt M := [{] rt with rounds := rt[.]rounds[.]fails what [}]' \
  'def Rounds[.]fails [(]r : Rounds[)] [(]what : String[)] : Rounds := [{] r with failure := r[.]failure <[|]> some what [}]' \
  'private def Holding[.]died [(]h : Holding[)] : IO Holding := do h[.]hear [(][.]died [(]Linger[.]Session[.]Failures[.]soon h[.]startedAt [(]← monotonicMs[)][)][)]' \
  '[|] [.]run exe failed => do let napped := if failed < 2 then none else some [(]Linger[.]Session[.]Failures[.]nap Linger[.]Session[.]process h[.]napped[)] return [{] h with napped, due := some [(]exe, [(]← monotonicMs[)] [+] napped[.]getD 0[)] [}]' \
  'if at[?] ≤ now then h ← h[.]launch exe' \
  'if Linger[.]Session[.]Failures[.]givesUp P since now then throw' \
  'let tell := Linger[.]Session[.]Failures[.]tells P r[.]told now' \
  'let napped := Linger[.]Session[.]Failures[.]nap P [(]r[.]streak[.]map [(]·[.]napped[)][)] discard <[|] nap [(]now [+] napped[)] napped'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a failed round ends a session, or the daemon naps, tells or gives up other than as Linger.Session.Failures says: $tie"
done
[ "$(code_count 'rounds := ← (rt|h)[.]rounds[.]after [}]$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 3 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])h[.]launch([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ -z "$(code_grep '(^|[^[:alnum:]_])(failedNapMs|failedNapCapMs|failedLogMs|failedForMs)([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/Session/CoreCode/Process.lean')" ] \
  || fail "a round of the holder's loop, of its worker's or of a release goes on without napping and telling as Linger.Session.Failures says, or the program reads the failure fields of the process outside its bundle"
# A writer's thread that could not start, as on a host at its limit of processes, is tried again
# (`loop_off_disk`): at a deadline of the loop's poll, which each round adds while one is missing,
# and never after a nap, so that its tries hold up neither the session's answers nor its output;
# as long after each try that failed as the session's process says (`Process.restartAfter`, which
# `loop_off_disk` holds to `Failures.nap`), of how long the loop let pass before it, the first try
# after the start's; and its log tells the tries that failed as the process says
# (`Failures.tells`), and the daemon gives its session up for them only as the process says
# (`Failures.givesUp`), which never does. No try marks a round failed, and none naps: the restart
# calls no `nap`, and only the poll round calls it. Linger.Session.Suites.Robust runs a daemon's
# writers in a process of its own whose limit of processes keeps them from starting, and checks
# its tries' waits, that its log tells them, and that the threads run once the limit is back. A
# session's holder tries for its own, its log's among them, as its worker does.
for tie in \
  'let waits := Linger[.]Session[.]process[.]restartAfter none missing[.]set [(]if absent[.]isEmpty then [{][}] else [{] writers := absent, due := now [+] waits, waits, since := now, told := some now, count := 1 [}][)]' \
  'let P := Linger[.]Session[.]process let m ← missing[.]get if m[.]writers[.]isEmpty then return none let some rt ← current[.]get [|] return none if now < m[.]due then return some m[.]due' \
  'for w in m[.]writers do match ← [(]Worker[.]start s!"[^"]*"[)][.]toBaseIO with [|] [.]ok worker => workers := workers [+][+] [[][(]w, worker[)][]] [|] [.]error err => still := still [+][+] [[]w[]] failures := failures [+][+] [[]err[]] current[.]set [(]some [{] rt with workers [}][)]' \
  'if Linger[.]Session[.]Failures[.]givesUp P m[.]since now then throw' \
  'let tell := Linger[.]Session[.]Failures[.]tells P m[.]told now if tell then' \
  'let waits := P[.]restartAfter [(]some m[.]waits[)] missing[.]set [{] m with writers := still, due := now [+] waits, waits, count := m[.]count [+] 1, told := if tell then some now else m[.]told, untold := if tell then 0 else untold [}] return some [(]now [+] waits[)]' \
  'def pollRound [(]rt : Rt M[)] [(]limitMs : Option Nat := none[)] : IO [(]Rt M × List Event[)] := do let P := Linger[.]Session[.]process let now ← monotonicMs let restartAt ← Writers[.]restart now let rt ← refreshRound rt now' \
  'def Holding[.]round [(]h : Holding[)] : IO Holding := do let P := Linger[.]Session[.]process let now ← monotonicMs let restartAt ← Writers[.]restart now' \
  'if let some limit := limitMs then deadlines := [(]now [+] limit[)] :: deadlines if let some due := restartAt then deadlines := due :: deadlines'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a writer's thread that could not start is tried again other than at a deadline of the loop's poll, as Session.process.restartAfter says, telling and giving up as Linger.Session.Failures says: $tie"
done
[ "$(code_count 'Writers[.]restart([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 2 ] \
  && awk '
    /^def restart / { inrestart = 1; next }
    inrestart && /^(\/--|def |private |theorem |end )/ { inrestart = 0 }
    inrestart && /(^|[^[:alnum:]_.])(nap|sleep|fails)([^[:alnum:]_]|$)/ { bad = 1 }
    END { exit bad }
  ' Linger/Session/WorldCode/Daemon/Writers.lean \
  || fail "a try to start a writer's thread again is made other than once each poll round, or naps, sleeps or marks the round failed"
# Each poll round of a session's worker refreshes those files' times first, when the session's
# process says they are due (`refreshDue`), the files the process lists (`refreshed`), in the one
# runtime a worker builds, a new image's too, whose first round refreshes them (`work`). It hands
# the refresh to the writer of the disk (`Writers.call`, `loop_off_disk`), one at a time: a refresh
# due while the last is still on its way waits for the next.
flat_has "$daemon_code" 'private def refreshRound [(]rt : Rt M[)] [(]now : Nat[)] : IO [(]Rt M[)] := do let mut rt := rt if let some task := rt[.]refreshing then if ← IO[.]hasFinished task then if let [.]error err[[:space:]]*← IO[.]wait task then report s!"[^"]*" rt := [{] rt with refreshing := none [}] unless Linger[.]Session[.]process[.]refreshDue rt[.]refreshedAt now do return rt if rt[.]refreshing[.]isSome then return [{] rt with refreshedAt := some now [}] let refreshing ← Writers[.]call [.]refresh rt[.]refreshFiles return [{] rt with refreshing := some refreshing, refreshedAt := some now [}]' \
  || fail "a daemon refreshes its files' times other than when the session's process says they are due"
flat_has "$daemon_code" 'private def refreshFiles [(]id : String[)] : IO Unit := do let dirs ← Paths[.]dirs for path in Linger[.]Session[.]process[.]refreshed dirs[.]sockets dirs[.]state id do discard <[|] Os[.]Shell[.]setTimes path none' \
  || fail "a daemon refreshes the times of other files than the session's process lists"
[ "$(code_count 'refreshFiles := refreshFiles id' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])refreshRound([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "a runtime a daemon builds for its session does not refresh its files, or a round refreshes them other than first"
code_grep '^[[:space:]]+let accepting := rt[.]conns[.]length < maxClients && rt[.]acceptAfter[.]all [(]now ≥ ·[)] && !waiting$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "listener admission must count every transport, honor its retry deadline and admit none while an upgrade waits"
code_grep '^[[:space:]]+let mut evts : Array UInt32 := #[[][(]if accepting then POLLIN else 0[)], POLLIN, POLLIN[]]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "listener polling no longer uses the admission guard"
code_grep '^[[:space:]]+for _ in List[.]range [(]maxClients - rt[.]conns[.]length[)] do$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "accept budget no longer includes retired transports"
[ "$(code_count '^[[:space:]]+let polled := rt[.]conns$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])poll fds ' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])poll fds ' 'Linger/Session/WorldCode/Daemon/Hold.lean')" -eq 1 ] \
  || fail "a session's holder or its worker polls other than once, in its poll round, which freezes its fd set"
[ "$(code_count '^[[:space:]]+for c in polled do$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "fd construction and readiness must use the same frozen connections"
# A session that ended is served by the loop's own rounds until its name is free (`endedRound`), so
# that it answers every request meanwhile, as `ended_answers` says it answers them: each steps every
# event its poll gathered, says the round to its holder and then shows it (`settle`), and hears each
# write that is over (`collectAll`), so that what waits for them decides as they stand then. The
# connections its ending told are let go first, each of them closed once it read what it was owed or
# as its one grace period, the process's `drainTimeoutMs`, ends, and one that connects meanwhile is
# not waited for (`drain`).
for tie in \
  'private def endedRound [(]limitMs : Option Nat[)] [(]rt : Rt M[)] : IO [(]Rt M[)] := do let [(]rt, events[)] ← pollRound rt limitMs let now ← monotonicMs let events ← observing rt events let stepped ← settle [(]← pump [{] rt with exiting := false [}] [(]events [+][+] [[][.]tick now[]][)][)] let [(]rt, _[)] ← collectAll [{] stepped with exiting := true [}] return [{] rt with rounds := ← rt[.]rounds[.]after [}]' \
  'let mut rt := rt for c in rt[.]conns do rt := [(]← runEffect rt [(][.]close c[.]fd[.]toNat[)][)][.]1 let gone := [(]M[.]peers rt[.]st[)][.]map fun peer => Event[.]closed peer[.]id rt ← settle [(]← pump [{] rt with exiting := false [}] gone[)] rt := [{] rt with exiting := true [}] let deadline := [(]← monotonicMs[)] [+] Linger[.]Session[.]process[.]drainTimeoutMs while !rt[.]lost [&][&] rt[.]conns[.]any [(]·[.]closeBy[.]any [(]· ≤ deadline[)][)] do rt ← endedRound [(]some saveCheckMs[)] rt return rt'; do
  flat_has "$daemon_code" "$tie" \
    || fail "an ended session is served other than by the loop's rounds until its name is free, or its connections are let go before they read what they were owed: $tie"
done

# A client read failure is local to that peer. The close frame cannot prove an
# IO catch exists: tie errors and EOF to the same fd retirement and pure event.
# Every retirement goes through Rt.closeConn, so its body is tied too: it closes
# the fd, once, while the runtime's record of its open transports holds it, then
# forgets that transport alone. Every admission joins the record (`Rt.admit`), and
# the loop's cleanup closes what the record holds, never what the copy of the
# runtime an earlier step left lists: Linger.Session.Suites.Delivery fails a round
# after a close, and after an admission, and hears each connection closed once.
# Linger.Session.Suites.Robust closes an unread reply and requires the original shell to run again.
# A read reaches the session only through its connection's framer (`Framer`), which the daemon
# keeps through linger's framing, `Linger.Session.framer`, the framing `framing_exact` states, and
# reads into only while it holds nothing, so that it holds at most a fifth of one read's bytes in
# messages, and one more, and which gives the session one release a round: the input before its
# first request, and that request, so that a round does the work of one request a connection,
# however many a read carried, and every message its bytes decode, in order, each stepped once the
# effects of the one before have run, so that every request is answered, one reply each
# (`Session.Bounds`). The poll does not wait while a framer holds a message, a holding connection is
# not polled for input, and while an upgrade waits for the framers no connection is read. The daemon
# makes no read, message or malformed event of its own, and names one only in `observing`'s pattern.
# Linger.Session.Suites.Robust writes two requests at once and hears both answered, and a history
# flood leaves another connection answered; Linger.Session.Suites.Upgrade asks an upgrade while
# another connection's framer holds requests and hears every one answered.
# The round that raises the session's ending, its program's end or a stop signal, as the session's
# process ends the round (`Session.endOfRound`), reads each open connection once more, without
# waiting, and gives the session, ahead of the ending's events, the fences its framer then holds
# ahead of any other message (`Session.framer.fences`), which the session answers before it ends
# (`framing_exact`): no connection is read elsewhere, and no fence released another way.
# Linger.Session.Suites.Delivery hears three fences of one read and three of two reads answered
# before the ending, a fence behind input unanswered, and a socket that holds more than two reads
# of fences give the ending's round two reads and no more.
flat_has "$daemon_code" 'if r [&][&][&] ready != 0 [&][&] !Session[.]framer[.]holds current[.]framer [&][&] !waiting then let received ← try read c[.]fd 65536 catch _ => pure none match received with [|] some bs => if bs[.]size > 0 then rt := rt[.]setConn [{] current with framer := Session[.]framer[.]take current[.]framer bs[.]toList [}] [|] none => rt ← rt[.]closeConn c[.]fd events := events [+][+] [[][.]closed c[.]fd[.]toNat[]]' \
  || fail "client read errors must close only that peer through the proved transition, and a read must reach the session through its framer, only while it holds nothing and no upgrade waits"
flat_has "$daemon_code" 'if let some current := [(]rt[.]conn[?] c[.]fd[)][.]filter [(]·[.]reads[)] then let [(]framer, released[)] := Session[.]framer[.]release current[.]framer c[.]fd[.]toNat rt := rt[.]setConn [{] current with framer [}] events := events [+][+] released' \
  || fail "a connection's events must reach the session one release of its framer a round, through Linger.Session.framer, and none while the replies and notices its outbox holds pass outbufCap"
code_grep '^def Conn[.]reads [(]c : Conn[)] : Bool := Session[.]outbox[.]reads outbufCap c[.]box$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && code_grep '^def Conn[.]pending [(]c : Conn[)] : Bool := Session[.]outbox[.]busy c[.]box$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "whether the daemon reads a connection, or owes it output, is other than its outbox says under outbufCap"
[ "$(code_count 'framer[.](take|release)([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 2 ] \
  || fail "the daemon feeds or releases a connection's framer outside its one read and its one release a round"
flat_has "$daemon_code" 'let [(]fenced, told[)] := P[.]endOfRound [(]P[.]stopOf heard[)] ended if fenced then for c in rt[.]conns do if !c[.]closing then let received ← try read c[.]fd 65536 catch _ => pure none let [(]framer, fences[)] := Session[.]framer[.]fences c[.]framer c[.]fd[.]toNat [[][(]received[.]getD ByteArray[.]empty[)][.]toList[]] rt := rt[.]setConn [{] c with framer [}] events := events [+][+] fences return [(]rt, events [+][+] told[)]' \
  || fail "the round that raises the session's ending must give the session, ahead of the ending's events, each open connection's fences, after one more read, through Linger.Session.framer"
[ "$(code_count 'framer[.]fences([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 1 ] \
  || fail "the daemon releases a connection's fences outside the round that raises the session's ending"
[ "$(code_count 'read c[.]fd([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 2 ] \
  || fail "the daemon reads a connection outside its round's one read and the ending's one more"
# Nor does the poll wait while the round holds events it collected before it polls, the ends of the
# transports that failed since the last round (`settle`) and what it heard of the session's saves
# (`collectSave`, `lateSave`), which come first among the round's events, or an item its holder told
# that no round has taken: a quiet session's poll would hold them, and what they tell its clients,
# until some other event or the next refresh. Linger.Session.Suites.Robust hears a failed save at a
# session's cadence told in an attached client's title, and the next cadence's save land, with
# nothing else happening.
flat_has "$daemon_code" 'if rt[.]conns[.]any fun c => Session[.]framer[.]holds c[.]framer [&][&] c[.]reads then deadlines := now :: deadlines -- the round steps the events it holds without waiting: a quiet session.s poll would hold them, -- and what they tell the session.s clients, until some other event or the next refresh if !held[.]isEmpty [|][|] rt[.]items[.]size != 0 then deadlines := now :: deadlines' \
  || fail "the poll must not wait while a connection the daemon reads holds a message in its framer, or while the round holds events it collected, or items its holder told, before it polls"
flat_has "$daemon_code" 'let [(]rt, saved[)] ← collectSave rt let [(]rt, late[)] := lateSave rt now -- the events the round holds before it polls, which come first and which its poll does not wait -- for; the round.s other collections give none let held := rt[.]failed[.]map Event[.]closed [+][+] saved [+][+] late let rt ← collectFinal [(]← collectRecord [{] rt with failed := [[][]] [}][)]' \
  && flat_has "$daemon_code" 'let ready : UInt32 := POLLIN [|][|][|] POLLHUP [|][|][|] POLLERR let mut events : List Event := held' \
  || fail "the events a round holds before it polls must be the ends of the transports that failed and what it heard of the session's saves, and come first among its events"
flat_has "$daemon_code" 'evts := evts[.]push [(][(]if c[.]closing [|][|] Session[.]framer[.]holds c[.]framer [|][|] waiting [|][|] !c[.]reads then 0 else POLLIN[)] [|][|][|] [(]if c[.]pending then POLLOUT else 0[)][)]' \
  || fail "a connection whose framer holds a message, or whose outbox holds replies and notices past outbufCap, or any while an upgrade waits, must not be polled for input"
flat_has "$daemon_code" 'let some probe := rt[.]probing [|] return [{] rt with probing := some [(]← Writers[.]probe exe #[[]"[^"]*"[]][)] [}] unless ← rt[.]replacing do return [(]← settle rt[)] if rt[.]conns[.]any fun c => Session[.]framer[.]holds c[.]framer [&][&] c[.]reads then return [(]← settle rt[)]' \
  || fail "an upgrade waits, without refusing, while a connection the daemon reads holds a message in its framer, and for no other"
[ "$(code_count '[.](bytes|msg|malformed)([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 1 ] \
  || fail "the daemon makes a read, message or malformed event outside its connections' framer"
flat_has "$daemon_code" 'def Rt[.]closeConn [(]rt : Rt M[)] [(]fd : UInt32[)] : IO [(]Rt M[)] := do if ← rt[.]owned[.]modifyGet fun fds => [(]fds[.]contains fd, fds[.]erase fd[)] then close fd return [{] rt with conns := rt[.]conns[.]filter [(]·[.]fd != fd[)] [}]' \
  || fail "Rt.closeConn must close the fd, once, while the record of open transports holds it, before it forgets only that connection"
flat_has "$daemon_code" 'def Rt[.]admit [(]rt : Rt M[)] [(]c : Conn[)] : IO [(]Rt M[)] := do rt[.]owned[.]modify [(]· [+][+] [[]c[.]fd[]][)] return [{] rt with conns := rt[.]conns [+][+] [[]c[]] [}]' \
  || fail "an admitted transport must join the record of open transports"
[ "$(code_count 'conns := rt[.]conns [+][+]' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  || fail "the daemon admits a transport outside Rt.admit"
! flat_has "$daemon_code" 'for c in [(]?(← )?(rt|latest[.]get)[)]?[.]conns do close c[.]fd' \
  || fail "the daemon closes a transport a copy of the runtime lists"
# The signal pipe's handlers stay until the process exits and write to its write end whenever a
# signal comes, as the system's stop may once the session has ended, so no daemon closes either
# end: the number of an end it closed may be another descriptor's by then, an off-loop write's
# (the delivery suite's signal-after).
! flat_has "$daemon_code" 'if let some fd := [(]?(rt|[(]← latest[.]get[)])[.]signal(s|Write) then close fd' \
  && ! code_grep '(^|[^[:alnum:]_])close [(]?(rt[.])?(signals|signalWrite|sigRead|sigWrite)([^[:alnum:]_]|$)' \
    'Linger/Session/WorldCode/*.lean' \
  || fail "the daemon closes its signal pipe, whose handlers write to the number whenever a signal comes"
# A round of the holder's reads at most `Notify.perRound` of the program's notifications, each one
# datagram of at most `Notify.cap` bytes, and tells its worker each as one `notified` event, which
# the daemon makes nowhere else: a program that floods its socket holds up a round by that many
# reads at most. No headline can state it, since the step steps every event it is given.
flat_has "$daemon_code" 'for _ in [[]0:Linger[.]Session[.]Notify[.]perRound[]] do let some bytes ← read fd [(]USize[.]ofNat Linger[.]Session[.]Notify[.]cap[)] [|] continue if bytes[.]isEmpty then break h ← h[.]hear [(][.]read [(][.]notified bytes[.]data[.]toList[)][)]' \
  || fail "a round reads more notifications than Notify.perRound, or more of one than Notify.cap"
[ "$(code_count '[.]notified([^[:alnum:]_]|$)' 'Linger/*/WorldCode/*.lean')" -eq 1 ] \
  || fail "a notified event comes from outside a round's bounded notification reads"
# A session runs exactly the program and words it was given (the process's `programOf`, the
# `runs_what_was_asked` headline), and without a command Env.shellOf's program, which an unset or
# empty SHELL makes sh (shellOf_absent): the SHELL of the command that began the daemon, which
# that command handed it, as `serve`'s `handed`, and never the daemon's own, read only then and as
# the process reads a variable that names a path (`Start.varOf`), so that one whose bytes are not
# UTF-8 starts nothing, which the daemon tells its command on the line that command says before it
# begins a daemon, and an attach's daemon says in its log on a line that names the session
# (`refuse`). Linger.Session.Suites.Agent creates sessions with both, and begins daemons handed a
# SHELL and a HOME that are not UTF-8.
for tie in \
  'let refuse [(]why logged : String[)] : IO Unit := do tell [(][.]failed Linger[.]Os[.]Answer[.]notDone[.]code[.]toUInt8 why[.]toUTF8[.]toList[)] if start[.]isNone then report s!"linger: [{]logged[}]"' \
  'let mut shell : Option String := none if argv[.]isEmpty then match pathVar "SHELL" with [|] [.]error why => refuse why [(]didNot resumes why[)] return [|] [.]ok value => shell := value' \
  'let [(]prog, args[)] := Linger[.]Session[.]process[.]programOf [(]Linger[.]Os[.]Env[.]shellOf shell[)] argv'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a session's program bypasses Session.process.programOf, Env.shellOf or Start.varOf: $tie"
done
[ "$(code_count 'pathVar' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 3 ] \
  || fail "a daemon reads a variable other than SHELL and HOME of what its command handed it, or reads one twice"
# The program starts with exactly the environment the process makes of the entries of the command
# that began its daemon, which that command handed the daemon, byte for byte, whatever the shell
# that started the daemon changed of the daemon's own environment: each entry as it is but
# linger's own and those of the session's variables, which follow, its notification socket's path
# among them (`Start.programEnv`, `environment_exact`, over the world claim `Os.Env.Lists`, which
# its check and the agent suite test), and no other entry, as `Os.Shell.trySpawnPty` hands its
# `env` to the exec whole; it starts without what `Start.reset` resets (`start_clean`, over the
# world claim `Spawn.Clean`, which its check and the agent suite test); a program that cannot
# start reports `Start.failureStatus` (`failureStatus_exact`), one given more words and
# environment than an exec takes among them; `info` reports the start as `Start.metadata` says
# (`metadata_dirs`); and a session started new holds its starter's name as `Start.started` gives
# it, a resumed one the fields it saved (`started_by_kept`). The daemon asks the operating system
# with exactly these, each through the process, `Linger.Session.process`, and starts no other
# program on a terminal.
for tie in \
  'trySpawnPty [(]UInt32[.]ofNat [(]Terminal[.]Vt[.]clampDim vt0[.]colCount[)][)] [(]UInt32[.]ofNat [(]Terminal[.]Vt[.]clampDim vt0[.]rowCount[)][)] cwd prog args [(]resetOf Linger[.]Session[.]process[.]reset[)] [(]some [(][(]Linger[.]Session[.]process[.]programEnv id notifyPath entries[)][.]toArray[.]map List[.]toByteArray[)][)]' \
  'private def resetOf [(]reset : Linger[.]Session[.]Spawn[.]Reset[)] : SpawnReset := [{] dispositions := reset[.]dispositions, mask := reset[.]mask, descriptors := reset[.]descriptors, hugePages := reset[.]hugePages [}]' \
  'tell [(][.]failed [(]Linger[.]Session[.]process[.]failureStatus failure[)] why[.]toUTF8[.]toList[)]' \
  'private def failureOf : SpawnFailure → Linger[.]Session[.]Spawn[.]Failure [|] [.]directory why => [.]directory why [|] [.]notFound why => [.]notFound why [|] [.]notRunnable why => [.]notRunnable why [|] [.]tooBig why => [.]notRunnable why' \
  'if let [.]error reported := spawned then let failure := failureOf reported' \
  'let fields := match restore with [|] some [(]_, saved[)] => saved [|] none => Linger[.]Session[.]process[.]started client let metadata [(]pid : String[)] := Linger[.]Session[.]process[.]metadata name pid [(]toString created[)] [(]String[.]intercalate " " [(]prog :: args[.]toList[)][)] cwd [(]saved[.]map fun [(]_, dir, _[)] => dir[)]' \
  'holdSession M id restore[.]isSome [(]M[.]boot vt0 fields [(]metadata [(]toString pid[)][)][)] w [{] pid [}] signals keysFd notifyFd'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a session starts outside the process's environment, reset, failureStatus, metadata or started: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_.])(trySpawnPty|spawnPty)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])programEnv([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean')" -eq 1 ] \
  || fail "a program starts on a terminal other than as the daemon's one start does, or with an environment other than Linger.Session.process.programEnv's"
# A daemon signals its session's program, that program's process group alone, and only as its
# session asks (`stops_exactly`, over the world claims `Os.Signal.Group` and `Signal.Ends`, which
# their checks and the attach suite test): it never signals a job in a group of its own, nor
# anything on a clock. A kill asks for the process's `stop` of whether a kill asked before, SIGHUP,
# as closing the program's terminal would, and SIGCONT after it, so that a stopped program hears it,
# or SIGKILL (`Stop.askOf`); a signal to the daemon asks for the hang-up alone, however many come;
# and once the program ended the daemon asks nothing of its group. It signals only while the program
# is unreaped, a program it took over from an older daemon while its pidfd says that its new parent
# has not reaped it (`Program.unreaped`), since its pid may name another process after, and a signal
# it cannot send it reports. It waits for nothing there: it hears the program's end as it hears any
# end, at a poll round, and tells its session the end the process's `programEnd` says, a killed
# session's or its own program's. The holder does all of it, and asks of the program what its
# worker's rounds said, each once (`asked_done_once`): the worker, which steps the session, only
# says what the session asked (`Rt.asks`), and reaches no program.
for tie in \
  'private def askProgram [(]program : Program[)] [(]ask : Linger[.]Session[.]Stop[.]Ask[)] : IO Unit := do unless ← program[.]unreaped do return try discard <[|] signalGroup program[.]pid ask[.]signal if ask == [.]hangUp then discard <[|] signalGroup program[.]pid sigcont catch err => report s!"[^"]*"' \
  '[|] [.]stopProgram => do return [(]rt[.]asks [.]stop, [(][)][)] [|] [.]hangUp => do return [(]rt[.]asks [.]hangUp, [(][)][)]' \
  'private def Rt[.]asks [(]rt : Rt M[)] [(]ask : Hold[.]Ask[)] : Rt M := [{] rt with round := [{] rt[.]round with asks := rt[.]round[.]asks [+][+] [[]ask[]] [}] [}]' \
  '[|] [.]ask [.]stop => do if h[.]ending[.]isNone then askProgram h[.]program [(]Linger[.]Session[.]process[.]stop h[.]killed[)] return [{] h with killed := true [}] [|] [.]ask [.]hangUp => do if h[.]ending[.]isNone then askProgram h[.]program [.]hangUp return h' \
  'ended := [[]P[.]programEnd h[.]killed outcome[]]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a daemon signals its program other than as Session.process.stop says, or tells its session its end other than as Session.process.programEnd says: $tie"
done
# The program's own signals to a process group: `askProgram`'s two, and the end of a probe of a
# binary an upgrade names that has not answered in its time. A daemon signals one process besides,
# its worker that ended or said what is no word, its child, which it has yet to reap
# (`Holding.bury`), as a takeover does the daemon it replaces (session.sh).
group_signals="$(code_grep '(^|[^[:alnum:]_.])(kill|signalGroup) [(]?[[:alpha:]][[:alnum:]_]*[.][[:alpha:]]' \
    'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
[ "$group_signals" = 'Linger/Session/WorldCode/Daemon/Hold.lean: discard <| signalGroup program.pid ask.signal
Linger/Session/WorldCode/Daemon/Hold.lean: discard <| signalGroup program.pid sigcont
Linger/Session/WorldCode/Daemon/Writers.lean: discard <| (signalGroup child.pid 9).toBaseIO' ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])askProgram([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' \
    'Linger/*/WorldCode/*.lean')" -eq 3 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])killed := ' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean')" -eq 1 ] \
  && ! code_grep '[.]force([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' \
  || fail "a program module signals a process group other than in askProgram, as a kill or a stop signal asks its session, or forgets that a kill asked:
$group_signals"
flat_has "$daemon_code" 'private def Holding[.]bury [(]h : Holding[)] [(]why : String[)] : IO Holding := do let some chan := h[.]chan [|] return h close chan discard <[|] [(]signalChild h[.]worker 9[)][.]toBaseIO' \
  && [ "$(code_count '(^|[^[:alnum:]_])signalChild([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean')" -eq 2 ] \
  || fail "a program module signals a child of its own other than as a session's holder ends its worker for good (Holding.bury)"
# A stop signal to the daemon, to its holder or to its worker, reaches the session as its event
# (`step_signal_saves`): the signal pipe of each carries it, and each reads a round's bytes, each
# kind once, as `Os.Shell.signalRead` reads them (the world claim `Os.Signal.Piped`, which its check
# tests), and ends the round as its process does, which `signals_standard` and `stop_heard` hold to
# the spec's (`Session.stopOf`, `Session.endOfRound`): the first stop signal a round heard is the
# session's event, before the program's end when it came first, and a stop is heard however many of
# a child's ends came before it. The holder tells its worker both, in that order, and the worker
# steps them after the fences the ending answers, read once more from each open connection, as
# above; the end record the session asks for (`Effect.record`) is the one the worker writes, off its
# loop, and the release that gives the name up waits for (`release`). Linger.Session.Suites.Resume
# sends SIGTERM to a daemon and reads what it left. A round of the holder's asks after the program's
# end as the process decides of what it told the holder (`Session.asksOf`, which `end_heard` holds
# the process to): whether it has a pipe, whether the pipe polled readable, whether the round read
# the terminal's end and whether a taken-over program's pidfd polled readable, and tells what the
# program wrote before it ended ahead of its end; Linger.Session.Suites.Delivery drives the round
# that reads a terminal's end with a pipe that carries nothing.
for tie in \
  'let signals ← match ← signalPipe[.]toBaseIO with' \
  'let carried := watchSignals [&][&] revs[[]2[]]! [&][&][&] some. != 0 if carried then if let [.]ok bytes← [(]signalRead [(]h[.]signals[.]getD closedFd[)][)][.]toBaseIO then heard := bytes[.]toList' \
  'let taken := watchTaken [&][&] revs[[]4[]]! [&][&][&] some. != 0 let mut ended : List Event := [[][]] if h[.]ending[.]isNone [&][&] P[.]asks [{] piped := h[.]signals[.]isSome, carried, closed, taken [}] then match ← [(]programEnd h[.]program[)][.]toBaseIO with' \
  'let mut closed := false if reads [&][&] revs[[]1[]]! [&][&][&] some. != 0 then h ← h[.]drain closed := !h[.]ptyOpen' \
  '[|] [.]ok [(]some outcome[)] => -- the output it left in the terminal comes first h ← [{] h with ending := some outcome [}][.]drain [(]last := true[)] ended := [[]P[.]programEnd h[.]killed outcome[]] -- a stop that came before every child.s end comes first for e in [(]P[.]endOfRound [(]P[.]stopOf heard[)] ended[)][.]2 do h ← h[.]hear [(][.]read e[)]' \
  'if rt[.]signals[.]isSome [&][&] revs[[]2[]]! [&][&][&] ready != 0 then if let [.]ok bytes← [(]signalRead [(]rt[.]signals[.]getD closedFd[)][)][.]toBaseIO then heard := bytes[.]toList' \
  'let [(]rt., items[)] ← rt[.]takeItems rt := rt. let [(]output, ended[)] := items[.]span fun e => [(]e[.]ends true[)][.]isNone events := events [+][+] output' \
  '[|] [.]record r => do let records ← rt[.]records[.]ask [(][.]write [.]record[)] [(]rt[.]saveRecord r[)] return [(][{] rt with records, final := some r, recorded := true [}], [(][)][)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a stop signal ends a daemon other than as the session's event, or its end record is not the session's: $tie"
done
# The program names the spec's reading of a round's bytes, its ask after the program's end and its
# end of a round only in the bundle, and no IO module makes a stop signal's event: a daemon gives
# its session a stop only as `Linger.Session.process.endOfRound` does.
[ -z "$(code_grep '(^|[^[:alnum:]_.])(stopOf|stopSignals|endOfRound|asksOf)([^[:alnum:]_]|$)|Session[.](stopOf|stopSignals|endOfRound|asksOf)([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/Session/CoreCode/Process.lean')" ] \
  || fail "the program reads a signal pipe's bytes, asks after its program's end or ends a poll round outside Linger.Session.process, whose stopOf, asks and endOfRound signals_standard and end_heard state"
[ -z "$(code_grep '((^|[^[:alnum:]_])[.]|Event[.])signal [[:alnum:]_(]' \
      'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean')" ] \
  || fail "an IO module makes a stop signal's event, which only Linger.Session.process.endOfRound gives the session"
# The holder and the worker each read their signal pipe once a round; each one's module names
# `signalRead` once more, in its list of the os package's calls (`loop_off_disk`, below), which the
# count skips, as it skips the checks of the world claims, which are no part of the program and read
# a pipe of their own.
[ "$(code_grep '(^|[^[:alnum:]_.])signalRead([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
    | grep -vEc '^Linger/Session/WorldCode/Daemon/(Hold|Loop)[.]lean:[0-9]*:  [a-zA-Z ]*signalRead [a-zA-Z ]*[)]?$')" -eq 2 ] \
  || fail "the program reads a signal pipe other than once a round, in the poll of a daemon's holder and of its worker, as Os.Signal.Piped's reads"
# A daemon's checkpoint saves and record writes start on the writer of the call each is, the
# disk's, as the process's `ask` decides (`bounded`): while one runs, a later one waits in place
# of any that waited, so a slow disk holds up no answer and writes never queue; each write is held
# with its call, so that the one that waited starts on its own call's writer.
flat_has "$daemon_code" 'def Offloop[.]ask [(]w : Offloop[)] [(]c : Linger[.]Session[.]Loop[.]Call[)] [(]write : IO Unit[)] : IO Offloop := do match Linger[.]Session[.]process[.]ask w [(]c, write[)] with [|] [(]w, none[)] => return w [|] [(]w, some [(]c, write[)][)] => return [{] w with running := some [(]← Writers[.]call c write[)] [}]' \
  && flat_has "$daemon_code" 'abbrev Offloop : Type := Linger[.]Session[.]Offloop [(]Task [(]Except IO[.]Error Unit[)][)] [(]Linger[.]Session[.]Loop[.]Call × IO Unit[)]' \
  || fail "an off-loop write starts other than as Session.process.ask decides, on the writer of the call it is"
# No file system holds up a daemon's loop (`loop_off_disk`), its holder's or its worker's: each call
# the worker's loop makes that can wait on a disk or on another process, a write or a removal of its
# files, its log's lines among them, a refresh of their times, the name a line says, a look at its
# program's foreground and an upgrade's probe, goes to the writer the session's process names for it
# (`Process.callOn`), one of the threads, those the process lists (`Process.writers`), that each of
# linger's entries that runs a daemon starts before its first round and stops as it ends
# (`daemonEntry`), each once one can start (`Os.Shell.dedicated`); and the loop waits for it only as
# the process says (`Process.awaits`). A writer that could not start leaves its calls to the loop,
# which the log tells at once. The worker's module calls of the os package only what waits on no
# file system: polls, reads and writes of the descriptors it holds, an accept, a read of its
# signals, ioctls of its terminal, the clocks and an upgrade's exec, and it waits for its holder,
# whose own loop waits for nothing, to take a word. It reads, writes or looks up no file, starts no
# process, starts one thread, which packs the session and reads nothing but memory (`rebase`),
# writes no standard stream and calls the closures of the session's files only to hand them to the
# disk's writer, each through its wrapper. The holder's module calls only that, signals, looks
# whether a child ended, a nap, its own limit on cores and the start of a worker, which waits for no
# exec, since that reads the binary: the child does, and says on a pipe why it could not
# (`Os.Shell.spawnKeeping`, `Os.Shell.spawnReport`), which the holder reads once that child ended or
# said that it is here (`Holding.unstarted`). It looks up no file, keeping its own image's path from
# its start, starts no thread and writes no standard stream. Linger.Session.Suites.Robust stalls the
# log on a full FIFO and a read of the names directory on a FIFO no writer opens, and checks that
# the daemon answers all the same.
loop_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon/Loop.lean)"
hold_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon/Hold.lean)"
loop_opens='open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close read poll write writeAll winsizeSet'
hold_opens='open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP closedFd close setNonblock read poll write accept'
flat_has "$loop_code" 'open Os[.]Shell [(]POLLIN POLLOUT POLLERR POLLHUP closedFd close read poll write writeAll winsizeSet signalRead echoOf monotonicMs realtimeS execImage[)]' \
  && flat_has "$hold_code" 'open Os[.]Shell [(]POLLIN POLLOUT POLLERR POLLHUP closedFd close setNonblock read poll write accept socketPair signalGroup signalChild sigcont signalRead peekNohang reapNohang monotonicMs spawnKeeping spawnReport noCore nap[)]' \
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
expected_loop_disk='rt.saveCkpt st wall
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
# A write of the checkpoint reaches its writer through `Rt.askSave`, which hands it on as `saves`
# does and keeps what the session is told of it beside it (`saves_told`).
flat_has "$loop_code" 'def Rt[.]askSave [(]rt : Rt M[)] [(]write : IO Unit[)] [(]ask : SaveAsk[)] : IO [(]Rt M[)] := do let saves ← rt[.]saves[.]ask [(][.]write [.]checkpoint[)] write return [{] rt with saves, saveAsks := if rt[.]saves[.]running[.]isSome then [(]rt[.]saveAsks[.]1, some ask[)] else [(]some ask, none[)] [}]' \
  || fail "the daemon's loop hands a write of the checkpoint to other than the checkpoint's writer"
for tie in \
  'private def Rt[.]saveWrite [(]rt : Rt M[)] [(]st : M[.]State[)] [(]wall : Nat[)] : IO Unit := do try rt[.]saveCkpt st wall catch err =>' \
  'private def Rt[.]dropWrite [(]rt : Rt M[)] : IO Unit := do try rt[.]dropCkpt catch err =>' \
  'private def Rt[.]finalWrite [(]rt : Rt M[)] [(]flush : Bool[)] [(]st : M[.]State[)] : IO Unit := do try rt[.]saveFinal flush st catch err =>' \
  'private def Rt[.]dropFinalWrite [(]rt : Rt M[)] : IO Unit := do try rt[.]dropFinal catch err =>' \
  'let some rt ← current[.]get [|] return [.]pure [(]← job[.]toBaseIO[)] let some w := [(]Linger[.]Session[.]process[.]callOn c[)][.]bind [(]List[.]lookup · rt[.]workers[)] [|] return [.]pure [(]← job[.]toBaseIO[)]' \
  'for w in Linger[.]Session[.]process[.]writers do match ← [(]Worker[.]start s!"[^"]*"[)][.]toBaseIO with [|] [.]ok worker => workers := workers [+][+] [[][(]w, worker[)][]] [|] [.]error err => absent := absent [+][+] [[]w[]] writeLine [(]missingLine err[)]' \
  'return [{] held, wake, thread := ← Os[.]Shell[.]dedicated what loop [}]' \
  'def waitOf [(]c : Linger[.]Session[.]Loop[.]Call[)] : Nat := match Linger[.]Session[.]process[.]awaits c with [|] [.]upTo ms => ms [|] [.]never => 0' \
  'call [.]look [(]foreground fd[)] rt[.]looking[.]set [(]some task[)] unless ← within [(]waitOf [.]look[)] 1 [(]IO[.]hasFinished task[)] do return none' \
  'def probe [(]exe : String[)] [(]args : Array String[)] : IO [(]Task [(]Except IO[.]Error [(]Except String ByteArray[)][)][)] := call [.]probe [(]probeRun exe args[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a daemon's loop makes a call other than on the writer the session's process names, or waits for it other than as the process says: $tie"
done
# A save that fails is fed back to a session that has not ended as `.checkpointFailed`, never as
# its effect's reply: a write that failed by the collection that hears it end, and a save that
# raised before its writer took it (`saveRaised`) by the next one (`collectSave`), which the round
# steps at once (`pollRound`), so that the session retries at its next cadence and tells its
# attached clients (`saves_shown`).
for tie in \
  'let raised := if rt[.]saveRaised && !rt[.]recorded then [[]Event[.]checkpointFailed[]] else [[][]]' \
  'match ended with [|] some [(][.]error err[)] => report s!"[^"]*" return [(]rt, [(]if rt[.]recorded then [[][]] else [[][.]checkpointFailed[]][)] [+][+] raised[)]' \
  '[|] [.]checkpoint => do return [(][{] rt with saveRaised := true [}], [(][)][)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a save that fails must be fed back to a session that has not ended: $tie"
done
for tie in \
  'private def daemonEntry [(]act : IO Answer[)] : IO Answer := do Linger[.]Session[.]Shell[.]Daemon[.]Writers[.]start let result ← act[.]toBaseIO if ← Linger[.]Session[.]Shell[.]Daemon[.]Writers[.]stop then match result with [|] [.]ok answer => return answer [|] [.]error err => throw err let answer ← match result with [|] [.]ok answer => pure answer [|] [.]error err => IO[.]eprint [(]Linger[.]App[.]cli[.]render [{] text := toString err [}][)] pure Linger[.]App[.]cli[.]uncaught IO[.]Process[.]exit [(]Linger[.]App[.]cli[.]code answer[)][.]toUInt8' \
  '[|] "__daemon" :: report :: id :: name :: cwd :: client :: cmd => daemonEntry [(]Linger[.]App[.]Api[.]serveDaemon report id name cwd client cmd handed[)] [|] "__start" :: report :: id :: name :: cwd :: client :: argv => daemonEntry [(]Linger[.]App[.]Api[.]serveStart report id name cwd client argv handed[)] [|] [[]"__resume", report, id, name, cwd, client[]] => daemonEntry [(]Linger[.]App[.]Api[.]serveResume report id name cwd client handed[)]' \
  'let serve := Linger[.]App[.]Api[.]serveUpgraded id path daemonEntry do' \
  '[|] "__work" :: _ => match Linger[.]Session[.]talk[.]begun args with [|] some [(]id, chan, held[)] => daemonEntry do Linger[.]App[.]Api[.]serveWorker id [(]UInt32[.]ofNat chan[)] held return [.]done' \
  '[|] some pid => daemonEntry do Linger[.]App[.]Api[.]serveTakeover report id [(]UInt32[.]ofNat pid[)] return [.]done'; do
  flat_has "$cli_code" "$tie" \
    || fail "an entry runs a daemon other than with the writers its image starts before its first round: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_.])daemonEntry([^[:alnum:]_]|$)' Linger/App/WorldCode.lean)" -eq 7 ] \
  && [ "$(code_count 'Writers[.](start|stop)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 2 ] \
  && [ "$(code_count 'serve(Daemon|Start|Resume|Upgraded|Takeover|Worker) ' Linger/App/WorldCode.lean)" -eq 6 ] \
  || fail "a daemon runs other than through daemonEntry, or the daemon's writers start or stop elsewhere"
# The last write decides a fence, and no clock (`last_write_decides`): what gives up the name or the
# image, or begins the program, waits until none of the writes the session's process says it waits
# for is in flight, however long the disk takes, and each that failed counts
# (`Process.fenceDecides`): a start's first writes, whose tasks tell how they stand (`standsOf`),
# and once the loop runs, the last write of each kind, in flight, landed or failed as its collector
# heard it (`Rt.heard`, `Rt.stands`), which a round of an ended session collects (`collectAll`); the
# end of an image waits for each write in flight, its log's lines among them, since it ends the
# image's threads and one within a call of a disk ends only with that call: an upgrade's exec asks
# how each stands (`Rt.replacing`), and a process's end, whose loop waited for the others before,
# for its log's (`Writers.stop`). A start that does not go through puts its first writes back, as
# the process says (`Process.putsBack`, `refused_leaves_nothing`). The process's `lateMs` only
# tells: that a save is late, to those attached, and that a name is held for its last writes, to the
# daemon's log. No program module names a part of the fences outside the bundle (session.sh).
for tie in \
  'private def standsOf [(]write : Task [(]Except IO[.]Error Unit[)][)] : BaseIO Linger[.]Session[.]Disk[.]Stands := do unless ← IO[.]hasFinished write do return [.]running match ← IO[.]wait write with [|] [.]ok [(][)] => return [.]landed [|] [.]error _ => return [.]failed' \
  'private def Rt[.]heard [(]rt : Rt M[)] [(]k : Linger[.]Session[.]Disk[.]Kind[)] : Option [(]Except IO[.]Error Unit[)] → Rt M [|] some [(][.]ok [(][)][)] => [{] rt with failing := rt[.]failing[.]erase k [}] [|] some [(][.]error _[)] => [{] rt with failing := withKind rt[.]failing k [}] [|] none => rt' \
  'let rt := [(][{] rt with saves, saveAsks := if ended[.]isSome then [(]rt[.]saveAsks[.]2, none[)] else rt[.]saveAsks, saveRaised := false [}] : Rt M[)][.]heard [.]checkpoint ended' \
  'let [(]records, ended[)] ← rt[.]records[.]collect block let rt := rt[.]heard [.]record ended' \
  'return [(][{] rt with finals [}] : Rt M[)][.]heard [.]final ended' \
  'private def Rt[.]inFlight [(]rt : Rt M[)] : Linger[.]Session[.]Disk[.]Kind → Bool [|] [.]checkpoint => rt[.]saves[.]running[.]isSome [|] [.]record => rt[.]records[.]running[.]isSome [|] [.]final => rt[.]finals[.]running[.]isSome [|] [.]log => false' \
  'private def Rt[.]stands [(]rt : Rt M[)] [(]k : Linger[.]Session[.]Disk[.]Kind[)] : Linger[.]Session[.]Disk[.]Stands := if rt[.]inFlight k then [.]running else if rt[.]failing[.]contains k then [.]failed else [.]landed' \
  'private def collectAll [(]rt : Rt M[)] : IO [(]Rt M × List Event[)] := do let [(]rt, events[)] ← collectSave rt return [(]← collectFinal [(]← collectRecord rt[)], events[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a daemon hears how its writes ended, or tells how they stand, other than as each ended: $tie"
done
[ "$(code_count 'process[.]fenceDecides([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 4 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])heard [.](checkpoint|record|final)([^[:alnum:]_]|$)|^[[:space:]]+[.]checkpoint ended$' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 3 ] \
  && [ "$(code_count 'process[.]putsBack([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  && [ "$(code_count 'process[.]lateMs([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  || fail "a fence is decided, what it refuses put back or lateness told elsewhere than at the start's, the upgrade's, the release's and the exit's one place each"
# A log tells each line it drops (`log_lines_told`): the loop offers its log's lines to the log's
# writer, which holds them and takes them as the session's process does (`Process.offer`,
# `Process.take`). An upgrade's exec and the end of a daemon's process wait for them, as for any
# write (`last_write_decides`): each round of a worker asked to upgrade asks, once the probe of the
# binary has answered, whether the log's writer holds lines (`Writers.logBusy`) and whether a write
# of its session's (`Rt.stands`) or a refresh of its files' times is in flight (`Rt.replacing`), and
# from the round that finds them at rest to the exec the loop says nothing in its log and pumps its
# session for nothing, so that the image it replaces loses no line of its log; and a process that
# ends hands the log's writer one call more, which is over once each line before it is written, and
# waits for it (`Writers.stop`).
for tie in \
  'lines := Linger[.]Session[.]process[.]offer Line[.]size now[.]lines l, draining := true [}] return !now[.]draining if idle then discard <[|] call [(][.]write [.]log[)] [(]drain rt[.]log[)]' \
  'match Linger[.]Session[.]process[.]take now[.]lines with' \
  'def logBusy : IO Bool := do let some rt ← current[.]get [|] return false rt[.]log[.]atomically do return [(]← get[)][.]draining' \
  'private def Rt[.]replacing [(]rt : Rt M[)] : IO Bool := do let some probe := rt[.]probing [|] return false let busy ← Writers[.]logBusy let stands : Linger[.]Session[.]Disk[.]Kind → Linger[.]Session[.]Disk[.]Stands := fun [|] [.]log => if busy then [.]running else [.]landed [|] k => rt[.]stands k return !rt[.]upgrades[.]isEmpty [&][&] [(]← IO[.]hasFinished probe[)] [&][&] rt[.]refreshing[.]isNone [&][&] [(]Linger[.]Session[.]process[.]fenceDecides [.]exit stands[)][.]isSome' \
  'let last ← call [(][.]write [.]log[)] [(]pure [(][)][)] let over : IO Bool := do let lines : Linger[.]Session[.]Disk[.]Stands := if ← IO[.]hasFinished last then [.]landed else [.]running let stands : Linger[.]Session[.]Disk[.]Kind → Linger[.]Session[.]Disk[.]Stands := fun [|] [.]log => lines [|] _ => [.]landed return [(]Linger[.]Session[.]process[.]fenceDecides [.]exit stands[)][.]isSome unless ← over do discard <[|] IO[.]wait last current[.]set none'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a daemon holds, takes or waits for its log's lines other than as the session's process does: $tie"
done
replace_spans="$(printf '%s\n' "$loop_code" | sed -n 's/.* private def upgradeTo \(.*\) execImage exe .*/\1/p'
  printf '%s\n' "$loop_code" | sed -n 's/.* unless ← rt[.]replacing do \(.*\) let (rt., why) ← upgradeTo id rt asker exe answered .*/\1/p')"
[ "$(printf '%s\n' "$replace_spans" | grep -c .)" -eq 2 ] \
  && [ "$(code_count 'execImage exe |upgradeTo id rt ' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 2 ] \
  && ! printf '%s\n' "$replace_spans" \
    | grep -Eq '(^|[^[:alnum:]_.])(report|reportNamed|say|refuse|refused|pump|eprint|eprintln|println|print)([^[:alnum:]_]|$)|Writers[.](say|call)' \
  || fail "the worker's loop says something, or pumps its session, between the round that finds its log at rest and an upgrade's exec, so that the image it replaces may lose a line of its log"
# Every wait sleeps through `Os.Shell.nap`, as `Os.Wait.next` decides (`wait_ends`, over the world
# claim `Wait.Lasts`, which its check tests): at least 1 ms and at most its step, never past its
# deadline, and `false` once that has passed, when the wait reports what it missed; or, with no
# deadline, through `Os.Shell.pause`. Of linger's modules `kill` alone pauses, since it waits for a
# program to end for as long as that takes, and says so: before it looks again at a name that a
# process holds and no daemon answers for. A command that waits for its daemon polls the connection
# (`Client.Waiting.ready`), or, before it asks again a daemon that told it nothing, nothing for 20 ms
# (`Client.Waiting.again`); `start`, `resume` or an attach waiting on a daemon that took the request's
# ticket (`awaitReport`) naps at most `takenWaitMs` past its wait, after which the command says that
# it cannot tell whether the program started. The os package's waits that pause are a process
# waiting to be continued once it stopped itself in its terminal's background (`stopSelf`), and a
# talk waiting for its program's end (`Talk.wait`), as a wait for a child's end waits. No timer task
# stands in for a deadline. The program is every module but proofs, tests, suites and checks, which
# run apart from it.
sleeps="$(code_grep '(^|[^A-Za-z0-9_.])IO[.]sleep([^A-Za-z0-9_]|$)' 'Linger/*.lean' 'packages/*.lean' \
  | grep -v -e '^Linger/[^/]*/Proofs/' -e '^Linger/[^/]*/Tests/' -e '^Linger/[^/]*/Suites/' \
      -e '^packages/[^/]*/[^/]*/Proofs/' -e '^packages/[^/]*/[^/]*/Tests/' -e '^packages/[^/]*/[^/]*/Suites/' \
      -e '/WorldCode/Checks[.]lean:' \
  | cut -d: -f1 | sort | uniq -c | awk '{ printf "%s:%s ", $2, $1 }')"
[ "$sleeps" = "packages/os/Os/WorldCode.lean:2 " ] \
  || fail "a wait sleeps outside Os.Shell.nap and Os.Shell.pause: $sleeps"
code_grep '^[[:space:]]+match Os[.]Wait[.]next deadline step [(]← monotonicMs[)] with$' \
  packages/os/Os/WorldCode.lean >/dev/null \
  || fail "Os.Shell.nap sleeps other than as Os.Wait.next decides"
[ "$(code_count '(^|[^A-Za-z0-9_.])pause [0-9]' 'Linger/*.lean')" -eq 1 ] \
  && flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Api.lean)" '[|] [.]again => if due[.]all [(]· ≤ [(]← monotonicMs[)][)] then waits heard due := none if heard == [.]held then pause 20' \
  || fail "a wait of linger's modules, but kill's one, sleeps with no deadline"
# A resume runs in its saved directory, else in the one home, HOME when it is an absolute path,
# else the account's, else nowhere (resumeDir_absent, env_homeDir_eq): the daemon reads the
# HOME of the command that began it, which that command handed it, and the account's home
# (`Paths.entryHome`) into Env.homeDir and Env.resumeIn, which decides by Env.resumeDir and says
# why a resume cannot run, only where the saved directory is gone, and as the process reads a
# variable that names a path (`Start.varOf`), so that one whose bytes are not UTF-8 starts
# nothing; the resume suite runs it with HOME unset, empty, relative and not UTF-8. A command
# refuses what Env.resumeIn refuses before it
# begins a daemon (scripts/gates/client.sh), and an adoption of a saved tmux pane before it writes
# the pane's checkpoint (scripts/gates/resurrect.sh), and nothing else decides it.
flat_has "$daemon_code" 'let present ← System[.]FilePath[.]isDir dir let home : Except String [(]Option String[)] := if present then [.]ok none else pathVar "HOME" match home with [|] [.]error why => refuse why [(]didNot resumes why[)] return [|] [.]ok home => let home := Linger[.]Os[.]Env[.]homeDir home [(]some [(]← Paths[.]entryHome[)][)] match Linger[.]Os[.]Env[.]resumeIn name home dir present with [|] [.]ok run => cwd := run if run != dir then report s!"linger: session .[{]name[}]. resumes in [{]run[}]: its directory [{]dir[}] is gone" [|] [.]error why => refuse why why return' \
  && flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Os/CoreCode/Env.lean)" 'def resumeIn [(]name : String[)] [(]home : Option String[)] [(]dir : String[)] [(]present : Bool[)] : Except String String := match resumeDir home dir present with [|] some run => [.]ok run [|] none =>' \
  && [ "$(code_count 'Env[.]resumeIn' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 3 ] \
  && [ "$(code_count 'Env[.]resumeDir' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*')" -eq 0 ] \
  || fail "a resume chooses its directory outside Env.resumeIn, which decides it by Env.resumeDir, or reads HOME other than through Start.varOf"

# Descriptor exhaustion must suspend admission without stopping existing work.
# The live fixture exhausts real descriptors; gates pin the retry and fd cleanup.
code_grep '^def acceptRetryMs : Nat := [1-9][0-9]*$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "admission retry must wait a positive duration"
flat_has "$daemon_code" 'if let some retryAt := rt[.]acceptAfter then if now < retryAt then deadlines := retryAt :: deadlines' \
  || fail "admission retry no longer bounds the next poll deadline"
code_grep '^[[:space:]]+rt := [{] rt with acceptAfter := some [(][(]← monotonicMs[)] [+] acceptRetryMs[)] [}]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "admission failures must renew their retry deadline"
flat_has "$daemon_code" 'try setNonblock conn catch err => close conn throw err' \
  || fail "failed client setup must release its accepted descriptor"
flat_has "$daemon_code" 'rt ← rt[.]admit [{] fd [}] rt := [{] rt with acceptAfter := none [}]' \
  || fail "successful admission must clear the failure latch"

# Recovery diagnostics must not throw a second IO error. The robust suite
# injects both the operation failure and a failing stderr write. Each line goes to the log's
# writer once the loop has begun (`Writers.say`), and is written at once before, through the one
# write that raises nothing.
flat_has "$daemon_code" 'private def writeLine [(]line : String[)] : IO Unit := do try IO[.]eprintln line catch _ => pure [(][)]' \
  && flat_has "$daemon_code" 'def report [(]message : String[)] : IO Unit := Writers[.]say [(][.]text message[)]' \
  && flat_has "$daemon_code" 'def reportNamed [(]id before after : String[)] : IO Unit := Writers[.]say [(][.]named id before after[)]' \
  || fail "daemon diagnostics must contain write failures"
[ "$(code_count 'IO[.]eprintln|IO[.]eprint|IO[.]getStderr' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  || fail "daemon diagnostics must go through the non-throwing reporter"

# The shared driver proves feedback order, termination and invariant preservation. Its IO adapter
# must forward the actual state and retain the returned state/exit, and keep every event the session
# stepped, its effects' feedback among them, for the round's note, from which the next worker steps
# the session to the same state (`workers_cost_nothing`).
printf '%s\n' "$daemon_code" | CG_RE='(^|[[:space:]])def pump [(]rt : Rt M[)] [(]evs : List Event[)] : BaseIO [(]Rt M[)] := do let notes := !rt[.]recorded let exiting := rt[.]exiting let begun := [(]rt[.]st, rt[.]stepped[)] -- [^;]* let world := [{] rt with st := M[.]boot [(]Terminal[.]Vt[.]Vt[.]init 1 1[)] [[][]] [[][]], stepped := #[[][]] [}] let ⟨[(]st, stepped[)], world, exiting⟩ ← Session[.]drive[.]run noting [(]fun s => executeEffect s[.]1[)] [{] st := begun, world, exiting [}] evs let paint := world[.]paint let world := [{] world with paint := Replay[.]Cache[.]empty [}] let marked [(]c : Conn[)] : Conn := [{] c with box := Session[.]outbox[.]mark outbufCap c[.]box [(]M[.]screen st[)] [}] let world := [{] world with conns := world[.]conns[.]map marked [}] return [{] world with st, exiting, stepped := if notes then stepped else #[[][]], paint := paint[.]follow [(]M[.]screen st[)] [}]' awk "$CODE_AWK" >/dev/null \
  && flat_has "$daemon_code" 'private def noting [(]s : M[.]State × Array Event[)] [(]e : Event[)] : [(]M[.]State × Array Event[)] × List [(]Effect Plan[)] := let [(]st, effects[)] := M[.]step s[.]1 e [(][(]st, s[.]2[.]push e[)], effects[)]' \
  || fail "daemon pump must use the proved driver with its actual state and exit flag, keep every event it stepped for the round's note, and mark every connection's outbox with the session's terminal under outbufCap"
# The driver alone holds the state it steps, and the runtime its effects change holds another
# meanwhile, so that no effect may read that one: each reads the state the driver gives it.
effects_code="${daemon_code#*private def perform }"
effects_code="${effects_code%%def runEffect *}"
[ -n "$effects_code" ] && [ "$effects_code" != "$daemon_code" ] \
  && ! printf '%s\n' "$effects_code" | grep -qE '(^|[^[:alnum:]_.])rt[.]st([^[:alnum:]_]|$)' \
  || fail "an effect must read the session's state the driver gives it, not the runtime's"
code_grep '^private def perform [(]st : M[.]State[)] [(]rt : Rt M[)] : [(]eff : Effect Plan[)] → IO [(]Rt M × Driver[.]Reply eff[)]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "effect interpreter must implement the driver's dependent reply type"
# The executor the driver runs answers every effect and raises nothing (`run_total_safe`, over
# the world claim `Driver.Responds`, which its check and the delivery suite test): `BaseIO` has no error to
# raise, and an error `perform` raises all the same is reported and answered as its effect's
# failure.
flat_has "$daemon_code" 'private def executeEffect [(]st : M[.]State[)] [(]rt : Rt M[)] [(]eff : Effect Plan[)] : BaseIO [(]Rt M × Driver[.]Reply eff[)] := [(]perform st rt eff[)][.]catchExceptions fun err => do discard <[|] [(]report s!"[^"]*"[)][.]toBaseIO failed rt eff' \
  || fail "the driver's effect executor must answer every effect with its reply and raise nothing"
# A record dates the ask it publishes as `Record.askStart` says, a new one at the round's time,
# which a failed write leaves, so that an attached client tells only of an ask that began after it
# attached, once (`views_stable`), the round's time read of the clock every process on the host
# reads (`before_attach_untold`, over the world claim `Clock.Shared`, which its check and the
# attach suite test). It publishes nothing once the session asked for the record of its ending,
# which a worker that takes an ended session up asks again before its first round.
for tie in \
  '[|] [.]checkpoint => do let ask ← SaveAsk[.]now true return [(]← rt[.]askSave [(]rt[.]saveWrite st ask[.]wall[)] ask, [(][)][)]' \
  'private def Rt[.]saveWrite [(]rt : Rt M[)] [(]st : M[.]State[)] [(]wall : Nat[)] : IO Unit := do try rt[.]saveCkpt st wall catch err =>' \
  'match Linger[.]Session[.]process[.]done w with [|] [(]w, some [(]c, write[)][)] => return [(][{] w with running := some [(]← Writers[.]call c write[)] [}], some ended[)]' \
  'if rt[.]recorded then return rt let status := M[.]status rt[.]st let ask := Linger[.]Session[.]Record[.]askStart rt[.]ask status[.]asks now let seen := [{] status with askedAt := ask[.]join [}] if rt[.]published == some seen then return [{] rt with ask [}] let records ← rt[.]records[.]ask [(][.]write [.]record[)] [(]rt[.]saveRecord [(][.]running [(]some seen[)][)][)] return [{] rt with records, published := some seen, ask [}]' \
  'let [(]polled, events[)] ← pollRound rt let events ← observing polled events let now ← monotonicMs rt := polled unless events[.]isEmpty [&][&] [(]M[.]wake rt[.]st[)][.]all [(]now < ·[)] do rt ← pump rt [(]events [+][+] [[][.]tick now[]][)] rt ← upgradeAsked id [(]← settle rt[)] rt ← publish [(]← rebase rt[)] now rt := [{] rt with rounds := ← rt[.]rounds[.]after [}]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "checkpoint and record writes must carry the driver's current state, on the disk's writer: $tie"
done

# An info answer can span several frames. The pure producer proves the bound;
# keep the IO accumulator on that same policy rather than a copied number.
code_grep '^abbrev infoReplyCap : Nat := Linger[.]Session[.]infoReplyCap$' 'Linger/Session/WorldCode/Inventory.lean' > /dev/null \
  || fail "the inventory's info policy diverged from the proved producer"
code_grep '^[[:space:]]+Linger[.]Session[.]queue[.]offer infoReplyCap acc [(]ByteArray[.]mk payload[.]toArray[)]$' 'Linger/Session/WorldCode/Inventory.lean' > /dev/null \
  || fail "the info accumulator no longer uses the shared byte policy"

# A probe of the binary an upgrade names is read until its output ends or passes the cap, a read
# at a time of what the cap leaves room for and a byte more, through the step that refuses an
# answer past it, as the process's `room` and `gather` do, which `bounded` holds to the spec's
# (`Upgrade.gather_size`, `Upgrade.room_add`), so that the daemon holds no more of a probe's output
# than the cap and a byte, and hands the process's readers the bytes whole, which they decode
# (`upgrade_continues`); the daemon reads no stream whole. Linger.Session.Suites.Upgrade refuses a
# probe that prints past the cap and kills its group.
for tie in \
  'let some chunk ← read child[.]output [(]Linger[.]Session[.]process[.]room held[)][.]toUSize [|] break let some more := Linger[.]Session[.]process[.]gather held chunk [|] return none held := more' \
  'let answer := match ← IO[.]wait printed with [|] [.]ok [(]some bytes[)] => bytes [|] _ => ByteArray[.]empty match ended with [|] [.]exited 0 => return [.]ok answer'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a probe of the binary an upgrade names is read other than through the capped gather, Linger.Session.process.gather, or its bytes reach the readers other than whole: $tie"
done
! code_grep '(^|[^[:alnum:]_])read(Bin)?ToEnd([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean' \
  || fail "the daemon reads a stream whole: read a probe's answer through the capped gather, Linger.Session.process.gather"

# A daemon runs no tool (`Os.Lack`): `Tool.run` runs one, and `getcwdOf` runs lsof where there is
# no /proc, so among linger's program modules only the export (`Linger/Import/WorldCode.lean`),
# which the command line runs, asks `getcwdOf`, and none runs a tool itself; a daemon reads a
# process's words and directory with `cmdlineOf` and `dirOf`, which read /proc and run nothing.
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
# runs on a person's terminal sets one:
# the attach client (`Linger/Session/WorldCode/Client.lean`) and the chooser
# (`Linger/Selector/WorldCode.lean`), never a daemon, `serve` or the Lean API.
stty_bad="$(code_grep '(^|[^[:alnum:]_])(termRaw|termRestore)([^[:alnum:]_]|$)' 'Linger/*.lean' \
    'packages/*.lean' ':!packages/os/Os/WorldCode.lean' ':!Linger/Session/WorldCode/Client.lean' \
    ':!Linger/Selector/WorldCode.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' \
    ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' || true)"
[ -z "$stty_bad" ] || {
  printf '%s\n' "$stty_bad" >&2
  fail "a module other than the attach client and the chooser sets a terminal (termRaw, termRestore)"; }
# A daemon hears its program end through its signal pipe (`stop_heard`, `Os.Signal.Piped`). Lean's
# runtime reaps each program it starts in the background, by its id, so that linger's own reap of
# it finds none, and on Linux, while a program it started runs, takes SIGCHLD from the pipe's
# handler, which it leaves at its default action once the last has ended. So the program starts a
# program through the runtime (`IO.Process.spawn`, `output`, `run`) at three places alone, which
# only a command runs, never a daemon: `Tool.run`, which only the export and a terminal's `stty`
# run (`tool_bad`, `stty_bad`), `spawnDetached`, which only a command's start of its daemon runs
# (session.sh), and the chooser's attach (selector.sh). Everything else starts its programs on
# pipes whose ends linger keeps, or on a terminal (`Os.Shell.trySpawnPiped`, `spawnPty`), and
# reaps each itself.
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
