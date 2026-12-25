# The daemon's module flattened to one line, for the ties that span its lines (`flat_has`).
daemon_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon.lean \
  Linger/Session/WorldCode/Daemon/Loop.lean Linger/Session/WorldCode/Daemon/Writers.lean)"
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
code_grep '^[[:space:]]+match ← flushConn paint none [{] c with box := Session[.]outbox[.]repaint c[.]box plan [}] with$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "the runtime no longer hands the captured replay plan to the connection's outbox"
code_grep '^[[:space:]]+let paint := paint[.]fill [(]M[.]screen st[)]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && code_grep '^[[:space:]]+st, exiting, paint := paint[.]follow [(]M[.]screen st[)] [}]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "a replay or a pump no longer brings the history's paints up to date"
! code_grep 'Replay[.]start|Render[.]restore' 'Linger/Session/WorldCode/Daemon*.lean' \
  || fail "the daemon must consume the captured cursor without constructing another repaint"
code_grep '^[[:space:]]+match Session[.]outbox[.]fill at[?] [(]Replay[.]nextWith paint Linger[.]Session[.]outputChunk[)] c[.]box with$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "replay advancement no longer uses the proved output chunk"
! code_grep 'Replay[.]next ' 'Linger/Session/WorldCode/Daemon*.lean' \
  || fail "the daemon steps a replay without the history's paints"
# A restart's repaint shows the session's terminal as it stands once its scanner passes no
# string (`Rt.standing`): a flush the poll makes passes it, and one an effect makes, while the
# events at hand run, passes none, so that no restart begins then.
flat_has "$daemon_code" 'def Rt[.]standing [(]rt : Rt M[)] : Option Terminal[.]Vt[.]Vt := if Linger[.]Session[.]Output[.]passes [(]M[.]scan rt[.]st[)] then none else some [(]M[.]screen rt[.]st[)]' \
  && [ "$(code_count 'flushConn rt[.]paint rt[.]standing' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count 'flushConn (rt[.])?paint none' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])flushConn ' 'Linger/Session/WorldCode/*.lean')" -eq 4 ] \
  || fail "a restart repaints the session's terminal other than as it stands between strings, or begins while the events at hand run"
# A pump's output is what the round read of the program's terminal: one read of at most
# `outputChunk` bytes a round, and in the round the program ends at most `finalReads` more, so
# that the output an outbox holds past its first mark, `burst` (`outbox_exact`), is at most that
# many reads' output and its frames.
[ "$(code_count 'read rt[.]ptyFd' 'Linger/Session/WorldCode/*.lean')" -eq 2 ] \
  && [ "$(code_count '^[[:space:]]+match ← read rt[.]ptyFd [(]USize[.]ofNat Linger[.]Session[.]outputChunk[)] with$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && code_grep '^private def finalReads : Nat := 16$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && flat_has "$daemon_code" 'for _ in List[.]range finalReads do match ← read rt[.]ptyFd' \
  && [ "$(code_count '[.]ptyOut bs[.]toList' 'Linger/Session/WorldCode/*.lean')" -eq 2 ] \
  || fail "a round reads the program's terminal other than once, at most outputChunk bytes, and at most finalReads more as the program ends"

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
  inclose && /if c[.]pending then/ { checked++; if (!guarded) bad = 1 }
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
# refresh's added last.
printf '%s\n' "$daemon_code" \
  | CG_RE='(^|[[:space:]])deadlines := [(]rt[.]refreshedAt[.]getD now [+] Linger[.]Session[.]process[.]refreshMs[)] :: deadlines let timeout := Linger[.]Session[.]process[.]pollTimeout now deadlines let accepting := .* try revs ← poll fds evts timeout([[:space:]]|$)' awk "$CODE_AWK" >/dev/null \
  || fail "a daemon's poll waits other than Session.process.pollTimeout of its deadlines, the next refresh's among them"
# A failed round ends no session (`failures_survived`): a round whose poll, read or write of the
# program's terminal, or ask whether the program ended raises an error marks itself failed
# (`Rt.fails`) and goes on with what it read, as does a round whose upgrade raises, which is over;
# a poll that fails finds nothing ready but the signal pipe and the program's pidfd, so that the
# round reads the pipe and asks after the program's end without waiting (`unpolled`). After every
# round of the loop and of a release that holds the name, the daemon naps as the session's process
# says (`Failures.nap`), its log tells the failure as the process says (`Failures.tells`), and it
# gives the session up only as the process says (`Failures.givesUp`), which never does: no other
# module reads those fields of the process. Linger.Session.Suites.Robust holds a daemon to one
# descriptor, so that its polls fail, and checks that its session survives, its program running,
# and that its log tells the failure once and the recovery once.
for tie in \
  'let mut revs := unpolled fds[.]size watchEnd watchTaken try revs ← poll fds evts timeout catch err => rt := rt[.]fails s!"[^"]*"' \
  'private def unpolled [(]size : Nat[)] [(]watchEnd watchTaken : Bool[)] : Array UInt32 := [(][(]Array[.]replicate size 0[)][.]set! 2 [(]if watchEnd then POLLIN else 0[)][)][.]set! 4 [(]if watchTaken then POLLIN else 0[)]' \
  'catch err => -- the terminal stays open, and the next round reads it again rt := rt[.]fails s!"[^"]*"' \
  'match ← [(]programEnd rt[.]program[)][.]toBaseIO with [|] [.]error err => -- the program runs on, as far as the daemon knows, and a later round asks again rt := rt[.]fails s!"[^"]*"' \
  'catch err => -- the round fails, and what it did not write waits for the next round.s write rt := rt[.]fails s!"[^"]*" pure [.]full' \
  'catch err => -- the upgrade is over, and the round fails pure [(][(][{] rt with upgrades := [[][]] [}] : Rt M[)][.]fails s!"[^"]*"[)]' \
  'if Linger[.]Session[.]Failures[.]givesUp P since now then throw' \
  'let tell := Linger[.]Session[.]Failures[.]tells P rt[.]failTold now' \
  'let napped := Linger[.]Session[.]Failures[.]nap P [(]rt[.]streak[.]map [(]·[.]napped[)][)] discard <[|] nap [(]now [+] napped[)] napped'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a failed round ends a session, or the daemon naps, tells or gives up other than as Linger.Session.Failures says: $tie"
done
[ "$(code_count '^[[:space:]]+(rt ← )?rt[.]afterRound$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ -z "$(code_grep '(^|[^[:alnum:]_])(failedNapMs|failedNapCapMs|failedLogMs|failedForMs)([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/Session/CoreCode/Process.lean')" ] \
  || fail "a round of the daemon's loop or release goes on without napping and telling as Linger.Session.Failures says, or the program reads the failure fields of the process outside its bundle"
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
# its tries' waits, that its log tells them, and that the threads run once the limit is back.
for tie in \
  'let waits := Linger[.]Session[.]process[.]restartAfter none missing[.]set [(]if absent[.]isEmpty then [{][}] else [{] writers := absent, due := now [+] waits, waits, since := now, told := some now, count := 1 [}][)]' \
  'let P := Linger[.]Session[.]process let m ← missing[.]get if m[.]writers[.]isEmpty then return none let some rt ← current[.]get [|] return none if now < m[.]due then return some m[.]due' \
  'for w in m[.]writers do match ← [(]Worker[.]start s!"[^"]*"[)][.]toBaseIO with [|] [.]ok worker => workers := workers [+][+] [[][(]w, worker[)][]] [|] [.]error err => still := still [+][+] [[]w[]] failures := failures [+][+] [[]err[]] current[.]set [(]some [{] rt with workers [}][)]' \
  'if Linger[.]Session[.]Failures[.]givesUp P m[.]since now then throw' \
  'let tell := Linger[.]Session[.]Failures[.]tells P m[.]told now if tell then' \
  'let waits := P[.]restartAfter [(]some m[.]waits[)] missing[.]set [{] m with writers := still, due := now [+] waits, waits, count := m[.]count [+] 1, told := if tell then some now else m[.]told, untold := if tell then 0 else untold [}] return some [(]now [+] waits[)]' \
  'def pollRound [(]rt : Rt M[)] [(]limitMs : Option Nat := none[)] : IO [(]Rt M × List Event[)] := do let now ← monotonicMs let restartAt ← Writers[.]restart now let rt ← refreshRound rt now' \
  'if let some due := restartAt then deadlines := due :: deadlines'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a writer's thread that could not start is tried again other than at a deadline of the loop's poll, as Session.process.restartAfter says, telling and giving up as Linger.Session.Failures says: $tie"
done
[ "$(code_count 'Writers[.]restart([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  && awk '
    /^def restart / { inrestart = 1; next }
    inrestart && /^(\/--|def |private |theorem |end )/ { inrestart = 0 }
    inrestart && /(^|[^[:alnum:]_.])(nap|sleep|fails)([^[:alnum:]_]|$)/ { bad = 1 }
    END { exit bad }
  ' Linger/Session/WorldCode/Daemon/Writers.lean \
  || fail "a try to start a writer's thread again is made other than once each poll round, or naps, sleeps or marks the round failed"
# Each poll round refreshes those files' times first, when the session's process says they are due
# (`refreshDue`), the files the process lists (`refreshed`), in every runtime a daemon builds for its
# session: a fresh start's, a takeover's and an upgraded image's, whose first round refreshes them.
# It hands the refresh to the writer of the disk (`Writers.call`, `loop_off_disk`), one at a time:
# a refresh due while the last is still on its way waits for the next.
flat_has "$daemon_code" 'private def refreshRound [(]rt : Rt M[)] [(]now : Nat[)] : IO [(]Rt M[)] := do let mut rt := rt if let some task := rt[.]refreshing then if ← IO[.]hasFinished task then if let [.]error err[[:space:]]*← IO[.]wait task then report s!"[^"]*" rt := [{] rt with refreshing := none [}] unless Linger[.]Session[.]process[.]refreshDue rt[.]refreshedAt now do return rt if rt[.]refreshing[.]isSome then return [{] rt with refreshedAt := some now [}] let refreshing ← Writers[.]call [.]refresh rt[.]refreshFiles return [{] rt with refreshing := some refreshing, refreshedAt := some now [}]' \
  || fail "a daemon refreshes its files' times other than when the session's process says they are due"
flat_has "$daemon_code" 'private def refreshFiles [(]id : String[)] : IO Unit := do let dirs ← Paths[.]dirs for path in Linger[.]Session[.]process[.]refreshed dirs[.]sockets dirs[.]state id do discard <[|] Os[.]Shell[.]setTimes path none' \
  || fail "a daemon refreshes the times of other files than the session's process lists"
[ "$(code_count 'refreshFiles := refreshFiles id' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 3 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])refreshRound([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "a runtime a daemon builds for its session does not refresh its files, or a round refreshes them other than first"
code_grep '^[[:space:]]+let accepting := rt[.]conns[.]length < maxClients && rt[.]acceptAfter[.]all [(]now ≥ ·[)] && !waiting$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "listener admission must count every transport, honor its retry deadline and admit none while an upgrade waits"
code_grep '^[[:space:]]+#[[][(]if accepting then POLLIN else 0[)],' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "listener polling no longer uses the admission guard"
code_grep '^[[:space:]]+for _ in List[.]range [(]maxClients - rt[.]conns[.]length[)] do$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "accept budget no longer includes retired transports"
[ "$(code_count '^[[:space:]]+let polled := rt[.]conns$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])poll fds ' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  || fail "the daemon polls other than once, in its poll round, which freezes its fd set"
[ "$(code_count '^[[:space:]]+for c in polled do$' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "fd construction and readiness must use the same frozen connections"
# A session that ended is served by the loop's own rounds until its name is free (`endedRound`), so
# that it answers every request meanwhile, as `ended_answers` says it answers them: each steps every
# event its poll gathered, and hears each write that is over (`collectAll`), so that what waits for
# them decides as they stand then. The connections its ending told are let go first, each of them
# closed once it read what it was owed or as its one grace period, the process's `drainTimeoutMs`,
# ends, and one that connects meanwhile is not waited for (`drain`).
for tie in \
  'private def endedRound [(]limitMs : Nat[)] [(]login : Bool[)] [(]latest : IO[.]Ref [(]Rt M[)][)] [(]rt : Rt M[)] : IO [(]Rt M[)] := do let [(]polled, events[)] ← pollRound rt [(]some limitMs[)] latest[.]set polled let now ← monotonicMs let events ← observing polled login events let stepped ← pump [{] polled with exiting := false [}] [(]events [+][+] [[][.]tick now[]][)] let [(]rt, _[)] ← collectAll [{] stepped with exiting := true [}] latest[.]set rt rt[.]afterRound' \
  'let mut rt := rt for c in rt[.]conns do rt := [(]← runEffect rt [(][.]close c[.]fd[.]toNat[)][)][.]1 let gone := [(]M[.]peers rt[.]st[)][.]map fun peer => Event[.]closed peer[.]id rt ← pump [{] rt with exiting := false [}] gone rt := [{] rt with exiting := true [}] latest[.]set rt let deadline := [(]← monotonicMs[)] [+] Linger[.]Session[.]process[.]drainTimeoutMs while rt[.]conns[.]any [(]·[.]closeBy[.]any [(]· ≤ deadline[)][)] do rt ← endedRound saveCheckMs login latest rt return rt'; do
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
flat_has "$daemon_code" 'if r &&& [(]POLLIN [|][|][|] POLLHUP [|][|][|] POLLERR[)] != 0 && !Session[.]framer[.]holds current[.]framer && !waiting then let received ← try read c[.]fd 65536 catch _ => pure none match received with [|] some bs => if bs[.]size > 0 then rt := rt[.]setConn [{] current with framer := Session[.]framer[.]take current[.]framer bs[.]toList [}] [|] none => rt ← rt[.]closeConn c[.]fd events := events [+][+] [[][.]closed c[.]fd[.]toNat[]]' \
  || fail "client read errors must close only that peer through the proved transition, and a read must reach the session through its framer, only while it holds nothing and no upgrade waits"
flat_has "$daemon_code" 'if let some current := [(]rt[.]conn[?] c[.]fd[)][.]filter [(]·[.]reads[)] then let [(]framer, released[)] := Session[.]framer[.]release current[.]framer c[.]fd[.]toNat rt := rt[.]setConn [{] current with framer [}] events := events [+][+] released' \
  || fail "a connection's events must reach the session one release of its framer a round, through Linger.Session.framer, and none while the replies and notices its outbox holds pass outbufCap"
code_grep '^def Conn[.]reads [(]c : Conn[)] : Bool := Session[.]outbox[.]reads outbufCap c[.]box$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  && code_grep '^def Conn[.]pending [(]c : Conn[)] : Bool := Session[.]outbox[.]busy c[.]box$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "whether the daemon reads a connection, or owes it output, is other than its outbox says under outbufCap"
[ "$(code_count 'framer[.](take|release)([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 2 ] \
  || fail "the daemon feeds or releases a connection's framer outside its one read and its one release a round"
flat_has "$daemon_code" 'if fenced then for c in rt[.]conns do if !c[.]closing then let received ← try read c[.]fd 65536 catch _ => pure none let [(]framer, fences[)] := Session[.]framer[.]fences c[.]framer c[.]fd[.]toNat [[][(]received[.]getD ByteArray[.]empty[)][.]toList[]] rt := rt[.]setConn [{] c with framer [}] events := events [+][+] fences events := events [+][+] told' \
  || fail "the round that raises the session's ending must give the session, ahead of the ending's events, each open connection's fences, after one more read, through Linger.Session.framer"
[ "$(code_count 'framer[.]fences([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 1 ] \
  || fail "the daemon releases a connection's fences outside the round that raises the session's ending"
[ "$(code_count 'read c[.]fd([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/*.lean')" -eq 2 ] \
  || fail "the daemon reads a connection outside its round's one read and the ending's one more"
# Nor does the poll wait while the round holds events it collected before it polls, what it heard
# of the session's saves (`collectSave`, `lateSave`), which come first among the round's events: a
# quiet session's poll would hold them, and what they tell its clients, until some other event or
# the next refresh. Linger.Session.Suites.Robust hears a failed save at a session's cadence told
# in an attached client's title, and the next cadence's save land, with nothing else happening.
flat_has "$daemon_code" 'if rt[.]conns[.]any fun c => Session[.]framer[.]holds c[.]framer && c[.]reads then deadlines := now :: deadlines -- the round steps the events it holds without waiting: a quiet session'\''s poll would hold them, -- and what they tell the session'\''s clients, until some other event or the next refresh if !held[.]isEmpty then deadlines := now :: deadlines deadlines := [(]rt[.]refreshedAt[.]getD now [+] Linger[.]Session[.]process[.]refreshMs[)] :: deadlines let timeout := Linger[.]Session[.]process[.]pollTimeout now deadlines' \
  || fail "the poll must not wait while a connection the daemon reads holds a message in its framer, or while the round holds events it collected before it polls"
flat_has "$daemon_code" 'let [(]rt, saved[)] ← collectSave rt let [(]rt, late[)] := lateSave rt now -- the events the round holds before it polls, which come first and which its poll does not wait -- for; the round'\''s other collections give none let held := saved [+][+] late' \
  && flat_has "$daemon_code" 'revs ← poll fds evts timeout catch err => rt := rt[.]fails s!"[^"]*" let mut events : List Event := held' \
  || fail "the events a round holds before it polls must be what it heard of the session's saves, and come first among its events"
flat_has "$daemon_code" 'evts := evts[.]push [(][(]if c[.]closing [|][|] Session[.]framer[.]holds c[.]framer [|][|] waiting [|][|] !c[.]reads then 0 else POLLIN[)] [|][|][|] [(]if c[.]pending then POLLOUT else 0[)][)]' \
  || fail "a connection whose framer holds a message, or whose outbox holds replies and notices past outbufCap, or any while an upgrade waits, must not be polled for input"
flat_has "$daemon_code" 'let mut rt := [{] rt with upgrades := [[][(]asker, exe[)][]] [}] for [(]other, _[)] in others do rt ← refuse rt other "another upgrade is under way" if !rt[.]exiting && rt[.]conns[.]any fun c => Session[.]framer[.]holds c[.]framer && c[.]reads then return rt rt := [{] rt with upgrades := [[][]] [}]' \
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
# A round reads at most `Notify.perRound` of the program's notifications, each one datagram of at
# most `Notify.cap` bytes, and steps each as one `notified` event, which the daemon makes nowhere
# else: a program that floods its socket holds up a round by that many reads at most. No headline
# can state it, since the step steps every event it is given.
flat_has "$daemon_code" 'for _ in List[.]range Linger[.]Session[.]Notify[.]perRound do match ← read fd [(]USize[.]ofNat Linger[.]Session[.]Notify[.]cap[)] with [|] some bs => if bs[.]isEmpty then break events := events [+][+] [[][.]notified bs[.]toList[]]' \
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
  'let st := M[.]boot vt0 fields [(]metadata [(]toString pid[)][)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a session starts outside the process's environment, reset, failureStatus, metadata or started: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_.])(trySpawnPty|spawnPty)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])programEnv([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean')" -eq 1 ] \
  || fail "a program starts on a terminal other than as the daemon's one start does, or with an environment other than Linger.Session.process.programEnv's"
# A session's end sends its program's process group, at once, and the rest of its terminal
# session the signals of the process's `ending`, SIGHUP and then SIGKILL at the grace
# (`stops_exactly`, over the world claims `Os.Signal.Group` and `Signal.Ends`, which their checks
# and the attach suite test), while the program is unreaped, by every ending alike, a kill's, a
# stop signal's and the program's own (`stopProgram`: `stopChild` unless the program has ended,
# `endSession` once it has), and only then tells anyone how the session ended
# (`step_ending_order`) or writes the end record. A program the daemon took over from an older one
# is signalled through its pidfd, and its group and terminal session by its pid only while that
# pidfd says its new parent has not reaped it (`Program.unreaped`), since its pid may name another
# process after. A stop that cannot send a signal reports it and sends the next all the same.
for tie in \
  'match send[.]target with [|] [.]program => try match program[.]taken with [|] some pidfd => discard <[|] pidfd[.]signal send[.]signal [|] none => kill pid send[.]signal catch err => report s!"[^"]*" [|] [.]group => if ← program[.]unreaped then try discard <[|] signalGroup pid send[.]signal catch err => report s!"[^"]*" try discard <[|] signalSession pid send[.]signal catch err => report s!"[^"]*"' \
  'try endAll program ended catch err => report s!"[^"]*"' \
  'private def endSession [(]program : Program[)] : IO Unit := endAll program [(]pure true[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a session's processes end other than by Session.process.ending: $tie"
done
# A stop sends each signal of the process's `ending` once, as the bound on a kill's path counts
# its waits (`kill_told_within`): a program that still runs is ended with the rest of its group
# and its terminal session in one pass, `stopChild`, whose looks wait for them all, and
# `endSession` runs only once a wait said how the program ended, for what of its group and its
# session outlives it; an upgraded image whose handoff does not load stops its program with
# `stopChild` alone. The looks of the wait of a SIGKILL to the group send it again, to a process
# started after a listing, and every other look only asks, since a second SIGHUP can mean
# something else to a program, such as a reload.
for tie in \
  'let gone [(]signal : UInt32[)] : IO Bool := do if program[.]taken[.]isSome then programEnded else return [(]← programEnded[)] [&][&] [(]← signalSession program[.]pid signal[)] == 0' \
  'for send in Linger[.]Session[.]process[.]ending do if ← gone 0 then return deliver program send let look : UInt32 := if send[.]target == [.]group [&][&] send[.]signal == 9 then 9 else 0 if ← within send[.]wait 50 [(]gone look[)] then return' \
  'private def stopProgram [(]rt : Rt M[)] : IO Outcome := do match rt[.]ending with [|] some outcome => try endSession rt[.]program catch err => report s!"[^"]*" return outcome [|] none => stopChild rt[.]program' \
  'discard <[|] stopChild [{] pid [}] discard <[|] reapNohang pid'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a stop sends the signals of Session.process.ending other than once, or the looks of its SIGKILL send none: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_.])endSession([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' \
    'Linger/*/WorldCode/*.lean')" -eq 2 ] \
  || fail "endSession runs other than in stopProgram, once a wait said how the program ended"
# A kill reaches the same ending as a program's own end (`stops_exactly`,
# `ending_protocol`): the stop runs `Session.Stop.ending` and answers how the program ended, which
# the driver hands back to the session as `.stopped`, as the model's `Driver.feedback` says and
# `daemon_performs_model` holds the driver to; every other ending asks for the stop first
# (`step_ending_order`), and its answer goes unheard, since the ending stops the driver.
flat_has "$daemon_code" '[|] [.]stopProgram => do let outcome ← stopProgram rt return [(][{] rt with ending := some outcome [}], outcome[)]' \
  || fail "the daemon stops a program other than by Session.Stop.ending, or keeps how it ended from the session"
code_grep '^[[:space:]]+[|] [.]stopProgram, outcome => [[][.]stopped outcome[]]$' 'Linger/Session/CoreSpec.lean' > /dev/null \
  || fail "the driver no longer hands a stopped program's end back to the session"
# A stop signal to the daemon reaches the session as its event (`step_signal_saves`): the signal
# pipe carries it, and the daemon reads a round's bytes, each kind once, as `Os.Shell.signalRead`
# reads them (the world claim `Os.Signal.Piped`, which its check tests), and ends the round as its
# process does, which `signals_standard` and `stop_heard` hold to the spec's (`Session.stopOf`,
# `Session.endOfRound`): the first stop signal a round heard is the session's event, before the
# program's end when it came first, after the fences the ending answers, read once more from each
# open connection, as above, and a stop is heard however many of a child's ends came before it;
# the end record the session asks for (`Effect.record`) is the one the daemon writes, off its loop,
# and the release that gives the name up waits for (`release`). Linger.Session.Suites.Resume
# sends SIGTERM to a daemon and reads what it left. A
# round asks after the program's end as the process decides of what it told the daemon
# (`Session.asksOf`, which `end_heard` holds the process to): whether it has a pipe, whether the
# pipe polled readable, whether the round read the terminal's end and whether a taken-over
# program's pidfd polled readable; Linger.Session.Suites.Delivery drives the round that reads a
# terminal's end with a pipe that carries nothing.
for tie in \
  'let signals ← match ← signalPipe[.]toBaseIO with' \
  'let carried := watchEnd && revs[[]2[]]! &&& [(]POLLIN [|][|][|] POLLHUP [|][|][|] POLLERR[)] != 0 if carried then if let [.]ok bytes[[:space:]]*← [(]signalRead [(]rt[.]signals[.]getD closedFd[)][)][.]toBaseIO then heard := bytes[.]toList' \
  'let taken := watchTaken && revs[[]4[]]! &&& [(]POLLIN [|][|][|] POLLHUP [|][|][|] POLLERR[)] != 0 let asked := Linger[.]Session[.]process[.]asks [{] piped := rt[.]signals[.]isSome, carried, closed, taken [}] let mut ended : List Event := [[][]] if rt[.]ending[.]isNone && asked then' \
  'rt := [{] rt with ptyOpen := false [}] closed := true' \
  'let stop := Linger[.]Session[.]process[.]stopOf heard let [(]fenced, told[)] := Linger[.]Session[.]process[.]endOfRound stop ended if fenced then for c in rt[.]conns do' \
  'events := events [+][+] fences events := events [+][+] told return [(]rt, events[)]' \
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
# The daemon reads the signal pipe once a round; the loop's module names `signalRead` once more, in
# its list of the os package's calls (`loop_off_disk`, below), which the count skips, as it skips
# the checks of the world claims, which are no part of the program and read a pipe of their own.
[ "$(code_grep '(^|[^[:alnum:]_.])signalRead([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
    | grep -vc '^Linger/Session/WorldCode/Daemon/Loop[.]lean:[0-9]*:  kill signalGroup signalSession signalRead ')" -eq 1 ] \
  || fail "the program reads the signal pipe other than once a round, in the daemon's poll, as Os.Signal.Piped's reads"
# A daemon's checkpoint saves and record writes start on the writer of the call each is, the
# disk's, as the process's `ask` decides (`bounded`): while one runs, a later one waits in place
# of any that waited, so a slow disk holds up no answer and writes never queue; each write is held
# with its call, so that the one that waited starts on its own call's writer.
flat_has "$daemon_code" 'def Offloop[.]ask [(]w : Offloop[)] [(]c : Linger[.]Session[.]Loop[.]Call[)] [(]write : IO Unit[)] : IO Offloop := do match Linger[.]Session[.]process[.]ask w [(]c, write[)] with [|] [(]w, none[)] => return w [|] [(]w, some [(]c, write[)][)] => return [{] w with running := some [(]← Writers[.]call c write[)] [}]' \
  && flat_has "$daemon_code" 'abbrev Offloop : Type := Linger[.]Session[.]Offloop [(]Task [(]Except IO[.]Error Unit[)][)] [(]Linger[.]Session[.]Loop[.]Call × IO Unit[)]' \
  || fail "an off-loop write starts other than as Session.process.ask decides, on the writer of the call it is"
# No file system holds up a daemon's loop (`loop_off_disk`): each call its loop makes that can wait
# on a disk or on another process, a write or a removal of its files, its log's lines among them, a
# refresh of their times, the name a line says, a look at its program's foreground and an
# upgrade's probe, goes to the writer the session's process names for it (`Process.callOn`), one
# of the threads, those the process lists (`Process.writers`), that each of linger's entries that
# runs a daemon starts before its first round and stops as it ends (`daemonEntry`), each once one
# can start (`Os.Shell.dedicated`); and the loop waits for it only as the process says
# (`Process.awaits`). A writer that could not start leaves its calls to the loop, which the log
# tells at once. The loop's module calls of the os package only what waits on no file system:
# polls, reads and writes of the descriptors it holds, an accept, signals, a look whether a child
# ended, ioctls of its terminal, the clocks, a nap and an upgrade's exec, and of /proc only the
# list of its program's terminal session's processes (`signalSession`), which reads no process's
# memory; it reads, writes or looks up no file, starts no thread or process, writes no standard
# stream and calls the closures of the session's files only to hand them to the disk's writer,
# each through its wrapper. Linger.Session.Suites.Robust stalls the log on a full FIFO and a read
# of the names directory on a FIFO no writer opens, and checks that the daemon answers all the same.
loop_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Daemon/Loop.lean)"
flat_has "$loop_code" 'open Os[.]Shell [(]POLLIN POLLOUT POLLERR POLLHUP close setNonblock read poll write winsizeSet accept kill signalGroup signalSession signalRead peekNohang reapNohang echoOf monotonicMs realtimeS nap execImage[)]' \
  && [ "$(code_count '(^|[^[:alnum:]_.])open Os([[:space:]]|[.]|$)' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 1 ] \
  && [ -z "$(code_grep '(^|[^[:alnum:]_])Os[.]Shell([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon/Loop.lean' \
      | sed -E 's/^[^:]+:[0-9]+://' \
      | grep -Fvx 'open Os.Shell (POLLIN POLLOUT POLLERR POLLHUP close setNonblock read poll write winsizeSet accept' \
      | sed -E -e 's/$/ /' -e 's/Os[.]Shell[.]Pidfd([^.[:alnum:]_])/Pidfd\1/g' \
      | grep -E '(^|[^[:alnum:]_])Os[.]Shell([^[:alnum:]_]|$)')" ] \
  || fail "the daemon's loop calls the os package other than through its list of the calls that wait on no file system"
! code_grep 'IO[.]FS|IO[.]Process|asTask|dedicated|Task[.]spawn|(^|[^[:alnum:]_])e?print(ln)?([[:space:](!]|$)|(^|[^[:alnum:]_])dbg|getStderr|getStdout|getStdin|(^|[^[:alnum:]_.])(Names|Paths|Resume|Inventory|Checkpoint|Record|Takeover|Migrate)[.]|removeFile|writeFile|setTimes|readFile|readBinFile|createFile|hardLink|createDir|(^|[^[:alnum:]_])(isDir|pathExists|readDir|metadata|walkDir|appPath|appDir|currentDir)([^[:alnum:]_]|$)|(^|[^[:alnum:]_.])(open|export)[[:space:]]+(IO|System)([^[:alnum:]_]|$)' \
    'Linger/Session/WorldCode/Daemon/Loop.lean' \
  || fail "the daemon's loop touches a file, starts a thread or a process or writes a standard stream itself"
loop_disk="$(code_grep 'rt[.](saveCkpt|dropCkpt|saveFinal|dropFinal|saveRecord|refreshFiles|saveWrite|dropWrite|finalWrite|dropFinalWrite)([^[:alnum:]_]|$)' \
    'Linger/Session/WorldCode/Daemon/Loop.lean' | sed -E 's/^[^:]+:[0-9]+:[[:space:]]*//')"
expected_loop_disk='rt.saveCkpt st wall
rt.dropCkpt
rt.saveFinal flush st
rt.dropFinal
(rt.finalWrite (Linger.Session.process.fenceFlushes .release .final) st)
let records ← rt.records.ask (.write .record) (rt.saveRecord (.running (some seen)))
return (← rt.askSave (rt.saveWrite st ask.wall) ask, ())
return (← rt.askSave rt.dropWrite (← SaveAsk.now false), ())
let finals ← rt.finals.ask (.write .final) rt.dropFinalWrite
let records ← rt.records.ask (.write .record) (rt.saveRecord r)
let refreshing ← Writers.call .refresh rt.refreshFiles
let rt ← rt.askSave (rt.saveWrite rt.st ask.wall) ask
rt ← rt.askSave (rt.saveWrite rt.st ask.wall) ask'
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
  'def waitOf [(]c : Linger[.]Session[.]Loop[.]Call[)] : Nat := match Linger[.]Session[.]process[.]awaits c with [|] [.]upTo ms => ms [|] [.]upgrade ms => ms [|] [.]never => 0' \
  'call [.]look [(]foreground fd[)] rt[.]looking[.]set [(]some task[)] unless ← within [(]waitOf [.]look[)] 1 [(]IO[.]hasFinished task[)] do return none' \
  'let task ← call [.]probe [(]probeRun exe args[)] rt[.]probing[.]set [(]some task[)] unless ← within [(]waitOf [.]probe[)] 10 [(]IO[.]hasFinished task[)] do' \
  'def handoff [(]id : String[)] [(]bytes : ByteArray[)] : IO [(]Task [(]Except IO[.]Error String[)][)] := call [(][.]write [.]handoff[)] do' \
  'def remove [(]write : Task [(]Except IO[.]Error String[)][)] : IO [(]Task [(]Except IO[.]Error Unit[)][)] := call [(][.]write [.]handoff[)] do if let [.]ok path[[:space:]]*← IO[.]wait write then'; do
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
  'let serve := Linger[.]App[.]Api[.]serveUpgraded id path [(]UInt32[.]ofNat pid[)] daemonEntry do' \
  '[|] some pid => daemonEntry do Linger[.]App[.]Api[.]serveTakeover report id [(]UInt32[.]ofNat pid[)] return [.]done'; do
  flat_has "$cli_code" "$tie" \
    || fail "an entry runs a daemon other than with the writers its image starts before its first round: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_.])daemonEntry([^[:alnum:]_]|$)' Linger/App/WorldCode.lean)" -eq 6 ] \
  && [ "$(code_count 'Writers[.](start|stop)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 2 ] \
  && [ "$(code_count 'serve(Daemon|Start|Resume|Upgraded|Takeover) ' Linger/App/WorldCode.lean)" -eq 5 ] \
  || fail "a daemon runs other than through daemonEntry, or the daemon's writers start or stop elsewhere"
# The last write decides a fence, and no clock but an upgrade's own (`last_write_decides`): what
# gives up the name, the image or the process, or begins the program, waits until none of the
# writes the session's process says it waits for is in flight, however long the disk takes, and
# each that failed counts (`Process.fenceDecides`): a start's first writes, whose tasks tell how
# they stand (`standsOf`), and once the loop runs, the last write of each kind, in flight, landed
# or failed as its collector heard it (`Rt.heard`, `Rt.stands`), which a fence collects at each
# look (`collectAll`); a daemon's end waits for its log's lines alone (`Writers.stop`). What a
# fence that does not pass leaves is put back as the process says (`Process.putsBack`,
# `refused_leaves_nothing`): a start's first writes and an upgrade's handoff, whose removal follows
# its write whenever it lands (`Writers.remove`), and which bars the next upgrade until it is over
# (`Process.bars`). The process's `lateMs` only tells: that a save is late, to those attached, and
# that a name is held for its last writes, to the daemon's log. No program module reads
# `stillMs`, how long an upgrade holds its session still, but as the process's `awaits` says it
# (`Writers.waitOf`), or names a part of the fences outside the bundle (session.sh).
for tie in \
  'private def standsOf [(]write : Task [(]Except IO[.]Error Unit[)][)] : BaseIO Linger[.]Session[.]Disk[.]Stands := do unless ← IO[.]hasFinished write do return [.]running match ← IO[.]wait write with [|] [.]ok [(][)] => return [.]landed [|] [.]error _ => return [.]failed' \
  'private def Rt[.]heard [(]rt : Rt M[)] [(]k : Linger[.]Session[.]Disk[.]Kind[)] : Option [(]Except IO[.]Error Unit[)] → Rt M [|] some [(][.]ok [(][)][)] => [{] rt with failing := rt[.]failing[.]erase k [}] [|] some [(][.]error _[)] => [{] rt with failing := withKind rt[.]failing k [}] [|] none => rt' \
  'let rt := [(][{] rt with saves, saveAsks := if ended[.]isSome then [(]rt[.]saveAsks[.]2, none[)] else rt[.]saveAsks, saveRaised := false [}] : Rt M[)][.]heard [.]checkpoint ended' \
  'let [(]records, ended[)] ← rt[.]records[.]collect block let rt := rt[.]heard [.]record ended' \
  'return [(][{] rt with finals [}] : Rt M[)][.]heard [.]final ended' \
  'let ended ← IO[.]wait task return [(][{] rt with handoff := none [}] : Rt M[)][.]heard [.]handoff [(]some [(]ended[.]map fun _ => [(][)][)][)]' \
  'private def Rt[.]inFlight [(]rt : Rt M[)] : Linger[.]Session[.]Disk[.]Kind → Bool [|] [.]checkpoint => rt[.]saves[.]running[.]isSome [|] [.]record => rt[.]records[.]running[.]isSome [|] [.]final => rt[.]finals[.]running[.]isSome [|] [.]handoff => rt[.]handoff[.]isSome [|][|] rt[.]dropping[.]isSome [|] [.]log => rt[.]logInFlight' \
  'private def Rt[.]stands [(]rt : Rt M[)] [(]k : Linger[.]Session[.]Disk[.]Kind[)] : Linger[.]Session[.]Disk[.]Stands := if rt[.]inFlight k then [.]running else if rt[.]failing[.]contains k then [.]failed else [.]landed' \
  'private def collectAll [(]rt : Rt M[)] : IO [(]Rt M × List Event[)] := do let [(]rt, events[)] ← collectSave rt let rt ← collectRecord rt let rt ← collectFinal rt let rt ← collectHandoff rt return [(][{] rt with logInFlight := ← Writers[.]logBusy [}], events[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a daemon hears how its writes ended, or tells how they stand, other than as each ended: $tie"
done
[ "$(code_count 'process[.]fenceDecides([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 4 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])heard [.](checkpoint|record|final|handoff)([^[:alnum:]_]|$)|^[[:space:]]+[.]checkpoint ended$' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 4 ] \
  && [ "$(code_count 'process[.]putsBack([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  && [ "$(code_count 'process[.]bars([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  && [ "$(code_count 'process[.]lateMs([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  && ! code_grep '(^|[^[:alnum:]_])stillMs([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a fence is decided, what it refuses put back, the next upgrade barred or lateness told elsewhere than at the start's, the upgrade's, the release's and the exit's one place each, or a runtime shell reads stillMs itself"
# A log tells each line it drops (`log_lines_told`): the loop offers its log's lines to the log's
# writer, which holds them and takes them as the session's process does (`Process.offer`,
# `Process.take`). An upgrade's exec and the end of a daemon's process wait for them, as for any
# write (`last_write_decides`): the upgrade's fence asks at each look, after everything that look
# said, whether the log's writer holds lines (`collectAll`, `Writers.logBusy`), and from its
# decision to the exec the loop says nothing, and pumps the session only for an upgrade it refuses,
# so that the image it replaces loses no line of its log; and a daemon that ends hands the log's
# writer one call more, which is over once each line before it is written, and waits for it
# (`Writers.stop`).
for tie in \
  'lines := Linger[.]Session[.]process[.]offer Line[.]size now[.]lines l, draining := true [}] return !now[.]draining if idle then discard <[|] call [(][.]write [.]log[)] [(]drain rt[.]log[)]' \
  'match Linger[.]Session[.]process[.]take now[.]lines with' \
  'def logBusy : IO Bool := do let some rt ← current[.]get [|] return false rt[.]log[.]atomically do return [(]← get[)][.]draining' \
  'let mut fedBack : List Event := [[][]] let still := Writers[.]waitOf [(][.]write [.]handoff[)] let deadline := [(]← monotonicMs[)] [+] still let mut decided : Option Bool := none repeat let [(]next, events[)] ← collectAll rt rt := next fedBack := fedBack [+][+] events decided := Linger[.]Session[.]process[.]fenceDecides [.]replace rt[.]stands if decided[.]isSome then break unless ← nap deadline 10 do break let events := fedBack' \
  'let last ← call [(][.]write [.]log[)] [(]pure [(][)][)] let over : IO Bool := do let lines : Linger[.]Session[.]Disk[.]Stands := if ← IO[.]hasFinished last then [.]landed else [.]running let stands : Linger[.]Session[.]Disk[.]Kind → Linger[.]Session[.]Disk[.]Stands := fun [|] [.]log => lines [|] _ => [.]landed return [(]Linger[.]Session[.]process[.]fenceDecides [.]exit stands[)][.]isSome unless ← over do discard <[|] IO[.]wait last current[.]set none'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a daemon holds, takes or waits for its log's lines other than as the session's process does: $tie"
done
replace_span="$(printf '%s\n' "$loop_code" | sed -n 's/.* let write ← Writers[.]handoff id \(.*\) execImage exe .*/\1/p')"
[ -n "$replace_span" ] \
  && ! printf '%s\n' "$replace_span" \
    | grep -Eq '(^|[^[:alnum:]_])(report|reportNamed|say|eprint|eprintln|println|print)([^[:alnum:]_]|$)' \
  && [ "$(printf '%s\n' "$replace_span" | grep -Eo '(^|[^[:alnum:]_.])pump ' | wc -l)" -eq 1 ] \
  && printf '%s\n' "$replace_span" \
    | grep -Fq 'let refused (rt : Rt M) (why : String) : IO (Rt M × String) := do return (← pump (← dropHandoff rt write) events, s!"{why}, so the session keeps running")' \
  || fail "the daemon's loop says something, or pumps its session, between an upgrade's handoff and its exec, so that the image it replaces may lose a line of its log"
# Every wait sleeps through `Os.Shell.nap`, as `Os.Wait.next` decides (`wait_ends`, over the world
# claim `Wait.Lasts`, which its check tests): at least 1 ms and at most its step, never past its
# deadline, and `false` once that has passed, when the wait reports what it missed. No wait of
# linger's modules sleeps with no deadline: `start`, `resume` or an attach waiting on a daemon that
# took the request's ticket (`awaitReport`) naps at most `takenWaitMs` past its wait, after which
# the command says that it cannot tell whether the program started. Only the os package's waits
# sleep through `Os.Shell.pause`, a process waiting to be continued once it stopped itself in its
# terminal's background (`stopSelf`), and a talk waiting for its program's end (`Talk.wait`), as a
# wait for a child's end waits. No timer task stands in for a deadline. The program is every
# module but proofs, tests, suites and checks, which run apart from it.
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
! code_grep '(^|[^A-Za-z0-9_])pause [0-9]' 'Linger/*.lean' \
  || fail "a wait of linger's modules sleeps with no deadline"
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
flat_has "$daemon_code" 'try setNonblock fd catch err => close fd throw err' \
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

# The shared driver proves feedback order, termination and invariant preservation.
# Its IO adapter must forward the actual state and retain the returned state/exit.
printf '%s\n' "$daemon_code" | CG_RE='(^|[[:space:]])def pump [(]rt : Rt M[)] [(]evs : List Event[)] : BaseIO [(]Rt M[)] := do let ⟨st, world, exiting⟩ ← Session[.]drive[.]run M[.]step executeEffect [{] st := rt[.]st, world := rt, exiting := rt[.]exiting [}] evs let paint := world[.]paint let world := [{] world with paint := Replay[.]Cache[.]empty [}] let marked [(]c : Conn[)] : Conn := [{] c with box := Session[.]outbox[.]mark outbufCap c[.]box [(]M[.]screen st[)] [}] let world := [{] world with conns := world[.]conns[.]map marked [}] return [{] world with st, exiting, paint := paint[.]follow [(]M[.]screen st[)] [}]' awk "$CODE_AWK" >/dev/null \
  || fail "daemon pump must use the proved driver with its actual state and exit flag, and mark every connection's outbox with the session's terminal under outbufCap"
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
# attach suite test).
for tie in \
  '[|] [.]checkpoint => do let ask ← SaveAsk[.]now true return [(]← rt[.]askSave [(]rt[.]saveWrite st ask[.]wall[)] ask, [(][)][)]' \
  'private def Rt[.]saveWrite [(]rt : Rt M[)] [(]st : M[.]State[)] [(]wall : Nat[)] : IO Unit := do try rt[.]saveCkpt st wall catch err =>' \
  'match Linger[.]Session[.]process[.]done w with [|] [(]w, some [(]c, write[)][)] => return [(][{] w with running := some [(]← Writers[.]call c write[)] [}], some ended[)]' \
  'let status := M[.]status rt[.]st let ask := Linger[.]Session[.]Record[.]askStart rt[.]ask status[.]asks now let seen := [{] status with askedAt := ask[.]join [}] if rt[.]published == some seen then return [{] rt with ask [}] let records ← rt[.]records[.]ask [(][.]write [.]record[)] [(]rt[.]saveRecord [(][.]running [(]some seen[)][)][)] return [{] rt with records, published := some seen, ask [}]' \
  'let now ← monotonicMs let events ← observing rt. login events rt ← pump rt. [(]events [+][+] [[][.]tick now[]][)]' \
  'rt ← flushPty rt if !rt[.]exiting then rt ← publish rt now latest[.]set rt'; do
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
