# Suite fixed-sleep ratchet: load changes latency, never results, so a check waits for the event it
# checks (`await`, `Client.awaitText`, `Client.awaitFrame`) under a hang guard only. The sleeps left
# are negative-assertion windows, which load can make miss what they look for but never fail,
# fixture pacing and lower bounds, which load only lengthens, and the harness's poll intervals; the
# image of a worker that ends soon after its start lives over a second first (`--brief-worker`), a
# lower bound. Both ratchets count the suites, under Verify/ and each component's Suites/, but not
# lingertest's shim smoke test, which they never counted. The quiet suite's windows are a daemon's
# own wakeups, counted once every event before them was handled and every thread sleeps, and a poll
# with no timeout that must keep waiting, which only time passing can show. A terminal that a check
# reads slowly gives up a little at a time (`sips`), which is pacing.
SUITE_SLEEP_CAP=19
es_n="$(code_count 'IO[.]sleep([^[:alnum:]_]|$)' 'Verify/*' 'Linger/*/Suites/*' \
  ':!Linger/Os/Suites/Shim.lean')"
[ "$es_n" -le "$SUITE_SLEEP_CAP" ] \
  || fail "suite fixed sleeps grew to $es_n (cap $SUITE_SLEEP_CAP); wait for the event with await"
# Fixed drain windows: drain/drainStr with a literal deadline read for that long
# whatever arrives. Positive waits poll with Client.awaitText/awaitNeedle/awaitFrame, and a read
# to the end of a client that exits drains under `hangMs`, which returns at its end of file; none
# is left: a window in which nothing may arrive ends on an event the product emits.
SUITE_DRAIN_CAP=0
ed_n="$(code_count '(^|[^[:alnum:]_.])drain(Str)?[[:space:]]+[^[:space:]]+[[:space:]]+[0-9]' 'Verify/*' \
  'Linger/*/Suites/*' ':!Linger/Os/Suites/Shim.lean')"
[ "$ed_n" -le "$SUITE_DRAIN_CAP" ] \
  || fail "suite fixed drain windows grew to $ed_n (cap $SUITE_DRAIN_CAP); wait for a positive condition with awaitText"

# The program's timers, each with what bounds it. Work follows events: a wakeup no event paid
# for belongs only on this list, and every wait on it is bounded and says what it missed, so a
# loaded host slows linger down without hanging it. A new sleep, nap or poll joins the list with
# its bound, or waits on an event instead. Every bounded wait naps as `Os.Wait.next` decides
# (`wait_ends`); the one sleep with no deadline is the os package's `pause`, named below. The
# checks of the world claims, and the hang guard they wait under (`Os.WorldCode.Checks.Guard`), are
# no part of the program: they run apart from it, and its modules never import them.
#   App/WorldCode/Api: a started daemon's report, and for an attach the name's socket too, every
#     10 ms for at most startWaitMs (30 s), socketWaitCapMs (30 s) for an attach's, then, once
#     the daemon took the request's ticket, every 10 ms while it lives for at most takenWaitMs
#     (30 s) more, and once more once it ended; once a command took a daemon's report that it
#     started nothing, that daemon's end, every 10 ms for at most takenWaitMs (30 s)
#     (`awaitDaemonEnd`); a daemon that reported that its request started nothing, its command's
#     wait lock, every 10 ms for at most as long as that command waits, startWaitMs or
#     socketWaitCapMs and then takenWaitMs more (`reportTaken`); what a daemon that takes an
#     older one's session over tells, every 10 ms for at most upgradeWaitMs (55 s) while it lives
#     (`awaitMarks`), and its end once it is killed past that, as `Pidfd.endsBy` waits, for at
#     most the hang bound (`Os.hangMs`, 10 s); remote listings, every 5 ms for at most
#     remoteQueryTimeoutMs (3 s); every command that asks a session's daemon for something, its
#     wait for that daemon, with no deadline, as Session/WorldCode/Client waits, below, telling
#     once, after tellMs (1 s) in which the daemon says nothing, that it waits (`Env.waits`), but
#     a daemon's answer to its handover, for at most upgradeWaitMs (55 s), and a look at a name
#     its caller holds a lock of, `resume`'s and a rename's, for at most replyMs (10 s); an
#     attach, and `serve-table`'s, looks at a name whose daemon closed the attach before it let it
#     in, or that another process holds with no daemon answering, every 20 ms for at most
#     heldNameMs (45 s) from the first such look, and
#     `capture` at a held name, as
#     often and as long from the look that first found it held, each only while no daemon
#     holds the name (`heldWaits`); the final screen of a session a table did not see end, every
#     10 ms while its ending daemon holds the name, for at most heldNameMs (45 s)
#     (`finalScreen`), and how a session that an attach lost ended, every askAgainMs (20 ms), as
#     long, until whoever asked has left (`endedMeanwhile`); `wait`
#     looks at a held name every 20 ms for at most heldNameMs (45 s) from the look that first
#     found it so, as `Wait.decide` says, and at a name a daemon of another runtime directory
#     holds, or whose daemon let the wait go (`Peer.excess`), every waitAgainMs (1 s), never past
#     its deadline, while that daemon holds it, which it does until its session ends; and `kill`
#     waits for its daemon's answer and then for the end of the
#     program it asked to end, as `Kill.decide` says, with no deadline, since a program saves its
#     work then, saying what it waits for once each has lasted tellMs (1 s): it wakes for what
#     its daemon sends and as its daemon hangs up, which one whose session a signal ended does as
#     it gives the name up (`Client.awaitClosed`), and looks again 20 ms (`pause`) after a look
#     that did not end it, as at a name that a process holds and no daemon answers for or whose
#     daemon let the look go, and waitAgainMs later once it told what it waits for.
#   App/WorldCode/Remote: a remote attach's or table's bridge, the client's connection and its line
#     of the keyboard, with no timeout: it wakes only for what the client sends and types, its
#     leaving of each, the controls `serve` hands it and, once, for the host's letting the attach
#     in, for which what goes to the host waits, the line unread once `waitingCap` lines do; and,
#     once the client let both go, the relay of what it sent and then the host's end, each every
#     20 ms for at most endMs (10 s), after which its transport is stopped. A command's reads and
#     writes of its host's
#     `serve` wait as its talk's do, below, each answer it awaits until its method's
#     `Serve.remote.answerMs` (`remoteWaitMs`, 5 min) from when it began to write the call, the
#     handshake's among them and a bridge's, while awaiting the answer of a call that
#     `Serve.remote.deadMs` names, its host's next bytes until deadMs (`remoteWaitMs`, 5 min) from
#     its last, and once that passed, a look at what the host wrote that waits for nothing
#     (`Talk.written`), and its host's end once its answers came, endMs.
#   App/WorldCode/Serve: standard input, with no timeout: `serve` wakes only for input, and
#     `serve-table` for its pane's input once its table opened, a closed standard output, and its
#     table's opening and end; while a subscription is open, its sampler's next
#     listing, sampleMs (1 s) after the last one ended, looking at most once a second; `serve`'s
#     clock, noticeMs (30 s) after the connection last wrote a message or the clock last ticked,
#     ticking then, which writes only while a line it read has yet to be answered, until the
#     connection drained or failed, and woken at once when `serve` ends (`ticker`); its writer
#     waits for a message, with no timeout; a watch, as the person of a client of its session
#     (`Client.run`, below), for its connection, with no timeout of its own but a look that does
#     not wait once output came of which it has yet to ask a look (`followOn`): it wakes only for
#     the output, the `info` answers and the ending the daemon sends it, and once its watch
#     closed, which the step that closes it, or the connection's ending, tells it on a pair of
#     sockets of its own, as each of its waits for the daemon before it attached does
#     (`leaving`), and a table's mirror as a watch; a mirror that is over before its table, for
#     the table's conversation to end or its watch to close, each told it on a pair of its own, at
#     most the hang bound, hangMs (10 s), after which it ends the table, and a table whose session
#     ended, for its mirror's last look, told so too, as long at most, after which it parts
#     without one (`wokenWithin`); an attach and a table, as any
#     client waits (`Client.run`), for its closing, told so too, and, on another pair, for the
#     controls the step hands it and for its subscriber's reading on, a wake it takes with a look
#     that does not wait (`Waker.take`); what is typed to one, as a send waits for its session's
#     holder (`Client.typeOn`), and until the connection drained (`typist`); once input ended while
#     a watch, an attach or a table is followed, at most replySilenceMs (10 s) for what they await,
#     after which each control still awaiting is answered that no answer came and nothing waits for
#     a program any more, and no longer than the connection takes to drain (`Machine.finish`); a
#     look whether its client hung up, which does not wait (`hungUp`);
#     and a line its output does not take at once, every 200 ms, with no deadline while its input
#     is open, and once its input ended or hung up, for at most replySilenceMs (10 s) in which the
#     output takes nothing (`emitBy`).
#   Import/WorldCode: tmux's configuration and each read of a pane archive, every 10 ms for at most
#     commandMs (10 s).
#   packages/os, Os/WorldCode: `nap` and `pause`, the only sleeps; a full write's wait for its
#     descriptor to take more (`writeAll`), with no deadline, on its reader, as a blocking
#     write's; a wait for more of the environment a command handed its daemon on descriptor 3
#     (`awaitHanded`), for at most its caller's bound, which a daemon gives as `handedWaitMs`
#     (`Os.hangMs`, 10 s), at most `handedCap + 1` times (`bounded`, `patient`); the end of
#     `/usr/bin/id -ru`, which a user id no account entry tells is read from, every 10 ms for at
#     most the hang bound (`Os.hangMs`, 10 s), and the reap of one still running then, which it
#     kills with its group, as often and as long (`idRu`); a tool's end and
#     then its outputs', every 5 ms for at most its patience (`Os.Tool.patienceMs`, 10 s), and the
#     reap of one still running then, which it kills, every 5 ms for at most 1 s; on Linux, a
#     process that stopped itself in its terminal's
#     background before it sets the terminal (`stopSelf`), every 10 ms with no deadline (`pause`)
#     until it has been continued, which SIGCONT tells, or SIGTTOU no longer stops it: it looks
#     only until the stop takes it and once it is continued; a pidfd's look whether its process
#     ended (`Pidfd.ended`), which does not wait, and its wait for that end (`Pidfd.endsBy`),
#     every 10 ms until the deadline its caller gives; Os/WorldCode/Command: a stopped
#     command's output, every 5 ms for its grace period; a command's or a talk's end (`waitOf`,
#     `Job.wait`, `Talk.wait`), once its input closed or it was killed, as a wait for a child's end
#     waits, with no deadline (`pause`), looking again after a pause that doubles from 1 ms to
#     50 ms; a talk's read of its output and its
#     write of its input, in slices of sliceMs (200 ms), with no deadline but its caller's
#     (`Talk.readBy`, `Talk.writeBy`), and the end of a talk that writes to its standard error, every
#     10 ms until the deadline its caller gives (`Talk.errorsBy`); the reap of a command whose
#     output or errors, or of a talk whose errors, no thread could read, which it kills, every 10 ms
#     for at most the hang bound (`Os.hangMs`, 10 s) (`killStarted`); a talk's end until a
#     deadline, as `Talk.wait` looks but each pause cut
#     short at it (`Talk.waitBy`), for `Talk.finishBy`'s deadline and, for a talk that shares this
#     process's terminal, the grace `Talk.endBy` gives it after SIGTERM.
#   Selector/WorldCode: the picker, every 50 ms while it is open, for keys, the escape deadline and
#     a listing each second.
#   Session/CoreSpec: no timer: `Failures.nap` is how long the daemon's loop naps after a failed
#     round, below, and how long after a try to start a writer's thread that failed it tries again
#     (`OffDisk`, `Process.restartAfter`), at a deadline of its poll.
#   Session/WorldCode/Client: a wait for a session's daemon (`Waiting`), for what it sends or for
#     room for what is written to it, with no timeout but for when it is due to tell that it
#     waits, when its caller's deadline ends it, and what tells it that whoever asked has left
#     (`Waiting.ready`), and askAgainMs (20 ms) before a daemon that told nothing is asked again,
#     its connection lost or its queue of connections full, as a stopped daemon's fills
#     (`Waiting.again`); a send's wait for its session's holder, for room on its line of the
#     keyboard, for what the holder says as it closes the line and, while the keyboard's queue of
#     connections is full, for another try, as for a daemon, and a `send -`'s for standard input and
#     its line's close, or for standard input alone once the line closed, with no timeout
#     (`typeOn`); an `info` it asks, for at most replyMs (10 s), since its connection has room for
#     it (`sendMsg`); a saved view, every 200 ms for a resize; a client (`run`), for its connection,
#     while it reads it (`Attach.Wants.hears`), and what its person waits for, with no timeout but
#     theirs, and, while it has no connection, the queue of the socket being full or the session's
#     daemon having yet to answer the look before it, askAgainMs from one try to the next, with a
#     look that does not wait for what its person did before its connection brought more; the person
#     at a terminal, for what is typed, while the client reads it (`Attach.Wants.keys`), for their
#     line of the keyboard, for room in their terminal while it has yet to take what the attach
#     holds for it, every 200 ms for a resize, askAgainMs from one try to the next while the queue
#     of the keyboard is full, and for a title sample once a second; an attach's write of its
#     terminal, a look for room that does not wait before each write (`writeOut`); a client that is
#     over, for what the keyboard and, where the session ended, its person have yet to take of what
#     it holds (`Person.settle`), until its `patience` after it was over (leaveMs, 10 s), when its
#     leaving is late and it ends; its handback, and what the command line says on the terminal it
#     handed back (`sayBack`), for room in that terminal until its `patience` after its loop ended,
#     looking again askAgainMs after a write that found none of the room a look found, and what it
#     says while the attach holds the terminal, as long from when it says it; and, once its hold
#     filled, what its terminal still holds, until it held nothing for 100 ms, for at most replyMs
#     (10 s) (`drained`).
#   Session/WorldCode/Daemon/Hold: the holder's loop, until an event or a deadline: when its next
#     worker is due, at once after one that ended, and, once two in a row failed, ending soon after
#     their start or having said no round, as long after the last as a nap after a failed round
#     (`Hold.Effect.run`, `Failures.soon`); when its worker is late, heldMs (1 s) after the holder
#     began to leave the program's output unread (`Session.holder.patience`); while it awaits its
#     worker and that worker's process runs, the end of its wait for it (`Session.holder.awaits`),
#     stallMs (10 s) of the holder's own running, counted in rounds heldMs (1 s) apart at most, so
#     that a host that froze or a holder that was stopped ends no worker, and twice as long after
#     each worker it ended for getting nowhere, up to 160 s (`stallDoublings`), after which it ends
#     that worker (`Holding.count`, `Holding.silenced`); the next try at a line
#     it could not take from its keyboard, acceptRetryMs (1 s) after; the next try at its log's
#     thread where that could not start, as below; and, on a host where it has no signal pipe, a
#     look whether its program or a worker ended, once a second while the program's terminal is open
#     and every reapWaitMs, 10 ms doubling up to a second, once it closed. After a round of its loop
#     or of its worker's that failed, a nap of failedNapMs (100 ms), doubling while the rounds fail
#     in a row up to failedNapCapMs (1 s) (`Failures.nap`): a worker sleeps until its end
#     (`Rounds.after`), and the holder's next round rests until it, polling its keyboard and the
#     lines it hears alone with that end as its deadline, which a line that opens or what is typed
#     ends, and sleeps until it only where that poll fails (`Holding.round`).
#   Session/WorldCode/Daemon, Daemon/Loop and Daemon/Writers: the worker's loop, until an event or a
#     deadline, at the latest the next refresh of the times of the files it keeps where a cleaner
#     may clean, an hour after the last (`refreshMs`), and when a save that runs is late, lateMs
#     (5 s) after it was asked, which it tells (`lateSave`); the end of a call it handed a writer's
#     thread is an event, which wakes it (`Writers.bell`); an ended session's rounds until its name
#     is free, each stepping every event (`endedRound`): until those its ending told read it, for at
#     most drainTimeoutMs (10 s) (`drain`), and until its last writes are over and its program has
#     ended, with no deadline but when it has held the name for lateMs, as it then says what it
#     waits for, and at least until twice waitAgainMs after it last let a `wait` go, which looks
#     again meanwhile (`release`); a writer's thread that could not start, tried
#     again at a deadline of the loop's poll and never after a nap, as long after each try that
#     failed (`Process.restartAfter`, `Writers.restart`); a worker's start, for what its holder
#     tells it, and an upgrade's last look, for the rest of what it told, with no timeout, since a
#     holder that ends closes their channel (`Rt.listen`); a held startup claim, while no daemon
#     whose session is live holds the name, every 10 ms for at most claimWaitMs (10 s), each ask of
#     a daemon's `info` then waiting no longer; a start's first writes, whose end wakes it, with no
#     deadline, saying once that it waits after a second in which it looks every millisecond; a
#     loop's writes still in flight once it ended by an error, as a start's, looking every 10 ms in
#     that second (`Offloop.finish`); the loop's wait for a call it handed a writer's thread
#     (`Process.awaits`): a look at its program's foreground alone, whose end wakes it, for at most
#     lookMs (100 ms); each probe of the binary an upgrade names, whether it reads the formats the
#     session is handed in, every 10 ms for at most probeMs (10 s) for its end and its output's, and
#     the reap of one that has not answered, killed with its process group, as often and as long; a
#     writer's thread waits for its next call with no timeout, and only a call or its daemon's end
#     wakes it; and as the daemon ends, the end of its log's last line, which wakes it, with no
#     deadline (`Writers.stop`).
#   Session/WorldCode/Inventory: an info reply, as its asker waits (`Client.Waiting`), then, past
#     its caller's deadline, reads of what waits, at most the reply's cap and a frame more; and a
#     listing's, all of them in one poll until one brings something or a daemon that told nothing
#     is due to be asked again, askAgainMs after (`queryInfos`), for at most listingMs (2 s) all of
#     them together, a summary's summaryMs (10 s), an export's exportMs (10 s) and an attached title's
#     sample titleSampleMs (1 s), and past it reads of what waits, as one conversation's.
#   Session/WorldCode/Takeover: an older daemon's stop, every 10 ms for at most the hang bound
#     (`Os.hangMs`, 10 s), and its end once it is killed, as `Pidfd.endsBy` waits, as long.
#   Session/WorldCode/Migrate: the names lock of the place where an older linger kept its
#     sessions, which a rename of that linger holds, every 10 ms for at most lockWaitMs (10 s).
#   Session/WorldCode/Names: the names lock another rename holds, every 10 ms for at most
#     lockWaitMs (10 s).
#   Session/WorldCode/Paths: a daemon's daemon lock, which a probe holds only for its one
#     attempt, every 10 ms for at most the hang bound (`Os.hangMs`, 10 s); the locks of a name
#     another process holds while no daemon holds it, as an offline reader holds them while it
#     reads, every 10 ms until the deadline of the read that waits for them: heldNameMs (45 s)
#     from its start for a command's, and the deadline a listing shares with the daemons it asks
#     for a listing's and a summary's.
timers="$(code_grep '(IO[.]sleep [^[:space:]]|(←|<[|]) poll [^[:space:]]|^[[:space:]]+poll (#|fds )|Os[.]Shell[.]poll [^[:space:]]|(^|[[:space:].])nap [^[:space:]]|(^|[[:space:].])pause ([0-9]|[[:alpha:]_][[:alnum:]_]*$))' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
    'packages/*.lean' ':!packages/*/Suites/*' ':!packages/*/Proofs/*' ':!packages/*/Tests/*' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_timers='Linger/App/WorldCode/Api.lean: unless ← nap deadline 10 do
Linger/App/WorldCode/Api.lean: unless ← nap deadline 10 do
Linger/App/WorldCode/Api.lean: unless ← nap (deadline + takenWaitMs) 10 do
Linger/App/WorldCode/Api.lean: unless ← nap deadline 10 do
Linger/App/WorldCode/Api.lean: unless ← nap deadline 5 do
Linger/App/WorldCode/Api.lean: unless ← nap deadline 10 do
Linger/App/WorldCode/Api.lean: if ← nap deadline 10 then
Linger/App/WorldCode/Api.lean: discard <| nap deadline 20
Linger/App/WorldCode/Api.lean: discard <| nap deadline 20
Linger/App/WorldCode/Api.lean: discard <| nap (first + Linger.App.client.heldNameMs) 20
Linger/App/WorldCode/Api.lean: discard <| nap (deadline.elim next (min next)) Daemon.waitAgainMs
Linger/App/WorldCode/Api.lean: discard <| nap ((← monotonicMs) + Daemon.waitAgainMs) Daemon.waitAgainMs
Linger/App/WorldCode/Api.lean: pause 20
Linger/App/WorldCode/Remote.lean: let revents ← poll #[fd] #[POLLIN] 0
Linger/App/WorldCode/Remote.lean: poll #[if conversing then ours else closedFd, awaits, line] #[POLLIN, POLLIN, typed] (-1)
Linger/App/WorldCode/Remote.lean: unless ← nap letGo 20 do
Linger/App/WorldCode/Remote.lean: unless ← nap deadline 20 do
Linger/App/WorldCode/Serve.lean: let revents ← poll #[w.woken] #[POLLIN] 0
Linger/App/WorldCode/Serve.lean: if ← nap next sampleMs then
Linger/App/WorldCode/Serve.lean: let revents ← poll fds (fds.map fun _ => POLLIN) (Int32.ofNat (deadline - now))
Linger/App/WorldCode/Serve.lean: let revents ← poll #[fd] #[POLLIN] 0
Linger/App/WorldCode/Serve.lean: let revents ← poll #[stdoutFd] #[POLLOUT] 200
Linger/App/WorldCode/Serve.lean: discard <| poll #[quit.woken] #[POLLIN] Linger.Session.Shell.Client.replySilenceMs
Linger/App/WorldCode/Serve.lean: let _ ← poll fds (fds.map fun _ => POLLIN) (-1)
Linger/App/WorldCode/Serve.lean: let revents ← poll #[stop.woken] #[POLLIN] (Int32.ofNat left)
Linger/App/WorldCode/Serve.lean: let revents ← poll fds (if now.opened then #[POLLIN, 0, POLLIN] else #[POLLIN, 0]) (-1)
Linger/Import/WorldCode.lean: unless ← Os.Shell.nap deadline 10 do
Linger/Selector/WorldCode.lean: let ready ← poll fds events 50
Linger/Session/CoreSpec.lean: def nap (P : Process) : Option Nat → Nat
Linger/Session/CoreSpec.lean: (∀ c : Call, P.awaits c = awaitsOf c) ∧ P.restartAfter = Failures.nap P
Linger/Session/WorldCode/Client.lean: let revs ← poll fds events (left.getD (-1))
Linger/Session/WorldCode/Client.lean: let gone ← poll w.left.toArray (w.left.toArray.map fun _ => POLLIN) (Int32.ofNat left)
Linger/Session/WorldCode/Client.lean: let revs ← poll #[stdinFd, line] #[POLLIN, POLLIN] (-1)
Linger/Session/WorldCode/Client.lean: let revs ← poll (fds.push ours) (evts.push events) timeout
Linger/Session/WorldCode/Client.lean: done ← poll fds evts 0
Linger/Session/WorldCode/Client.lean: found ← poll (fds.map (·.1)) (fds.map (·.2)) (Int32.ofNat (min wait 0x7FFFFFFF))
Linger/Session/WorldCode/Client.lean: let ready ← poll fds events 200
Linger/Session/WorldCode/Client.lean: let ready ← poll #[fd] #[POLLIN] 100
Linger/Session/WorldCode/Client.lean: let found ← poll #[t.fd] #[POLLOUT] (Int32.ofNat (min wait 0x7FFFFFFF))
Linger/Session/WorldCode/Client.lean: unless ← nap late askAgainMs do
Linger/Session/WorldCode/Daemon.lean: nap deadline 10
Linger/Session/WorldCode/Daemon/Hold.lean: let napped := Linger.Session.Failures.nap P (r.streak.map (·.napped))
Linger/Session/WorldCode/Daemon/Hold.lean: discard <| nap due (due - (← monotonicMs))
Linger/Session/WorldCode/Daemon/Hold.lean: else some (Linger.Session.Failures.nap Linger.Session.process h.napped)
Linger/Session/WorldCode/Daemon/Hold.lean: revs ← poll fds evts (P.pollTimeout now deadlines)
Linger/Session/WorldCode/Daemon/Hold.lean: discard <| nap due (due - now)
Linger/Session/WorldCode/Daemon/Loop.lean: revs ← poll fds evts (P.pollTimeout now deadlines)
Linger/Session/WorldCode/Daemon/Writers.lean: unless ← nap deadline step do
Linger/Session/WorldCode/Daemon/Writers.lean: discard <| poll #[← bell] #[POLLIN] (Int32.ofNat (deadline - now))
Linger/Session/WorldCode/Daemon/Writers.lean: unless ← nap deadline 10 do
Linger/Session/WorldCode/Inventory.lean: let revs ← poll fds (fds.map fun _ => POLLIN) (Int32.ofNat (min 0x7FFFFFFF left))
Linger/Session/WorldCode/Migrate.lean: unless ← Os.Shell.nap deadline 10 do
Linger/Session/WorldCode/Names.lean: unless ← Os.Shell.nap deadline 10 do
Linger/Session/WorldCode/Paths.lean: acquire path (Os.Shell.nap deadline 10) listed
Linger/Session/WorldCode/Paths.lean: Os.Shell.nap deadline 10
Linger/Session/WorldCode/Takeover.lean: unless ← nap deadline 10 do
packages/os/Os/WorldCode.lean: let _ ← poll #[fd] #[POLLOUT] (-1)
packages/os/Os/WorldCode.lean: let ready ← poll #[3] #[POLLIN] (Int32.ofNat (min 0x7FFFFFFF (deadline - now)))
packages/os/Os/WorldCode.lean: def nap (deadline step : Nat) : IO Bool := do
packages/os/Os/WorldCode.lean: IO.sleep ms.toUInt32
packages/os/Os/WorldCode.lean: unless ← nap deadline 10 do
packages/os/Os/WorldCode.lean: def pause (ms : Nat) : IO Unit := IO.sleep ms.toUInt32
packages/os/Os/WorldCode.lean: unless ← nap deadline 5 do
packages/os/Os/WorldCode.lean: unless ← nap reaped 5 do
packages/os/Os/WorldCode.lean: unless ← nap deadline 5 do
packages/os/Os/WorldCode.lean: return (← poll #[p.fd] #[POLLIN] 0).any (· &&& POLLIN != 0)
packages/os/Os/WorldCode.lean: unless ← nap deadline 10 do
packages/os/Os/WorldCode.lean: pause 10
packages/os/Os/WorldCode/Command.lean: Os.Shell.pause step
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline 10 do
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline 5 do
packages/os/Os/WorldCode/Command.lean: let revents ← Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (Int32.ofNat slice)
packages/os/Os/WorldCode/Command.lean: discard <| t.input.use fun fd => Os.Shell.poll #[fd] #[Os.Shell.POLLOUT] (Int32.ofNat slice)
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline 10 do
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline step do'
[ "$timers" = "$expected_timers" ] \
  || fail "the program's timers changed; name each here with its bound, or wait on an event instead:
$timers"
