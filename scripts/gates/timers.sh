SUITE_SLEEP_CAP=19
es_n="$(code_count 'IO[.]sleep([^[:alnum:]_]|$)' 'Verify/*' 'Linger/*/Suites/*' \
  ':!Linger/Os/Suites/Shim.lean')"
[ "$es_n" -le "$SUITE_SLEEP_CAP" ] \
  || fail "suite fixed sleeps grew to $es_n (cap $SUITE_SLEEP_CAP); wait for the event with await"
SUITE_DRAIN_CAP=0
ed_n="$(code_count '(^|[^[:alnum:]_.])drain(Str)?[[:space:]]+[^[:space:]]+[[:space:]]+[0-9]' 'Verify/*' \
  'Linger/*/Suites/*' ':!Linger/Os/Suites/Shim.lean')"
[ "$ed_n" -le "$SUITE_DRAIN_CAP" ] \
  || fail "suite fixed drain windows grew to $ed_n (cap $SUITE_DRAIN_CAP); wait for a positive condition with awaitText"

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
Linger/App/WorldCode/Api.lean: if ← nap deadline 10 then
Linger/App/WorldCode/Api.lean: discard <| nap deadline 20
Linger/App/WorldCode/Api.lean: discard <| nap deadline 20
Linger/App/WorldCode/Api.lean: discard <| nap (first + Linger.App.client.heldNameMs) 20
Linger/App/WorldCode/Api.lean: discard <| nap (deadline.elim next (min next)) Daemon.waitAgainMs
Linger/App/WorldCode/Api.lean: discard <| nap ((← monotonicMs) + Daemon.waitAgainMs) Daemon.waitAgainMs
Linger/App/WorldCode/Api.lean: pause 20
Linger/App/WorldCode/Api.lean: unless holds && (← nap deadline 20) do
Linger/App/WorldCode/Remote.lean: let revents ← poll #[fd] #[POLLIN] 0
Linger/App/WorldCode/Remote.lean: poll #[if conversing then ours else closedFd, awaits, line] #[POLLIN, POLLIN, typed] (-1)
Linger/App/WorldCode/Remote.lean: unless ← nap letGo 20 do
Linger/App/WorldCode/Remote.lean: let revs ← poll #[keys] #[POLLIN] 0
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
Linger/Session/WorldCode/Client.lean: let ready ← poll #[fd] #[POLLIN] 100
Linger/Session/WorldCode/Client.lean: let found ← poll #[t.fd] #[POLLOUT] (Int32.ofNat (min wait 0x7FFFFFFF))
Linger/Session/WorldCode/Client.lean: unless ← nap late askAgainMs do
Linger/Session/WorldCode/Client.lean: let ready ← poll #[stdinFd, room] #[POLLIN, events] 200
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
Linger/Session/WorldCode/Names.lean: unless ← Os.Shell.nap deadline 10 do
Linger/Session/WorldCode/Paths.lean: acquire path (Os.Shell.nap deadline 10) false
Linger/Session/WorldCode/Paths.lean: Os.Shell.nap deadline 10
packages/os/Os/WorldCode.lean: let _ ← poll #[fd] #[POLLOUT] (-1)
packages/os/Os/WorldCode.lean: let ready ← poll #[3] #[POLLIN] (Int32.ofNat (min 0x7FFFFFFF (deadline - now)))
packages/os/Os/WorldCode.lean: def nap (deadline step : Nat) : IO Bool := do
packages/os/Os/WorldCode.lean: IO.sleep ms.toUInt32
packages/os/Os/WorldCode.lean: unless ← nap deadline 10 do
packages/os/Os/WorldCode.lean: def pause (ms : Nat) : IO Unit := IO.sleep ms.toUInt32
packages/os/Os/WorldCode.lean: unless ← nap deadline 5 do
packages/os/Os/WorldCode.lean: unless ← nap reaped 5 do
packages/os/Os/WorldCode.lean: unless ← nap deadline 5 do
packages/os/Os/WorldCode.lean: pause 10
packages/os/Os/WorldCode/Command.lean: Os.Shell.pause step
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline 10 do
packages/os/Os/WorldCode/Command.lean: Os.Shell.poll #[fd] #[Os.Shell.POLLIN] (if last then 0 else Int32.ofNat slice)
packages/os/Os/WorldCode/Command.lean: discard <| t.input.use fun fd => Os.Shell.poll #[fd] #[Os.Shell.POLLOUT] (Int32.ofNat slice)
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline 10 do
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline step do
packages/os/Os/WorldCode/Command.lean: unless ← Os.Shell.nap deadline 5 do'
[ "$timers" = "$expected_timers" ] \
  || fail "the program's timers changed; name each here with its bound, or wait on an event instead:
$timers"
