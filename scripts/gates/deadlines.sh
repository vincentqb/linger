# The program's deadlines, each with what it decides. Deadlines are for tools that hang, never for
# load: load changes latency, never a verdict, so a wait after which linger decides that something
# failed, hung or is not there lasts no less than the hang bound (`Os.hangMs`, 10 s). Each
# duration the program defines, a definition or a field whose name ends in `Ms`, on one line, is
# one of these: the hang bound itself, or a number of milliseconds no smaller; the pure code's
# definition of a field the headline `patient` holds to the hang bound or to the wait linger states
# (`App.Patient`), or a value taken from such a field; a sample window, after which what has not
# answered shows as `?`, a provisional view the next one replaces, never a verdict: a listing's,
# listingMs (2 s), an attached title's, titleSampleMs (1 s), a remote listing's,
# remoteQueryTimeoutMs (3 s), and a daemon's look at its program's foreground, lookMs (100 ms),
# after which its answer tells what a look that failed tells and the next answer looks again; a
# cadence, which says only how often linger looks and decides nothing: serve's sampler's next
# listing, sampleMs (1 s), a daemon's next try at a connection it could not accept, acceptRetryMs
# (1 s), its look whether a write ended, saveCheckMs (50 ms), and, while a name waits for its last
# writes and they are not late, releaseCheckMs (10 ms), its next round after a poll round that
# failed, napMs (100 ms, doubling up to napCapMs, a second), and as long its next try at a writer's
# thread that could not start (`Process.restartAfter`), its look for the end of a program whose
# terminal closed, reapWaitMs (10 ms, doubling up to a second), and a talk's look again at its
# deadline and at its end's close as it reads or writes a host's `serve`, sliceMs (200 ms); a
# notice, which says that something is late and decides nothing: a save's and a held name's,
# lateMs (5 s); a key's wait, the chooser's for the rest of a key's sequence, escapeMs (150 ms), as
# readline and fzf wait, which `Input.Seq.waits` says only whether a sequence takes; a fence's
# wait, the one a clock ends: how long an upgrade holds its session still for the daemon's own
# writes, stillMs (5 s), after which it refuses the upgrade and serves on, deciding nothing of the
# writes, each of which runs on, while every other fence waits for the last of them
# (`last_write_decides`); a cleanup's grace after a
# verdict, a transport's endGraceMs (1 s), which linger gives a transport it ended, its answer
# overdue, to put its terminal back after SIGTERM before SIGKILL, and which decides nothing of the
# verdict; a holder's share of a lock, a sweep's of the names lock, sweepMs (5 s, half of what a
# rename waits for it, lockWaitMs), after which the sweep starts no write, so that a rename that
# began to wait as the sweep took the lock has half its wait left, and tells the writes it did not
# start, which the next listing makes, deciding nothing of them; or a bound, which linger never
# waits as such: what the waits on a kill's path add up to, `Kill.stopPathMs` (40 s), which
# `kill_told_within` holds them to, read by name alone, since its sum of them spans lines.
dl_hang="$(sed -n 's/^def hangMs : Nat := \([0-9][0-9]*\)$/\1/p' packages/os/Os/CoreSpec.lean)"
[ -n "$dl_hang" ] || fail "packages/os/Os/CoreSpec.lean must define the hang bound as \`def hangMs : Nat := N\`"
dl_patient="$(sed -n '/^def Patient /,/^$/p' Linger/App/CoreSpec.lean \
  | grep -oE 'Os[.]hangMs ≤ [A-Z][.][[:alnum:]]*|[A-Z][.][[:alnum:]]*Ms = ' \
  | sed -E 's/^Os[.]hangMs ≤ //; s/ = $//; s/^.*[.]//' | sort -u)"
[ -n "$dl_patient" ] || fail "Linger/App/CoreSpec.lean's \`Patient\` holds no field to the hang bound or to a wait linger states"
dl_windows='listingMs titleSampleMs remoteQueryTimeoutMs lookMs'
dl_cadences='sampleMs acceptRetryMs saveCheckMs releaseCheckMs napMs napCapMs reapWaitMs sliceMs'
dl_notices='lateMs'
dl_keys='escapeMs'
dl_fences='stillMs'
dl_cleanups='endGraceMs'
dl_holds='sweepMs'
dl_bounds='stopPathMs'
dl_defs="$(code_grep '^[[:space:]]*((private|protected) )?(def|abbrev) [[:alnum:]_.]*Ms : [[:alnum:]]+ :=|^[[:space:]]+[[:lower:]][[:alnum:]]*Ms : (Nat|Int32) :=' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
    'packages/*.lean' ':!packages/*/Suites/*' ':!packages/*/Proofs/*' ':!packages/*/Tests/*' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' ':!packages/*/Challenge.lean' \
    ':!packages/*/Solution.lean' ':!packages/*/Theorems/*')" || true
printf '%s\n' "$dl_defs" | while IFS= read -r dl_line; do
  [ -n "$dl_line" ] || continue
  dl_code="${dl_line#*:}"; dl_code="${dl_code#*:}"
  dl_name="$(printf '%s\n' "$dl_code" \
    | sed -E 's/^[[:space:]]*((private|protected) )?((def|abbrev) )?([[:alnum:]_.]*Ms) : .*$/\5/')"
  dl_name="${dl_name##*.}"
  dl_bound=''
  for dl_listed in $dl_bounds; do
    [ "$dl_name" = "$dl_listed" ] && dl_bound=1
  done
  [ -n "$dl_bound" ] && continue
  dl_rhs="$(printf '%s\n' "$dl_code" | sed -E 's/^[^=]*:=[[:space:]]*//; s/[[:space:]]+$//')"
  [ -n "$dl_rhs" ] || fail "${dl_line%%:*}: $dl_name spans lines; define a duration on one line, which this gate reads"
  dl_ok=''
  [ "$dl_rhs" = 'Os.hangMs' ] && dl_ok=1
  case "$dl_rhs" in
    *[!0-9]*) ;;
    *) [ "$dl_rhs" -ge "$dl_hang" ] && dl_ok=1 ;;
  esac
  for dl_field in $dl_patient; do
    case "${dl_line%%:*}" in
      */CoreCode.lean | */CoreCode/*) [ "$dl_name" = "$dl_field" ] && dl_ok=1 ;;
    esac
    printf '%s\n' "$dl_rhs" | grep -Eq "^(Int32[.]ofNat )?[[:alnum:]_.]+[.]$dl_field\$" && dl_ok=1
  done
  for dl_listed in $dl_windows $dl_cadences $dl_notices $dl_keys $dl_fences $dl_cleanups $dl_holds; do
    [ "$dl_name" = "$dl_listed" ] && dl_ok=1
  done
  [ -n "$dl_ok" ] || fail "${dl_line%%:*}: $dl_name := $dl_rhs is shorter than the hang bound, or is no field \`patient\` holds to it; a verdict waits the hang bound, \`Os.hangMs\`, and a sample window, a cadence, a notice, a key's wait, a fence's wait, a cleanup's grace or a holder's share joins the list in scripts/gates/deadlines.sh with its reason"
done
for dl_listed in $dl_windows $dl_cadences $dl_notices $dl_keys $dl_fences $dl_cleanups $dl_holds $dl_bounds; do
  printf '%s\n' "$dl_defs" \
    | grep -Eq "(def|abbrev) ([[:alnum:]_]+[.])*$dl_listed : |^[^:]+:[0-9]+:[[:space:]]+$dl_listed : " \
    || fail "scripts/gates/deadlines.sh lists $dl_listed, which the program no longer defines"
done
# Each wait the program's code spells as a number, with its reason: `wait`'s next look at a name a
# daemon of another runtime directory holds, which holds it while its session runs there, once a
# second, a cadence; the picker's poll, every 50 ms, a cadence; its listing each second, a cadence;
# the stop of a listing command it no longer wants, a second after SIGTERM, cleanup after a
# verdict; serve's writer's look whether its output has room for a piece of a line, every 200 ms,
# a cadence, since the silence after which it gives up is `Client.replySilenceMs`, the hang bound;
# an attach's and a saved view's polls for a resize, every 200 ms, and an attach's title
# sample once a second, cadences; an attach's look, once its hold filled and it leaves, for more of
# what its terminal holds, 100 ms after the last, a window that decides only how much of what the
# person typed the attach reads before the shell that ran it reads the rest; the daemon's notices
# that a start's first writes, or those of a loop an error ended, wait on the disk, after a second,
# which decide nothing, since it then waits for their end; its look for the end of a program whose
# terminal is open, once a second, and the doubling of reapWaitMs up to a second, cadences; an info
# reply's read, one conversation's or a listing's, all in one poll, each a poll of at most 100 ms
# toward the deadline it waits for, cadences; and the reap of a tool killed once its patience ran
# out, for at most a second, cleanup after the verdict.
dl_sites="$(code_grep '(monotonicMs[)]|[^[:alnum:]_.]now) [+] (if [^[:space:]]+ then )?[0-9]|[[:alnum:]]Ms := min [0-9]|- [[:alnum:]_.]+ ≥ [0-9]|[.]stop [[:alnum:]_]+ [0-9]|(^|[^[:alnum:]_.])within [0-9]|← poll .* [1-9][0-9]*$|min [0-9]+ [(]deadline - now[)]|let [[:alnum:]_]*Ms( : [[:alnum:]]+)? := [0-9]' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
    'packages/*.lean' ':!packages/*/Suites/*' ':!packages/*/Proofs/*' ':!packages/*/Tests/*' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' ':!packages/*/Challenge.lean' \
    ':!packages/*/Solution.lean' ':!packages/*/Theorems/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_sites='Linger/App/WorldCode/Api.lean: let next := (← monotonicMs) + 1000
Linger/App/WorldCode/Serve.lean: let revents ← poll #[stdoutFd] #[POLLOUT] 200
Linger/Selector/WorldCode.lean: let ready ← poll fds events 50
Linger/Selector/WorldCode.lean: nextListing := (← monotonicMs) + 1000
Linger/Selector/WorldCode.lean: Os.Shell.Command.stop pending 1000
Linger/Session/WorldCode/Client.lean: let ready ← poll fds events 200
Linger/Session/WorldCode/Client.lean: let ready ← poll #[stdinFd] #[POLLIN] 100
Linger/Session/WorldCode/Client.lean: nextSummary := (← monotonicMs) + 1000
Linger/Session/WorldCode/Client.lean: let revs ← poll #[stdinFd, fd] #[reads, writes] 200
Linger/Session/WorldCode/Daemon.lean: unless ← within 1000 1 (return (← decided).isSome) do
Linger/Session/WorldCode/Daemon/Loop.lean: unless ← within 1000 10 (IO.hasFinished task) do
Linger/Session/WorldCode/Daemon/Loop.lean: deadlines := (now + if rt.ptyOpen then 1000 else rt.reapWaitMs) :: deadlines
Linger/Session/WorldCode/Daemon/Loop.lean: rt := { rt with reapWaitMs := min 1000 (2 * rt.reapWaitMs) }
Linger/Session/WorldCode/Inventory.lean: let revs ← poll #[fd] #[POLLIN] (Int32.ofNat (min 100 (deadline - now)))
Linger/Session/WorldCode/Inventory.lean: let revs ← poll fds (fds.map fun _ => POLLIN) (Int32.ofNat (min 100 (deadline - now)))
packages/os/Os/WorldCode.lean: let reaped := (← monotonicMs) + 1000'
[ "$dl_sites" = "$expected_sites" ] \
  || fail "the waits the program spells as a number changed; a verdict waits the hang bound, \`Os.hangMs\`, and a cadence or cleanup after a verdict joins the list in scripts/gates/deadlines.sh with its reason:
$dl_sites"
