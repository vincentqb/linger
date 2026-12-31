dl_hang="$(sed -n 's/^def hangMs : Nat := \([0-9][0-9]*\)$/\1/p' packages/os/Os/CoreSpec.lean)"
[ -n "$dl_hang" ] || fail "packages/os/Os/CoreSpec.lean must define the hang bound as \`def hangMs : Nat := N\`"
dl_patient="$(sed -n '/^def Patient /,/^$/p' Linger/App/CoreSpec.lean \
  | grep -oE 'Os[.]hangMs ≤ [A-Z][.][[:alnum:]]*|[A-Z][.][[:alnum:]]*Ms = ' \
  | sed -E 's/^Os[.]hangMs ≤ //; s/ = $//; s/^.*[.]//' | sort -u)"
[ -n "$dl_patient" ] || fail "Linger/App/CoreSpec.lean's \`Patient\` holds no field to the hang bound or to a wait linger states"
dl_windows='listingMs listedMs titleSampleMs remoteQueryTimeoutMs lookMs'
dl_cadences='sampleMs askAgainMs waitAgainMs acceptRetryMs napMs napCapMs reapWaitMs knockMs sliceMs
  quietMs busyMs'
dl_notices='lateMs tellMs'
dl_keys='escapeMs'
dl_cleanups='endGraceMs reapMs'
dl_holds='sweepMs'
dl_programs='heldMs'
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
  for dl_listed in $dl_windows $dl_cadences $dl_notices $dl_keys $dl_cleanups $dl_holds $dl_programs; do
    [ "$dl_name" = "$dl_listed" ] && dl_ok=1
  done
  [ -n "$dl_ok" ] || fail "${dl_line%%:*}: $dl_name := $dl_rhs is shorter than the hang bound, or is no field \`patient\` holds to it; a verdict waits the hang bound, \`Os.hangMs\`, and a sample window, a cadence, a notice, a key's wait, a cleanup's grace, a holder's share or a program's wait joins the list in scripts/gates/deadlines.sh"
done
for dl_listed in $dl_windows $dl_cadences $dl_notices $dl_keys $dl_cleanups $dl_holds $dl_programs; do
  printf '%s\n' "$dl_defs" \
    | grep -Eq "(def|abbrev) ([[:alnum:]_]+[.])*$dl_listed : |^[^:]+:[0-9]+:[[:space:]]+$dl_listed : " \
    || fail "scripts/gates/deadlines.sh lists $dl_listed, which the program no longer defines"
done
dl_sites="$(code_grep '(monotonicMs[)]|[^[:alnum:]_.]now) [+] (if [^[:space:]]+ then )?[0-9]|[[:alnum:]]Ms := min [0-9]|- [[:alnum:]_.]+ ≥ [0-9]|[.]stop [[:alnum:]_]+ [0-9]|(^|[^[:alnum:]_.])within [0-9]|← poll .* [1-9][0-9]*[)]*$|min [0-9]+ [(]deadline - now[)]|let [[:alnum:]_]*Ms( : [[:alnum:]]+)? := [0-9]' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
    'packages/*.lean' ':!packages/*/Suites/*' ':!packages/*/Proofs/*' ':!packages/*/Tests/*' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' ':!packages/*/Challenge.lean' \
    ':!packages/*/Solution.lean' ':!packages/*/Theorems/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_sites='Linger/App/WorldCode/Serve.lean: let revents ← poll #[stdoutFd] #[POLLOUT] 200
Linger/Selector/WorldCode.lean: let ready ← poll fds events 50
Linger/Selector/WorldCode.lean: nextListing := (← monotonicMs) + 1000
Linger/Selector/WorldCode.lean: Os.Shell.Command.stop pending 1000
Linger/Session/WorldCode/Client.lean: let ready ← poll #[fd] #[POLLIN] 100
Linger/Session/WorldCode/Client.lean: let due := (← monotonicMs) + 1000
Linger/Session/WorldCode/Client.lean: let roundMs := 200
Linger/Session/WorldCode/Client.lean: let ready ← poll #[stdinFd, room] #[POLLIN, events] 200
Linger/Session/WorldCode/Daemon.lean: unless ← within 1000 1 (return (← decided).isSome) do
Linger/Session/WorldCode/Daemon/Hold.lean: deadlines := (now + if h.ptyOpen then 1000 else h.reapWaitMs) :: deadlines
Linger/Session/WorldCode/Daemon/Hold.lean: h := { h with reapWaitMs := min 1000 (2 * h.reapWaitMs) }
Linger/Session/WorldCode/Daemon/Loop.lean: unless ← within 1000 10 (IO.hasFinished task) do
packages/os/Os/WorldCode.lean: let reaped := (← monotonicMs) + 1000'
[ "$dl_sites" = "$expected_sites" ] \
  || fail "the waits the program spells as a number changed; a verdict waits the hang bound, \`Os.hangMs\`, and a cadence or cleanup after a verdict joins the list in scripts/gates/deadlines.sh:
$dl_sites"
