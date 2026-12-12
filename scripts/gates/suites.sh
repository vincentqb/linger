# Test-orchestrator safety. The pty suites isolate themselves by LINGER_DIR; an
# unscoped process-name kill reaches real sessions outside that directory. A skipped
# required regression is not a pass, and an executable Python snippet is still a
# second-language dependency even when embedded in a Lean string rather than tracked
# as a .py file. These are syntactic runtime ties, so the source gate is the oracle.
! code_grep '(^|[^[:alnum:]_])(pkill|killall)([^[:alnum:]_]|$)' 'scripts/verify.sh' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a test orchestrator kills by process name — suites may terminate only processes they created"
# A process-GROUP selector is the same hazard wearing a pid. POSIX reads `kill 0` as
# "every process in my group" and `kill -N` as group N, so one of these in a test
# script signals the harness, the agent running it, and whatever shell shares that
# group — which is exactly what happened on 2026-09-15, from `kill 0 15` inside
# `lingertest`. Scoped to the shell and the shim, because that is where nothing else
# stops it: from Lean every process binding takes the proof `Os.Shell.checkPid`
# returns, which it gives for no 0 and no value that casts to a negative `pid_t` (a type,
# not a grep), and `Linger/Os/Suites/Shim.lean`'s `kill 0 15` is that mechanism's
# regression test, so including Lean here would flag the assertion instead of the hazard.
# `kill -0 $pid` (the
# liveness probe) is a signal flag, not a target, and is deliberately not matched.
! code_grep 'kill([[:space:]]+-[A-Za-z0-9]+)*[[:space:]]+(--[[:space:]]+)?(0|-[0-9]+)([^0-9]|$)' \
    'scripts/*.sh' 'packages/os/c/shim.c' 'recipes/*' \
  || fail "a signal targets process group 0 or a negative pid — name the pid the suite created"
! code_grep '["]python([0-9.]*)' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a suite executes embedded Python — use the suites binary as the child probe"
! code_grep 'IO[.]println[[:space:]]+"PASS[[:space:]].*skip' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a suite counts a skipped required check as PASS"
! code_grep 'expect[[:space:]]+[(]?true[)]?([[:space:]]|$)' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a suite asserts a constant true; a skipped check is not a PASS"
# A suite's checks share its process's environment, which every process a check spawns without
# an environment of its own inherits, and a suite runs checks beside one another (`together`,
# `parallel`), so that a change of the environment reaches the checks beside the one that made
# it: two of interop's probes, which changed it, read each other's checkpoints on a run whose
# timing let them meet. The suites change it only through `Verify.Harness.withVariables`, which
# throws while checks run at once, so that a check that changes it runs alone, and each hit is
# compared by content with the two lines of that definition that write it.
env_got="$(code_grep '(setEnvVar|unsetEnvVar|setenv|unsetenv|putenv)' 'Verify/*' 'Linger/*/Suites/*' \
  | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /')"
env_want="$(printf '%s\n' \
  'Verify/Harness.lean: | some value => Std.Async.System.setEnvVar key value' \
  'Verify/Harness.lean: | none => Std.Async.System.unsetEnvVar key')"
[ "$env_got" = "$env_want" ] || {
  printf '  environment writes:\n%s\n' "$(printf '%s\n' "$env_got" | sed 's/^/    /')" >&2
  printf '  want exactly the two of Verify.Harness.withVariables:\n%s\n' \
    "$(printf '%s\n' "$env_want" | sed 's/^/    /')" >&2
  fail "a suite changes its process's environment other than through Verify.Harness.withVariables, which throws while checks run at once"; }
# Temporary paths follow two rules, each implemented once per language. Scratch without
# sockets goes under `${TMPDIR:-/tmp}`: that expansion in shell, `Verify.Harness.tempRoot`,
# `IO.FS.withTempDir` or `IO.FS.createTempDir` in Lean. A directory that will hold a Unix
# socket goes under `/tmp` whatever TMPDIR says, through `Verify.Harness.socketRoot` or
# `socket_root` in scripts/verify.sh: macOS caps a socket path at 104 bytes, and its TMPDIR
# alone takes about 49. So the test orchestration spells a temporary root only in those
# three definitions and in the expansion. Linger/Session/Suites/Paths.lean and Linger/Display/Suites/Overview.lean are exempt:
# they assert the product's documented defaults (Linger/Session/WorldCode/Paths.lean). The match
# also covers `/private/tmp`, `/var/tmp` and `/private/var/tmp`, and only where a path
# starts, not a component such as `$dir/tmp`. Each hit is read again with every expansion
# blanked out, because an ERE cannot exclude one context.
tmp_re='(^|[^[:alnum:]_.~)}])(/private(/var)?|/var)?[/]tmp([^[:alnum:]_]|$)'
tmp_hits="$(code_grep "$tmp_re" 'scripts/*.sh' .github/workflows/ci.yml Verify/Main.lean 'Verify/*.lean' 'Linger/*/Suites/*.lean' \
  | sed 's/[$][{]TMPDIR:-[/]tmp[}]/TMPDIR/g' | CG_RE="$tmp_re" awk "$CODE_AWK" \
  | sed 's/^[^:]*:[0-9]*://' | awk -F: '$1 != "Linger/Session/Suites/Paths.lean" && $1 != "Linger/Display/Suites/Overview.lean"')"
# The helpers are compared by content, with the root itself spelled `[/]tmp`, so these
# lines cannot match the gate that reads them.
tmp_got="$(printf '%s\n' "$tmp_hits" | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /; s#[/]tmp#[/]tmp#g')"
tmp_want="$(printf '%s\n' \
  'Verify/Harness.lean: return System.FilePath.mk (((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "[/]tmp")' \
  'Verify/Harness.lean: def socketRoot : System.FilePath := "[/]tmp"' \
  'scripts/verify.sh: socket_root=[/]tmp')"
[ "$tmp_got" = "$tmp_want" ] || {
  printf '  temporary roots other than the TMPDIR expansion:\n%s\n' \
    "$(printf '%s\n' "$tmp_hits" | sed 's/^/    /')" >&2
  printf '  want exactly the helpers:\n%s\n' "$(printf '%s\n' "$tmp_want" | sed 's/^/    /')" >&2
  fail "a hard-coded temporary root: put scratch under TMPDIR (the shell expansion, or Verify.Harness.tempRoot) and a socket directory under Verify.Harness.socketRoot or scripts/verify.sh's socket_root"; }
# A socket directory moved under the expansion or `tempRoot` passes that check, and fails
# only where TMPDIR is long, as on macOS, which CI does not run on every push. So each
# socket directory the suites and the verifier create is tied to its helper: every
# suite's state directory (`Env.make`), Interop's fixture root and the sentinel session's.
code_grep '^[[:space:]]+[|] none => [(]socketRoot / s!"linger-[{]slug[}]-[{]pid[}]"[)][.]toString$' \
  Verify/Harness.lean >/dev/null || fail "Env.make no longer roots each suite's state directory at Verify.Harness.socketRoot"
code_grep 'args := #[[]"-d", [(]socketRoot / s!"linger-i-[{]← Os[.]Shell[.]getpid[}]-XXXXXX"[)][.]toString[]]' \
  Linger/Import/Suites/Interop.lean >/dev/null || fail "Linger.Import.Suites.Interop no longer creates its fixture root under Verify.Harness.socketRoot"
code_grep '^sentinel_dir="[$]socket_root/linger-verify-sentinel-[$][$]"$' scripts/verify.sh >/dev/null \
  || fail "the verifier's sentinel directory is no longer under scripts/verify.sh's socket_root"
# `lean_lib Verify` has no glob (Verify/Coverage.lean reads the built program), so
# `./lake build suites` is the only build of the suites suites, under Verify/ and each component's
# Suites/, and it builds only the import closure of Verify/Main.lean, the suites root: a module
# outside it is never built, and none of its suites can run. Walk that closure forwards
# over the import lines; each suite module but Coverage, lingertest's root, the shim smoke
# test, and the checks' runner, the root of `./lake build checks`, must be in it.
suite_unreached="$(module_imports Verify/Main.lean 'Verify/*' 'Linger/*/Suites/*' \
| awk -F: -v files="$(git ls-files 'Verify/*.lean' 'Linger/*/Suites/*.lean' | tr '\n' ' ')" "$IMPORT_AWK"'
  { mod = import_mod($3); gsub(/[.]/, "/", mod)
    n++; src[n] = $1; dst[n] = mod ".lean" }
  END {
    q[1] = "Verify/Main.lean"; reached[q[1]] = 1; qn = 1
    for (qi = 1; qi <= qn; qi++)
      for (i = 1; i <= n; i++)
        if (src[i] == q[qi] && !(dst[i] in reached)) {
          reached[dst[i]] = 1; qn++; q[qn] = dst[i] }
    k = split(files, F, " ")
    for (j = 1; j <= k; j++)
      if (F[j] != "Verify/Coverage.lean" && F[j] != "Linger/Os/Suites/Shim.lean" &&
          F[j] != "Verify/Checks.lean" && !(F[j] in reached)) printf "%s ", F[j] }')"
[ -z "$suite_unreached" ] \
  || fail "outside the import closure of Verify/Main.lean, so './lake build suites' never elaborates them: ${suite_unreached% }"
# Every registered suite but the opt-in remote-live and perf runs in the verifier: Verify.Main.suites
# names exactly the suites that scripts/verify.sh passes to `suites --suites`, read from those
# commands with their continuation lines joined, each as `<suite>:<checks>` or
# `<suite>:<checks>:<skips>`.
registered="$(awk '/^def suites :/ { on = 1 } on { sub(/--.*/, ""); print } on && /[]][[:space:]]*$/ { exit }' Verify/Main.lean \
  | grep -oE '[(]"[^"]+"' | tr -d '("' | grep -vxE 'remote-live|perf' | sort)"
verified="$(awk '
  { cmd = cmd $0 }
  /\\$/ { sub(/\\$/, " ", cmd); next }
  cmd ~ /^[.]\/[.]lake\/build\/bin\/suites --suites[[:space:]]/ {
    sub(/^[.]\/[.]lake\/build\/bin\/suites --suites[[:space:]]+/, "", cmd)
    sub(/[[:space:]]*[|][|].*/, "", cmd)
    n = split(cmd, w, " ")
    for (k = 1; k <= n; k++) { name = w[k]; sub(/:.*$/, "", name); print name } }
  { cmd = "" }' scripts/verify.sh | sort)"
[ -n "$registered" ] && [ "$registered" = "$verified" ] \
  || fail "Verify.Main.suites less remote-live ($(printf '%s' "$registered" | tr '\n' ' ')) differs from the suites scripts/verify.sh runs ($(printf '%s' "$verified" | tr '\n' ' '))"
