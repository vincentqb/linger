! code_grep '(^|[^[:alnum:]_])(pkill|killall)([^[:alnum:]_]|$)' 'scripts/verify.sh' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a test orchestrator kills by process name — suites may terminate only processes they created"
! code_grep 'kill([[:space:]]+-[A-Za-z0-9]+)*[[:space:]]+(--[[:space:]]+)?(0|-[0-9]+)([^0-9]|$)' \
    'scripts/*.sh' 'packages/os/c/shim.c' 'recipes/*' \
  || fail "a signal targets process group 0 or a negative pid — name the pid the suite created"
signals_re='(^|[^[:alnum:]_."-])(Os[.]Shell[.])?(kill|signalGroup)[[:space:]]+([(][^()]*[)]|[[:alnum:]_.]*[[:alnum:]_])[[:space:]]+([(][^()]*[)]|[[:alnum:]_.]*[[:alnum:]_])([[:space:]]*$|[)]|[[:space:]]+do$)|[[:alnum:]_][.]kill([[:space:]]*$|[)])|kill([[:space:]]+(-[[:alnum:]]+|-s[[:space:]]+[[:upper:]]+))*[[:space:]]+[^[:space:]$]*[$][^$]'
signals_got="$(code_grep "$signals_re" 'Verify/*.lean' 'Linger/*/Suites/*.lean' 'Linger/*/WorldCode/Checks.lean' \
    'packages/*/Os/WorldCode/Checks.lean' 'packages/*/Os/WorldCode/Checks/*.lean' \
  | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /; s/kill/k[i]ll/g')"
signals_want="$(printf '%s\n' \
  'Linger/Os/Suites/Shim.lean: check "k[i]ll rejects pid 0" (← throws (k[i]ll 0 15))' \
  'Linger/Os/Suites/Shim.lean: check "k[i]ll rejects out-of-range pid" (← throws (k[i]ll overflow 15))' \
  'Linger/Os/Suites/Shim.lean: discard <| signalGroup leader 9' \
  'Linger/Os/Suites/Shim.lean: discard <| signalGroup leader 9' \
  'Linger/Os/Suites/Shim.lean: k[i]ll (← getpid) sig' \
  'Linger/Session/Suites/Delivery.lean: k[i]ll (← getpid) 15' \
  'Linger/Session/Suites/Upgrade.lean: ("k[i]ll -9 \"$pid\"; n=0; " ++' \
  'Linger/Session/WorldCode/Checks.lean: "k[i]ll \"$1\"'\'' sh \"$child\"\n"' \
  'Linger/Session/WorldCode/Checks.lean: unless ← signalGroup pid first do' \
  'Linger/Session/WorldCode/Checks.lean: discard <| (signalGroup pid 9).toBaseIO' \
  'Linger/Target/Suites/Remote.lean: s!"    {parentIs "$$" "\"$PPID\""} && k[i]ll -s STOP \"$PPID\"\n" ++' \
  'Linger/Target/Suites/Remote.lean: s!"{parentIs "$$" "\"$PPID\""} && k[i]ll -s STOP \"$PPID\"\n"' \
  'Linger/Target/Suites/Remote.lean: s!"{parentIs "\"$PPID\"" "\"$2\""} && k[i]ll -s TERM \"$2\" && " ++' \
  'Verify/Harness.lean: discard <| signalGroup child.pid 9' \
  'packages/os/Os/WorldCode/Checks.lean: "k[i]ll \"$1\"'\'' sh \"$child\"\n"' \
  'packages/os/Os/WorldCode/Checks.lean: unless ← Os.Shell.signalGroup pid 15 do' \
  'packages/os/Os/WorldCode/Checks.lean: discard <| (Os.Shell.signalGroup pid 9).toBaseIO' \
  'packages/os/Os/WorldCode/Checks.lean: Os.Shell.k[i]ll (← Os.Shell.getpid) Os.Shell.sigk[i]ll' \
  'packages/os/Os/WorldCode/Checks/Guard.lean: discard <| (Os.Shell.signalGroup child.pid 9).toBaseIO')"
[ "$signals_got" = "$signals_want" ] || {
  printf '  lines that signal a process:\n%s\n' "$(printf '%s\n' "$signals_got" | sed 's/^/    /')" >&2
  fail "a check signals a process otherwise than through a pin (Os.Shell.withPin, Verify.Harness.Env.signalOwn) or as a child not yet reaped (Os.Shell.signalChild), and this gate has not read why its pid is still the process meant"; }
! code_grep '["]python([0-9.]*)' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a suite executes embedded Python — use the suites binary as the child probe"
! code_grep 'IO[.]println[[:space:]]+"PASS[[:space:]].*skip' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a suite counts a skipped required check as PASS"
! code_grep 'expect[[:space:]]+[(]?true[)]?([[:space:]]|$)' 'Verify/*' 'Linger/*/Suites/*' \
  || fail "a suite asserts a constant true; a skipped check is not a PASS"
env_got="$(code_grep '(setEnvVar|unsetEnvVar|setenv|unsetenv|putenv)' 'Verify/*' 'Linger/*/Suites/*' \
  | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /')"
env_want="$(printf '%s\n' \
  'Verify/Environment.lean: Std.Async.System.unsetEnvVar name' \
  'Verify/Environment.lean: Std.Async.System.setEnvVar key value' \
  'Verify/Harness.lean: | some value => Std.Async.System.setEnvVar key value' \
  'Verify/Harness.lean: | none => Std.Async.System.unsetEnvVar key')"
[ "$env_got" = "$env_want" ] || {
  printf '  environment writes:\n%s\n' "$(printf '%s\n' "$env_got" | sed 's/^/    /')" >&2
  printf '  want exactly the two of Verify.Harness.onAllowlist and the two of Verify.Harness.withVariables:\n%s\n' \
    "$(printf '%s\n' "$env_want" | sed 's/^/    /')" >&2
  fail "a suite changes its process's environment other than through Verify.Harness.onAllowlist, before any task, or Verify.Harness.withVariables, which throws while checks run at once"; }
held_re='(^|[^[:alnum:]_])(flock|chmod|fchmod|setAccessRights)([^[:alnum:]_]|$)'
held_got="$(code_grep "$held_re" 'Verify/*.lean' 'Linger/*/Suites/*.lean' \
  | awk '!/^Linger[/]Os[/]Suites[/]Shim[.]lean:/' | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /')"
held_want="$(printf '%s\n' \
  'Linger/App/Suites/Api.lean: chmod d 0o700' \
  'Linger/App/Suites/Table.lean: let got ← Os.Shell.flock 0o600 path' \
  'Linger/Session/Suites/Agent.lean: { cmd := "/bin/sh", args := #["-c", "chmod 000 . && exec \"$0\" start stc true", e.bin],' \
  'Linger/Session/Suites/Agent.lean: discard <| IO.Process.output { cmd := "chmod", args := #["755", locked] }' \
  'Linger/Session/Suites/Attach.lean: let urLocked ← IO.Process.output { cmd := "chmod", args := #["000", urFinal] }' \
  'Linger/Session/Suites/Delivery.lean: let got ← flock 0o600 path' \
  'Linger/Session/Suites/Delivery.lean: let got ← flock 0o600 lockPath' \
  'Linger/Session/Suites/Identity.lean: chmod d 0o700' \
  'Linger/Session/Suites/Paths.lean: Os.Shell.chmod path.toString mode' \
  'Linger/Session/Suites/Paths.lean: Os.Shell.chmod named.toString 0o700' \
  'Linger/Session/Suites/Sweep.lean: Os.Shell.chmod dir.toString 0o700' \
  'Linger/Session/Suites/Upgrade.lean: discard <| IO.Process.output { cmd := "chmod", args := #["+x", dst] }' \
  'Linger/Session/Suites/Upgrade.lean: let opens ← before e "opens" next "__work" s!"chmod 755 '\''{e.dir}'\''"' \
  'Linger/Session/Suites/Upgrade.lean: chmod e.dir 0o700' \
  'Verify/Ci.lean: Os.Shell.chmod input.toString 0o755' \
  'Verify/Ci.lean: Os.Shell.chmod input.toString 0o644' \
  'Verify/Environment.lean: let fd ← flock 0o600 (sentinelPath dir number)' \
  'Verify/Environment.lean: let fd ← flock 0o600 (sentinelPath dir number)' \
  'Verify/Environment.lean: chmod (root / "run").toString 0o700' \
  'Verify/Harness.lean: def holdLock (mode : UInt32) (path : String) : IO Int64 := flock mode path' \
  'Verify/Harness.lean: chmod path.toString mode' \
  'Verify/Harness.lean: chmod dir 0o700' \
  'Verify/Hygiene.lean: Os.Shell.chmod file.toString (if executable then 0o755 else 0o644)' \
  'Verify/Hygiene.lean: Os.Shell.chmod (repo / "script.sh").toString 0o755' \
  'Verify/Hygiene.lean: let _ ← git repo #["update-index", "--chmod=-x", "--", "script.sh"]')"
[ "$held_got" = "$held_want" ] || {
  printf '  lines that take a lock or change a mode:\n%s\n' "$(printf '%s\n' "$held_got" | sed 's/^/    /')" >&2
  fail "a suite takes a lock or makes a program otherwise than through Verify.Harness.holdLock and closeEverywhere or writeProgram, which wait until what a check closed is closed in every process it forked, or lockFree, which leaves no lock in one"; }
flat_has "$os_shell_code" 'let shared ← handle[.]tryLock [(]exclusive := false[)] if shared then handle[.]unlock return !shared' \
  || fail "Os.Shell.lockHeld no longer unlocks the shared lock it took before its descriptor closes: a process forked meanwhile would keep the lock until its exec, for linger to find (Verify.Harness.lockFree)"
main_arms() {
  code_grep '.' "$1" | sed 's/^[^:]*:[0-9]*://' | awk '
    /^(public[[:space:]]+)?def main[[:space:]]/ { on = 1; next }
    on && /^[^[:space:]]/ { on = 0 }
    on && /^  ([|]|if let) / {
      line = $0
      if (match(line, /"[^"]*"/)) print substr(line, RSTART + 1, RLENGTH - 2)
      else { sub(/^  [|] /, "", line); sub(/[[:space:]]*=>.*$/, "", line); print line } }' \
  | tr '\n' ' '
}
suites_probes='--probe --winsize-probe --title-probe --title-attach-probe --paths-probe --poll-probe --malformed-server --env-probe --notify --info-server --stream-info-server --nonblocking-stdout --fill-stdout --restart-probe --keeping --brief-worker --mute-worker --take-owed --losing-session --older-daemon --cutting-daemon --held-daemon --watchless-daemon --notice-probe --discovery-ssh --discovery-leaf --discovery-info --delivery-child --delivery-flood --delivery-signals --stalled-worker --api-probe --wait-probe --manager-probe --runner-probe'
[ "$(main_arms Verify/Main.lean)" = "$suites_probes --suites words " ] \
  || fail "Verify/Main.lean's main has a branch that is neither a probe named in scripts/gates/suites.sh, the batch runner nor a suite run through Verify.Harness.onAllowlist: $(main_arms Verify/Main.lean)"
[ "$(main_arms Verify/Checks.lean)" = "--clock-probe --children-piped _ " ] \
  || fail "Verify/Checks.lean's main has a branch that is neither a probe named in scripts/gates/suites.sh nor the checks run through Verify.Harness.onAllowlist: $(main_arms Verify/Checks.lean)"
[ "$(main_arms Linger/Os/Suites/Shim.lean)" = "--closed-stdio --modes --detached-state --detached-option --detached-locale --term-raw --term-set --term-orphan --tty-again --tty-no-ctty --handed-probe --exec-probe --listen-probe --pipe-failed --pipe-failed-ignored --detached-path-child " ] \
  || fail "Linger/Os/Suites/Shim.lean's main has a branch that is neither a probe named in scripts/gates/suites.sh nor the checks run through Verify.Harness.onAllowlist: $(main_arms Linger/Os/Suites/Shim.lean)"
allowlist_got="$(code_grep '(^|[^[:alnum:]_])onAllowlist([^[:alnum:]_]|$)' 'Verify/*.lean' 'Linger/*/Suites/*.lean' \
  | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /')"
allowlist_want="$(printf '%s\n' \
  'Linger/Os/Suites/Shim.lean: Verify.Harness.onAllowlist allChecks' \
  'Verify/Checks.lean: | _ => Verify.Harness.onAllowlist SoftwareChallenge.testsMain' \
  'Verify/Environment.lean: def onAllowlist (act : IO UInt32) : IO UInt32 := do' \
  'Verify/Main.lean: Verify.Harness.onAllowlist run')"
[ "$allowlist_got" = "$allowlist_want" ] || {
  printf '  uses of onAllowlist:\n%s\n' "$(printf '%s\n' "$allowlist_got" | sed 's/^/    /')" >&2
  fail "Verify.Harness.onAllowlist runs elsewhere than in the suites', the checks' and the shim's smoke tests' mains"; }
code_grep '^  [|] words =>$' Verify/Main.lean >/dev/null && code_grep '^    match suiteRun words, words with$' Verify/Main.lean >/dev/null \
  && code_grep '^    [|] some run, _ =>$' Verify/Main.lean >/dev/null \
  || fail "Verify/Main.lean's main no longer runs each suite suiteRun names through Verify.Harness.onAllowlist"
[ "$(code_count '^    [(]e[.]homeEnv [+][+] e[.]sourceEnv [+][+] e[.]fallbackEnv[)][.]map fun [(]k, v[)] => ' Verify/Harness.lean)" = 2 ] \
  || fail "Env.ptyEnv and Env.procEnv no longer both carry Env.homeEnv"
code_grep '^  let [(]pid, fd[)] ← launch [(]spawnPtyGuarded cols rows e[.]home e[.]bin args [(]env := some env[)][)]$' Verify/Harness.lean >/dev/null \
  && code_grep '^          [{] cmd := e[.]bin, args, cwd := some e[.]home, env := e[.]procEnv [+][+] extra, stdin := [.]null,$' Verify/Harness.lean >/dev/null \
  && code_grep '^          [{] cmd := e[.]bin, args, cwd := some e[.]home, env := e[.]procEnv, stdin := [.]null,$' Verify/Harness.lean >/dev/null \
  || fail "Env.spawnEnv, Env.cliEnv or Env.cliTimeout no longer starts linger in the home"
lake_got="$(code_grep '(^|[^[:alnum:]_])lakeVariables([^[:alnum:]_]|$)|env := lake [}]$' 'Verify/*.lean' 'Linger/*/Suites/*.lean' \
  | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /')"
lake_want="$(printf '%s\n' \
  'Verify/Ci.lean: let lake ← lakeVariables' \
  'Verify/Ci.lean: cwd := some root, env := lake }' \
  'Verify/Ci.lean: let lake ← lakeVariables' \
  'Verify/Ci.lean: cwd := some base.toString, env := lake }' \
  'Verify/Environment.lean: def lakeVariables : IO (Array (String × Option String)) :=')"
[ "$lake_got" = "$lake_want" ] || {
  printf '  uses of lakeVariables:\n%s\n' "$(printf '%s\n' "$lake_got" | sed 's/^/    /')" >&2
  fail "a program other than ci's Lake probes runs with the developer's own HOME or ELAN_HOME (Verify.Harness.lakeVariables)"; }
[ "$(code_count '^  out[.]flush$' Verify/Environment.lean)" = 1 ] \
  && ! code_grep '(^|[^[:alnum:]_])println s!"([{]if cond|PASS|FAIL|SKIP)' Verify/Harness.lean Linger/Os/Suites/Shim.lean >/dev/null \
  || fail "a check prints its line past Verify.Harness.printLine, so the runner may miss it"
tmp_re='(^|[^[:alnum:]_.~)}])(/private(/var)?|/var)?[/]tmp([^[:alnum:]_]|$)'
tmp_hits="$(code_grep "$tmp_re" 'scripts/*.sh' .github/workflows/ci.yml Verify/Main.lean 'Verify/*.lean' 'Linger/*/Suites/*.lean' \
  | sed 's/[$][{]TMPDIR:-[/]tmp[}]/TMPDIR/g' | CG_RE="$tmp_re" awk "$CODE_AWK" \
  | sed 's/^[^:]*:[0-9]*://' | awk -F: '$1 != "Linger/Session/Suites/Paths.lean" && $1 != "Linger/Display/Suites/Overview.lean"')"
tmp_got="$(printf '%s\n' "$tmp_hits" | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /; s#[/]tmp#[/]tmp#g')"
tmp_want="$(printf '%s\n' \
  'Verify/Environment.lean: def socketRoot : System.FilePath := "[/]tmp"' \
  'Verify/Harness.lean: return System.FilePath.mk (((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "[/]tmp")' \
  'scripts/verify.sh: socket_root=[/]tmp')"
[ "$tmp_got" = "$tmp_want" ] || {
  printf '  temporary roots other than the TMPDIR expansion:\n%s\n' \
    "$(printf '%s\n' "$tmp_hits" | sed 's/^/    /')" >&2
  printf '  want exactly the helpers:\n%s\n' "$(printf '%s\n' "$tmp_want" | sed 's/^/    /')" >&2
  fail "a hard-coded temporary root: put scratch under TMPDIR (the shell expansion, or Verify.Harness.tempRoot) and a socket directory under Verify.Harness.socketRoot or scripts/verify.sh's socket_root"; }
roots_re='(^|[^[:alnum:]_])(socketRoot|tempRoot|processRootOf|processRoot|makeOwn)([^[:alnum:]_]|$)|Env[.]dirOf([^[:alnum:]_]|$)'
roots_got="$(code_grep "$roots_re" 'Verify/*.lean' 'Linger/*/Suites/*.lean' 'Linger/*/WorldCode/Checks.lean' \
  | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /; s#[/]tmp#[/]tmp#g')"
roots_want="$(printf '%s\n' \
  'Linger/Import/Suites/Interop.lean: args := #["-d", (socketRoot / s!"linger-i-{← Os.Shell.getpid}-XXXXXX").toString] }' \
  'Linger/Os/Suites/Shim.lean: let dir ← Verify.Harness.makeOwn (Verify.Harness.socketRoot / s!"linger-listen-{← getpid}")' \
  'Linger/Os/Suites/Shim.lean: let dir ← Verify.Harness.makeOwn (Verify.Harness.socketRoot / s!"linger-busy-{← getpid}")' \
  'Linger/Os/Suites/Shim.lean: let dir ← Verify.Harness.makeOwn (Verify.Harness.socketRoot / s!"linger-peer-{← getpid}")' \
  'Linger/Session/Suites/Paths.lean: let root ← makeOwn (socketRoot / s!"linger-paths-{← Os.Shell.getpid}")' \
  'Verify/Ci.lean: let root ← refusal #[("LINGER_DIR", some socketRoot.toString)]' \
  'Verify/Ci.lean: root == said "a probe" "sockets" socketRoot.toString &&' \
  'Verify/Ci.lean: let left ← makeOwn (socketRoot / s!"linger-leaky-{← Os.Shell.getpid}")' \
  'Verify/Ci.lean: let root ← makeOwn (processRootOf (← Os.Shell.getpid))' \
  'Verify/Ci.lean: let dir := (← makeOwn (socketRoot / s!"linger-leaks-{← Os.Shell.getpid}")).toString' \
  'Verify/Ci.lean: let mut want := processSettings (← processRoot)' \
  'Verify/Ci.lean: socketRoot.toString, (← IO.appPath).toString]' \
  'Verify/Ci.lean: let root := processRootOf child.pid' \
  'Verify/Ci.lean: let planted := Env.dirOf "planted" (← Os.Shell.getpid)' \
  'Verify/Environment.lean: def socketRoot : System.FilePath := "[/]tmp"' \
  'Verify/Environment.lean: def processRootOf (pid : UInt32) : System.FilePath :=' \
  'Verify/Environment.lean: socketRoot / s!"linger-process-{pid}"' \
  'Verify/Environment.lean: def processRoot : IO System.FilePath :=' \
  'Verify/Environment.lean: return processRootOf (← getpid)' \
  'Verify/Environment.lean: def makeOwn (dir : System.FilePath) : IO System.FilePath := do' \
  'Verify/Environment.lean: let root ← makeOwn (← processRoot)' \
  'Verify/Harness.lean: def tempRoot : IO System.FilePath := do' \
  'Verify/Harness.lean: let roots := [normalPath "/" (← tempRoot).toString, socketRoot.toString]' \
  'Verify/Harness.lean: def Env.dirOf (slug : String) (pid : UInt32) : System.FilePath :=' \
  'Verify/Harness.lean: socketRoot / s!"linger-{slug}-{pid}"' \
  'Verify/Harness.lean: (·.toString) <$> makeOwn (Env.dirOf slug pid)' \
  'Verify/Harness.lean: let dir := (← makeOwn (System.FilePath.mk e.dir / name)).toString' \
  'Verify/Runner.lean: for root in [← Verify.Harness.tempRoot, Verify.Harness.socketRoot] do' \
  'Verify/Runner.lean: let root := Verify.Harness.processRootOf child.pid')"
[ "$roots_got" = "$roots_want" ] || {
  printf '  lines that name a scratch root:\n%s\n' "$(printf '%s\n' "$roots_got" | sed 's/^/    /')" >&2
  fail "a line names a scratch root that this gate has not read: make one at a name another user can predict with Verify.Harness.makeOwn, which refuses whatever is there, a link included, never with IO.FS.createDirAll or Env.at, which follow one"; }
script_roots="$(code_grep '([$]socket_root|[$][{]TMPDIR:-[/]tmp[}])/' 'scripts/*.sh' | awk '!/mktemp/')"
[ -z "$script_roots" ] || {
  printf '%s\n' "$script_roots" | sed 's/^/    /' >&2
  fail "a script names a scratch path another user can predict: make it with mktemp"; }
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
registered="$(awk '/^def suites :/ { on = 1 } on; on && /[]][[:space:]]*$/ { exit }' Verify/Main.lean \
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
