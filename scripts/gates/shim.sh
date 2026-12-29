SHIM_CAP=52
shim_n="$(code_count 'LEAN_EXPORT' 'packages/os/c/shim.c')"
[ "$shim_n" -le "$SHIM_CAP" ] \
  || fail "shim grew to $shim_n wrappers (cap $SHIM_CAP); justify the new syscall and bump the cap"
shim_masks="$(code_grep '(^|[^[:alnum:]_])sigprocmask[[:space:]]*[(]' packages/os/c/shim.c | cut -d: -f3-)"
[ "$shim_masks" = '        sigprocmask(SIG_SETMASK, &none, NULL);
    sigprocmask(SIG_UNBLOCK, &set, NULL);' ] || {
  printf '%s\n' "$shim_masks" >&2
  fail "the shim sets a signal mask with sigprocmask other than in a forked child before exec and in unblock_piped"; }
shim_sockets="$(code_grep '(^|[^[:alnum:]_])(socket|socketpair)[[:space:]]*[(]' packages/os/c/shim.c \
  | awk '!/AF_UNIX/')"
[ -z "$shim_sockets" ] || {
  printf '%s\n' "$shim_sockets" >&2
  fail "the shim makes a socket that is not a Unix one: linger listens on no IP port"; }
! code_grep 'AF_INET|PF_INET|getaddrinfo|gethostbyname' packages/os/c/shim.c \
  || fail "the shim names an IP address family or resolves a host name: linger listens on no IP port"
shim_code="$(awk '{ $1 = $1; if ($0 != "") printf "%s ", $0 }' packages/os/c/shim.c)"
shim_modes="$(printf '%s' "$shim_code" | awk 'BEGIN { RS = ";" }
  /O_CREAT/ { creates++
    if ($0 !~ /O_CREAT[^;]*, [(]mode_t[)][a-z_]+[)]/) { print "  a mode of its own: " $0; bad = 1 } }
  /(^|[^[:alnum:]_])fchmod[(]fd, [(]mode_t[)][a-z_]+[)]/ { fchmods++ }
  /(^|[^[:alnum:]_])mkdir[(]/ { mkdirs++
    if ($0 !~ /mkdir[(][a-z_]+, [(]mode_t[)][a-z_]+[)]/) { print "  a mode of its own: " $0; bad = 1 } }
  /(^|[^[:alnum:]_])chmod[(][a-z_]+, [(]mode_t[)][a-z_]+[)]/ { chmods++ }
  /(^|[^[:alnum:]_])umask[[:space:]]*[(]/ { print "  the umask set: " $0; bad = 1 }
  END {
    if (creates == 0 || mkdirs == 0 || creates != fchmods || mkdirs != chmods) {
      print "  " creates + 0 " opens that create, " fchmods + 0 " fchmods, " mkdirs + 0 " mkdirs, " chmods + 0 " chmods"
      bad = 1 }
    exit bad }')" || {
  printf '%s\n' "$shim_modes" >&2
  fail "the shim makes a file or a directory other than with exactly the mode Lean passes it, whatever the umask (user_alone)"; }
ip_imports="$(module_imports '*.lean' ':!*/WorldCode/Checks.lean' | awk -F: "$IMPORT_AWK"'
  { mod = import_mod($3) }
  mod ~ /^Std([.](Async|Internal|Internal[.]UV))?$/ \
    || mod ~ /^Std[.](Net|Http|Async[.](TCP|UDP|DNS|ContextAsync)|Internal[.](UV|Async)[.](TCP|UDP|DNS))([.]|$)/ {
    print "  " $0 }')"
[ -z "$ip_imports" ] || {
  printf '%s\n' "$ip_imports" >&2
  fail "a module but a check of world claims imports Lean's IP sockets: linger listens on no IP port"; }
flat_has "$shim_code" 'static lean_obj_res signal_pipe_failed[(]lean_obj_res err[)] [{] struct sigaction dfl; memset[(]&dfl, 0, sizeof dfl[)]; dfl[.]sa_handler = SIG_DFL; sigemptyset[(]&dfl[.]sa_mask[)]; for [(]size_t i = 0; i < sizeof piped_signals / sizeof piped_signals[[]0[]]; i[+][+][)] sigaction[(]piped_signals[[]i[]], &dfl, NULL[)]; unblock_piped[(][)]; return err; [}]' \
  || fail "a process that cannot make its signal pipe keeps a signal it ignored: the shim gives the five their default actions before it unblocks them no longer"
flat_has "$shim_code" 'for [(];;[)] [{] errno = 0; struct dirent [*]entry = readdir[(]dir[)]; if [(]entry == NULL[)] [{] int e = errno; if [(]e != 0[)] [{] closedir[(]dir[)]; lean_dec[(]names[)]; return dir_refused[(]1, e[)]; [}] break; [}]' \
  || fail "a directory's listing reads a readdir(3) failure partway as its end: the shim no longer clears errno before each call and reads it after one that returns NULL"
flat_has "$shim_code" 'if [(]fd < 0[)] [{] int e = errno; return dir_refused[(]e == ENOENT [?] 0 : 1, e[)]; [}] DIR [*]dir = fdopendir[(]fd[)];' \
  || fail "a directory's listing finds nothing there other than where open(2) says ENOENT"
