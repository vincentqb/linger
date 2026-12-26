# shim-size ratchet: the C trust boundary must not grow silently. This
# number only ever goes DOWN without discussion; raising it is a
# deliberate, reviewable act — the checkpoint for "does this genuinely
# need a syscall wrapper, or does Lean core already have it?". 26: a pty's
# foreground group (tcgetpgrp) and a process's words, which macOS keeps only
# behind sysctl, as a row shows what runs in a session; Lean core has neither. 29: link(2) and
# a rename that may not replace (renameat2 RENAME_NOREPLACE, renamex_np RENAME_EXCL), which
# place a session's name only where none is (`Os.Place.NoReplace`); Lean core's rename replaces.
# 30: whether a path names the file a descriptor holds (fstat and stat), so that a lock file's
# holder may delete it (`Os.Lock.Tells`); Lean core reads neither inode number.
# 31: kill(2) of a process group, so that a session's ending reaches every process of its
# program's group at once (`Os.Signal.Group`); `kill` refuses a selector.
# 32: the names of the process's environment, so that a session's program gets none of linger's
# own variables; Lean core reads a variable only by name.
# 33: a pty's termios ECHO flag (tcgetattr), so that `info` says whether the program's terminal
# echoes (`Pty.Echo`); Lean core reads no termios.
# 35: a Unix datagram socket bound at a path and a datagram sent to one, so that a session's
# program says it is ready and gives its status through `sd_notify`'s `NOTIFY_SOCKET`
# (`Os.Dgram.Whole`); Lean core has no Unix datagram socket.
# 36: a connected pair of Unix stream sockets (socketpair), so that a remote attach's bridge gives
# the attach client a daemon's connection, the host's `session/attach` at its far end; Lean core has
# no socket pair.
# 37: readlink(2), so that `Os.Shell.listening` reads on Linux which socket each of a process's
# descriptors holds, which Linux names only by the descriptor's link, `socket:[INODE]`, under
# /proc (`Os.Listen.Reports`); Lean core reads no link, and its metadata no inode number.
# 38: libproc's report of a process's descriptors and of each socket among them (PROC_PIDLISTFDS,
# PROC_PIDFDSOCKETINFO), the same report on macOS, which has no /proc.
# 39: the process at the other end of a Unix connection (SO_PEERCRED, LOCAL_PEERPID), so that
# `Linger.App.Api.listening` finds each live session's daemon by a connection to its socket; Lean
# core reads no socket option.
# 36: three bindings give way to what Lean 4.36's runtime does exactly: link(2), by `IO.FS.hardLink`,
# which refuses a name that names a file; the environment's names, by
# `Std.Internal.UV.System.osEnviron`; and the real user id, by `/proc/self/status`, else the
# account database's entry for the effective one, else `/usr/bin/id -ru`. Signals, links and a
# process's words and directory stay bindings until Lean sends a signal and reads a link itself:
# a child that does them for linger can deliver a signal after linger gave it up, and a path's
# lookup can block on a mount that stopped answering, which readlink(2) of `/proc` never does.
# 38: a file and a directory made with exactly the mode linger passes, by open(2) and mkdir(2)
# with the mode, which the umask may narrow and never widen, and then fchmod(2) and chmod(2), so
# that what linger keeps its sessions in is its user's alone at every instant, whatever the umask
# (`user_alone`); Lean core makes a file or a directory only with the mode the umask leaves of
# 0666 or 0777, open to everyone the umask lets in until a later chmod by path.
# 36: a process's words and directory give way to what linger reads itself, the files of Linux's
# /proc: its words by `IO.FS`, its directory by readlink(2), which `listening` binds and which never
# cuts a path short. macOS has no /proc: there a command asks `/usr/sbin/lsof` for a directory, and
# a daemon, which runs no tool, tells neither, and says so once (`Os.Lack`).
# 35: a detached start gives way to `/bin/sh`, which Lean's spawn starts in a session of its own
# and which starts the program as an `&` job by `exec` and ends, the program's input /dev/null
# and its output on the log, made with its mode first, once it has closed descriptors 3 to 9; a
# fresh daemon closes the rest it was left reading /proc, which macOS lacks (`Os.Lack`). The
# program ignores SIGHUP, which the shell ignores for it, and SIGINT and SIGQUIT, as an `&` job
# does, and no other signal below 32, blocking none, since Lean's spawn starts the shell with every
# signal below 32 at its default action and, on glibc, glibc's own 32 and 33 ignored.
# 33: a terminal's raw mode gives way to `/bin/stty`, cfmakeraw's flags one by one on Linux and
# `raw` on macOS, which calls it, run once linger is in the terminal's foreground: in its
# background linger stops itself with SIGTTOU to its group, as tcsetattr would have stopped it,
# and on Linux, where another thread may take the signal, looks again once SIGCONT says it was
# continued; what the signal would not stop, as an orphaned group, it leaves to the kernel.
# `stty` runs by `/bin/sh`, which ignores SIGTTOU for it, once linger has set the terminal as it
# found it, at once, with its own disposition and mask of the signal (`Boundary.termSet`), since
# Lean's spawn starts a program with every signal at its default action.
# 38: the takeover of a session whose daemon's build hands nothing over, on Linux: the peer's
# user with its process (SO_PEERCRED's uid, getpeereid), in place of the process alone, so that a
# command acts on a daemon of its own user only; a pidfd (pidfd_open), and a signal through it
# (pidfd_send_signal), which reach the process the daemon was and never one that took its id
# after it (`Pidfd.Pins`); a descriptor of the stopped daemon's, its terminal's master and its
# listener, by pidfd_getfd (`Getfd.Shares`); and the daemon's image, opened by its
# /proc/<pid>/exe and run by fexecve(3), so that a command it cannot take runs that build on
# the user's words (`Exe.Opens`). Lean core has no pidfd, no descriptor of another process and
# no exec.
# 40: the process's environment as its exec gave it, each entry's bytes as they are, so that a
# session's program starts with its command's entries byte for byte, one with no `=` and one that
# is not UTF-8 among them (`environment_exact`, `Os.Env.Lists`), which Lean core lists only as
# names and values, of text, as U+FFFD where an entry is not UTF-8; and a read of the signal pipe
# that clears, kind by kind, the flags its handlers set, so that the pipe holds at most one byte of
# each kind however many signals came and a stop signal is heard among any number of a child's
# ends (`stop_heard`, `Os.Signal.Piped`): a handler's flags are C's, which Lean core cannot touch.
# 41: a program started with pipes on its standard input, output and error whose ends linger
# keeps are raw descriptors (`Os.Shell.trySpawnPiped`), so that linger reads a host's answers as
# they come, a read at most 64 KiB that waits only while nothing has come (`Os.Shell.read`), and
# a transport starts with every signal at its default action; Lean core's spawn gives handles
# whose reads wait for as many bytes as they ask for, or for a whole line of any length, and its
# program inherits the SIGPIPE ignore of Lean's runtime.
# 43: a directory opened as one, through a link at its last name only where linger is told to
# (open(2) with O_DIRECTORY, and O_NOFOLLOW where linger chose the directory), with the owner and
# the mode fstat(2) reports of what the descriptor holds, and a mode given through that descriptor
# (fchmod(2)), so that linger keeps its sockets and its state only in a directory of the user's
# own, closed to everyone else, to which no link another user planted leads (`user_alone`); Lean
# core's metadata has no owner or mode, and its chmod goes by path.
# 44: prctl(2)'s PR_SET_THP_DISABLE, so that linger's processes take no transparent huge page;
# Lean core has no prctl.
# 45: the times of an entry by path, a link's own (utimensat(2) with AT_SYMLINK_NOFOLLOW), so that
# a daemon refreshes the times of the sockets and locks it keeps where a cleaner of `/tmp` or
# XDG_RUNTIME_DIR takes what has aged (`files_outlast_cleaners`, `Cleaner.Ages`); Lean core sets
# no file's times.
# 46: the account database's entry for the real user id (getpwuid_r(3) of getuid(2)), its home,
# which linger keeps its state in, reads its remote hosts from and resumes in where HOME names no
# absolute path, as bash, ssh, glib and Python's `expanduser` find a home (`Env.homeOf`), and which
# every read of the account's home shares; Lean core reads no account entry, and Std's
# `getCurrentUser` asks libuv for the effective user id's.
# 47, 48: a terminal's settings, read and set at once (tcgetattr(3), tcsetattr(3) with TCSANOW), so
# that an attach hands its terminal back with no process and no thread, which a process at its limit
# of processes cannot start (`Os.Shell.termRestore`); `stty` sets nothing at once on Linux, and
# Lean core sets no terminal.
# 49: whether a thread can start (pthread_create(3) of one that returns, then pthread_join(3)), so
# that linger starts one only once it can (`Os.Shell.dedicated`): Lean's runtime ends the process
# when a task's thread cannot start, which would leave a raw terminal raw.
# 50: a directory's listing that reports a readdir(3) failure partway (errno cleared before each
# call and read after one that returns NULL), so that a listing that failed with EIO or ESTALE is a
# failure, never the names it read before (`Os.Shell.listFound`, `Os.Dir.Whole`), and no sweep,
# prune or move takes a file for one a short listing missed; Lean core's listing reads no errno
# once readdir(3) returns NULL.
# 51: a process's limit on the core it dumps, set to none (setrlimit(2)'s soft RLIMIT_CORE), so that
# a session's worker that crashes is gone at once: writing its memory to a disk, or to a collector
# of cores, would hold its session up until that ends (`Os.Shell.noCore`); Lean core sets no limit.
# 52: what a child says on its report pipe of an exec that failed, read apart from its start, so
# that the start of a session's worker waits for no exec, which reads the binary from a disk
# (`Os.Shell.spawnKeeping`, `Os.Shell.spawnReport`).
SHIM_CAP=52
shim_n="$(code_count 'LEAN_EXPORT' 'packages/os/c/shim.c')"
[ "$shim_n" -le "$SHIM_CAP" ] \
  || fail "shim grew to $shim_n wrappers (cap $SHIM_CAP); justify the new syscall and bump the cap"
# The shim sets a signal mask with sigprocmask(2) on two lines alone, and everywhere else with
# pthread_sigmask(3), the calling thread's: a child after fork, which has one thread, clears its
# mask before exec; and a process unblocks the signals its pipe carries once their handlers are in
# place, which on XNU must reach the process's first thread, where a signal an exec kept waits,
# and sigprocmask is process-wide there (`unblock_piped`, `Os.Signal.Piped`). POSIX leaves
# sigprocmask unspecified in a process of many threads, so no other call may take its place.
shim_masks="$(code_grep '(^|[^[:alnum:]_])sigprocmask[[:space:]]*[(]' packages/os/c/shim.c \
  | awk -F: '$3 !~ /^[[:space:]]*([*]|[/][*])/' | cut -d: -f3-)"
[ "$shim_masks" = '        sigprocmask(SIG_SETMASK, &none, NULL);
    sigprocmask(SIG_UNBLOCK, &set, NULL);' ] || {
  printf '%s\n' "$shim_masks" >&2
  fail "the shim sets a signal mask with sigprocmask other than in a forked child before exec and in unblock_piped"; }
# linger listens on no IP port (`Os.Listen.Reports`, the api suite): every socket the shim makes is a
# Unix one, and it names no other address family and resolves no host name. Lean's own IP
# sockets, its TCP, UDP and DNS, are for the checks of world claims alone, which hold sockets of
# every kind the claim names: no other module imports Lean's addresses (`Std.Net`) or a module of
# Std whose imports reach those sockets, read from Std's sources at v4.37.1: the umbrellas `Std`,
# `Std.Async`, `Std.Internal` and `Std.Internal.UV`, the sockets themselves, `Std.Async.ContextAsync`
# and every module of `Std.Http`.
# A comment line, which begins with `*` or `/*`, makes no socket.
shim_sockets="$(code_grep '(^|[^[:alnum:]_])(socket|socketpair)[[:space:]]*[(]' packages/os/c/shim.c \
  | awk -F: '$0 !~ /AF_UNIX/ && $3 !~ /^[[:space:]]*([*]|[/][*])/')"
[ -z "$shim_sockets" ] || {
  printf '%s\n' "$shim_sockets" >&2
  fail "the shim makes a socket that is not a Unix one: linger listens on no IP port"; }
! code_grep 'AF_INET|PF_INET|getaddrinfo|gethostbyname' packages/os/c/shim.c \
  || fail "the shim names an IP address family or resolves a host name: linger listens on no IP port"
# The shim makes a file or a directory only with the mode Lean passes it, and then gives it that
# mode whole, so that the umask neither widens nor narrows a mode linger sets (`user_alone`): each
# open that may create a file names a parameter as its mode and is followed by fchmod(2) of one,
# each mkdir(2) likewise by chmod(2), and nothing sets the umask, which is the process's own. The
# smoke tests make each kind under the umask 0777. Comments are left out: they make nothing.
shim_code="$(awk '
  { line = $0; out = ""
    while (line != "") {
      if (comment) {
        i = index(line, "*/")
        if (i == 0) line = ""; else { line = substr(line, i + 2); comment = 0 }
      } else {
        i = index(line, "/*")
        if (i == 0) { out = out line; line = "" }
        else { out = out substr(line, 1, i - 1) " "; line = substr(line, i + 2); comment = 1 }
      } }
    $0 = out; $1 = $1; if ($0 != "") printf "%s ", $0 }' packages/os/c/shim.c)"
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
# A process that cannot make its signal pipe is stopped by each stop signal, as the daemon's report
# then says, and reads how its program ended (`signalPipe`): the shim gives the five signals the
# pipe carries their default actions back before it unblocks them, whatever the process inherited
# or set, since a job a shell starts with `&`, as a fresh daemon is, ignores SIGINT and SIGQUIT,
# `ignoreSighup` ignores SIGHUP, and an ignored SIGCHLD has the kernel reap the program unread. The
# smoke tests make the pipe fail in an image that ignores four of them, read a program's exit there
# and end the image with SIGHUP.
flat_has "$shim_code" 'static lean_obj_res signal_pipe_failed[(]lean_obj_res err[)] [{] struct sigaction dfl; memset[(]&dfl, 0, sizeof dfl[)]; dfl[.]sa_handler = SIG_DFL; sigemptyset[(]&dfl[.]sa_mask[)]; for [(]size_t i = 0; i < sizeof piped_signals / sizeof piped_signals[[]0[]]; i[+][+][)] sigaction[(]piped_signals[[]i[]], &dfl, NULL[)]; unblock_piped[(][)]; return err; [}]' \
  || fail "a process that cannot make its signal pipe keeps a signal it ignored: the shim gives the five their default actions before it unblocks them no longer"
# A started program finds no signal ignored, whatever started linger (`Spawn.Clean`): the shim
# gives every signal its default action after fork, and on Linux the ones its C library refuses to
# set, glibc its own 32 and 33, through the kernel's call, since glibc's posix_spawn ignores them
# in the program it starts, as Lean's runtime starts a daemon's shell, and a daemon takes back
# only those its library then uses: on glibc 2.34 a session's program began ignoring signal 32.
# The agent suite reads a session's program's signals from /proc, and the remote suite a
# transport's.
flat_has "$shim_code" 'for [(]int sig = 1; sig < NSIG; sig[+][+][)] [{] if [(]sig == SIGKILL [|][|] sig == SIGSTOP[)] continue; if [(]sigaction[(]sig, &dfl, NULL[)] == 0[)] continue; #ifdef __linux__ unsigned long kernel_dfl[[]8[]]; memset[(]kernel_dfl, 0, sizeof kernel_dfl[)]; syscall[(]SYS_rt_sigaction, sig, kernel_dfl, NULL, [(]size_t[)]8[)]; #endif [}]' \
  || fail "a started program keeps ignored a signal the C library refuses to set, glibc's own 32 and 33: the shim gives it its default action through the kernel's call no longer"
# A listing that failed partway is a failure, never the names it read before (`Os.Dir.Whole`,
# `Os.Shell.listFound`): the shim clears errno before each readdir(3) and reads it after one that
# returns NULL, which POSIX sets only on a failure, never at the end of the directory. The os
# checks list a directory whole, as other files come and go, and find each failure a failure.
flat_has "$shim_code" 'for [(];;[)] [{] errno = 0; struct dirent [*]entry = readdir[(]dir[)]; if [(]entry == NULL[)] [{] int e = errno; if [(]e != 0[)] [{] closedir[(]dir[)]; lean_dec[(]names[)]; return dir_refused[(]1, e[)]; [}] break; [}]' \
  || fail "a directory's listing reads a readdir(3) failure partway as its end: the shim no longer clears errno before each call and reads it after one that returns NULL"
flat_has "$shim_code" 'if [(]fd < 0[)] [{] int e = errno; return dir_refused[(]e == ENOENT [?] 0 : 1, e[)]; [}] DIR [*]dir = fdopendir[(]fd[)];' \
  || fail "a directory's listing finds nothing there other than where open(2) says ENOENT"
