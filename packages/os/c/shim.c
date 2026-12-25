/* linger C shim -- the raw POSIX operations missing from Lean's IO surface.
 *
 * Contract (AGENTS.md): syscall + errno only. No buffering, no retry
 * policy beyond EINTR, no session logic. Every function is a thin
 * wrapper bound in packages/os/Os/WorldSpec.lean; its behavior is stated on
 * the Lean wrapper of the same name in packages/os/Os/WorldCode.lean. All Lean
 * object parameters are borrowed (@& on the Lean side), so nothing here
 * inc/decs references except allocations we hand back.
 *
 * The pinned Lean compiler erases IO's world parameter and represents
 * Int32 arguments as uint32_t bits. Keep these signatures aligned with
 * the declarations generated from packages/os/Os/WorldSpec.lean.
 */
/* accept4 needs _GNU_SOURCE on glibc */
#define _GNU_SOURCE
#include <lean/lean.h>

#include <dirent.h>  /* linger_list_dir, and the /proc listing of linger_signal_session */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pwd.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/file.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <termios.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>  /* PR_SET_THP_DISABLE, the opt-out of transparent huge pages */
#endif
#ifdef __APPLE__
#include <libproc.h>   /* proc_listallpids and PROC_PIDLISTFDS: the /proc-less reads of processes */
#include <netinet/in.h>  /* IPPROTO_UDP: the /proc-less read of what a process is bound to */
#else
#include <sys/syscall.h>  /* the pidfd calls and close_range, which glibc may not wrap */
#ifndef SYS_pidfd_open
#define SYS_pidfd_open 434 /* the same number on x86-64 and arm64 */
#endif
#ifndef SYS_pidfd_send_signal
#define SYS_pidfd_send_signal 424
#endif
#ifndef SYS_pidfd_getfd
#define SYS_pidfd_getfd 438 /* Linux 5.6; the same number on x86-64 and arm64 */
#endif
#if defined(__linux__) && !defined(SYS_close_range)
#define SYS_close_range 436 /* Linux 5.9; the same number on x86-64 and arm64 */
#endif
#ifndef SYS_renameat2
#if defined(__x86_64__)
#define SYS_renameat2 316 /* Linux 3.15 */
#elif defined(__aarch64__)
#define SYS_renameat2 276
#endif
#endif
#ifndef RENAME_NOREPLACE
#define RENAME_NOREPLACE (1 << 0) /* <linux/fs.h>, which glibc before 2.28 does not pass on */
#endif
#endif

/* Hold the Lean poll bits to the ABI on each supported platform. */
_Static_assert(POLLIN == 0x001, "POLLIN");
_Static_assert(POLLOUT == 0x004, "POLLOUT");
_Static_assert(POLLERR == 0x008, "POLLERR");
_Static_assert(POLLHUP == 0x010, "POLLHUP");
_Static_assert(POLLNVAL == 0x020, "POLLNVAL");

static lean_obj_res io_err_code(const char *what, int code) {
    char buf[256];
    snprintf(buf, sizeof buf, "%s: %s (errno %d)", what, strerror(code), code);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static lean_obj_res io_err(const char *what) { return io_err_code(what, errno); }

static lean_obj_res io_msg(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res io_ok_unit(void) { return lean_io_result_mk_ok(lean_box(0)); }

/* A started program (Except.ok) or why one did not start (Except.error): the
 * failure's kind and the OS's words for it. */
static lean_obj_res spawn_started(uint64_t packed) {
    lean_object *started = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(started, 0, lean_box_uint64(packed));
    return lean_io_result_mk_ok(started);
}

static lean_obj_res spawn_refused(uint8_t why, int code) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(why));
    lean_ctor_set(pair, 1, lean_mk_string(strerror(code)));
    lean_object *refused = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(refused, 0, pair);
    return lean_io_result_mk_ok(refused);
}

/* Child-side setup/exec failure reporting. The child writes one record to a
 * CLOEXEC pipe and _exits; a successful exec closes the pipe, so the parent
 * reads EOF. Without this, a failed setsid/dup2/execve is invisible: the
 * parent holds a pid that never became the requested program. */
struct spawn_err { char stage[24]; int code; };

static void release_stdio(unsigned held) {
    int e = errno;
    for (int fd = 0; fd <= STDERR_FILENO; fd++)
        if (held & (1u << fd)) close(fd);
    errno = e;
}

/* A pipe both of whose ends close on exec, so that no program another thread starts inherits
 * either: at once by pipe2 where the system has it, as Linux does. macOS has none, and there the
 * flag is set on each end after pipe(), with the calls spawn_pipe made there before this helper
 * (pipe, fcntl F_SETFD FD_CLOEXEC, close): a fork and exec by another thread between them, as
 * Lean's IO.Process.spawn makes and which closes no descriptor, inherits both ends, as a socket
 * made there in the same window is (unix_socket_cloexec), and a program that inherits the write
 * end of a pipe linger reads holds off its end of file until it exits. On failure both ends are
 * closed and -1, and errno says why. */
static int cloexec_pipe(int fds[2]) {
#ifdef __linux__
    if (pipe2(fds, O_CLOEXEC) == 0) return 0;
    fds[0] = fds[1] = -1;
    return -1;
#else
    if (pipe(fds) < 0) {
        fds[0] = fds[1] = -1;
        return -1;
    }
    if (fcntl(fds[0], F_SETFD, FD_CLOEXEC) < 0 || fcntl(fds[1], F_SETFD, FD_CLOEXEC) < 0) {
        int e = errno;
        close(fds[0]); close(fds[1]);
        fds[0] = fds[1] = -1;
        errno = e;
        return -1;
    }
    return 0;
#endif
}

/* Reserve missing stdio slots until fork returns in the parent. Besides keeping
 * the report writer clear of dup2, this keeps libuv's pthread_atfork handler from
 * allocating its internal pipes below 3: its next fork aborts on such a pipe.
 * Returns the reserved-fd mask; the child replaces these with its own stdio. The
 * report pipe closes on exec at both ends (cloexec_pipe). */
static int spawn_pipe(int fds[2]) {
    unsigned held = 0;
    for (int fd = 0; fd <= STDERR_FILENO; fd++) {
        if (fcntl(fd, F_GETFD) >= 0) continue;
        if (errno != EBADF) goto fail;
        int spare = open("/dev/null", O_RDWR | O_CLOEXEC);
        if (spare < 0) goto fail;
        if (spare != fd) { close(spare); errno = EBUSY; goto fail; }
        held |= 1u << fd;
    }
    if (cloexec_pipe(fds) < 0) goto fail;
    return (int)held;
fail:
    release_stdio(held);
    return -1;
}

static void spawn_fail(int fd, const char *stage, int code) {
    struct spawn_err rec = { .code = code };
    /* No stdio formatting after fork; the last byte remains NUL. */
    strncpy(rec.stage, stage, sizeof rec.stage - 1);
    ssize_t n;
    do { n = write(fd, &rec, sizeof rec); } while (n < 0 && errno == EINTR);
    _exit(127);
}

/* Read up to len bytes, retrying EINTR, until EOF or another error. Returns the
 * count read. */
static size_t read_full(int fd, void *buf, size_t len) {
    size_t got = 0;
    while (got < len) {
        ssize_t n = read(fd, (char *)buf + got, len - got);
        if (n == 0) break;
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        got += (size_t)n;
    }
    return got;
}

/* 1 = the child reported a failure (record filled in); 0 = clean EOF. */
static int spawn_report(int fd, struct spawn_err *out) {
    return read_full(fd, out, sizeof *out) == sizeof *out;
}

/* One past the highest descriptor this process can hold, the soft RLIMIT_NOFILE, which bounds
 * the close loop where close_range is missing. Read before fork: getrlimit is not on POSIX's
 * async-signal-safe list. Linux and macOS both keep this limit finite. */
static int fd_limit(void) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) < 0 || rl.rlim_cur >= (rlim_t)INT_MAX) return INT_MAX;
    return (int)rl.rlim_cur;
}

/* Close every descriptor from 3 up but `keep`, the exec-error report pipe, which closes on exec
 * by itself. close_range does it in at most two calls where the kernel has it (Linux 5.9);
 * elsewhere, as on macOS, and where it fails, each descriptor below `limit` is closed. */
static void close_from_3(int keep, int limit) {
#ifdef SYS_close_range
    unsigned low = 3;
    int ok = 1;
    if (keep >= 3) {
        if (keep > 3) ok = syscall(SYS_close_range, 3u, (unsigned)keep - 1, 0u) == 0;
        low = (unsigned)keep + 1;
    }
    if (ok && syscall(SYS_close_range, low, ~0u, 0u) == 0) return;
#endif
    for (int fd = 3; fd < limit; fd++)
        if (fd != keep) close(fd);
}

/* What a spawned program starts without, of the state this process would pass on: with
 * `dispositions`, every catchable signal goes back to its default action; with `mask`, no signal
 * stays blocked; with `descriptors`, no descriptor from 3 up stays open but `keep`; with
 * `huge_pages`, on Linux, the opt-out of transparent huge pages is cleared. A handler ends at exec
 * by itself, but an ignored signal, the mask, every descriptor not marked close-on-exec and the
 * opt-out survive it. Runs after fork, with plain syscalls only. */
static void spawn_reset(int dispositions, int mask, int descriptors, int huge_pages, int keep,
                        int limit) {
    if (dispositions) {
        struct sigaction dfl;
        memset(&dfl, 0, sizeof dfl);
        dfl.sa_handler = SIG_DFL;
        sigemptyset(&dfl.sa_mask);
        /* SIGKILL and SIGSTOP have no other disposition. The C library refuses the signals it
         * keeps for itself, glibc 32 and 33, which a starter may have left ignored all the same:
         * glibc's posix_spawn ignores them in the program it starts, as Lean's runtime starts a
         * daemon's shell, and a daemon takes back only those its library then uses, so that on
         * glibc 2.34 signal 32 stays ignored. On Linux the kernel's own call takes the ones the
         * library refused: all zero is the default action, no flag and an empty mask in each
         * layout of the kernel's struct, which none exceeds, and 8 the size of its mask. */
        for (int sig = 1; sig < NSIG; sig++) {
            if (sig == SIGKILL || sig == SIGSTOP) continue;
            if (sigaction(sig, &dfl, NULL) == 0) continue;
#ifdef __linux__
            unsigned long kernel_dfl[8];
            memset(kernel_dfl, 0, sizeof kernel_dfl);
            syscall(SYS_rt_sigaction, sig, kernel_dfl, NULL, (size_t)8);
#endif
        }
    }
    if (mask) {
        sigset_t none;
        sigemptyset(&none);
        sigprocmask(SIG_SETMASK, &none, NULL);
    }
    if (descriptors) close_from_3(keep, limit);
#ifdef __linux__
    if (huge_pages) prctl(PR_SET_THP_DISABLE, 0, 0, 0, 0);
#else
    (void)huge_pages;
#endif
}

/* All argument vectors are built before fork; their strings remain borrowed. */
static char **exec_argv(b_lean_obj_arg prog, b_lean_obj_arg args) {
    size_t nargs = lean_array_size(args);
    char **argv = calloc(nargs + 2, sizeof(char *));
    if (!argv) return NULL;
    argv[0] = (char *)lean_string_cstr(prog);
    for (size_t i = 0; i < nargs; i++)
        argv[i + 1] = (char *)lean_string_cstr(lean_array_get_core(args, i));
    return argv;
}

static char **shell_argv(char **argv, size_t nargs) {
    char **out = calloc(nargs + 3, sizeof(char *));
    if (!out) return NULL;
    out[0] = (char *)"/bin/sh";
    for (size_t i = 0; i < nargs; i++) out[i + 2] = argv[i + 1];
    return out;
}

/* `key` includes '='. Resolve against the environment actually given to exec. */
static const char *env_value(char **envp, const char *key) {
    size_t n = strlen(key);
    for (size_t i = 0; envp[i]; i++)
        if (strncmp(envp[i], key, n) == 0) return envp[i] + n;
    return NULL;
}

/* execvp's PATH lookup and ENOEXEC shell fallback using only async-signal-safe
 * operations. In particular, a bare program is never tried outside PATH.
 * A failed shell fallback is final; only search misses and EACCES try another
 * candidate, with EACCES retained if no candidate succeeds. */
static void exec_search(char **argv, char **shargv, char **envp, const char *path) {
    const char *file = argv[0];
    if (!file[0]) { errno = ENOENT; return; }
    if (strchr(file, '/')) {
        execve(file, argv, envp);
        if (errno == ENOEXEC) {
            shargv[1] = argv[0];
            execve("/bin/sh", shargv, envp);
        }
        return;
    }
    char candidate[4096];
    size_t filelen = strlen(file);
    if (filelen >= sizeof candidate) { errno = ENAMETOOLONG; return; }
    int denied = 0;
    const char *seg = path ? path : "/usr/bin:/bin";
    for (;;) {
        const char *end = strchr(seg, ':');
        size_t len = end ? (size_t)(end - seg) : strlen(seg);
        if (len == 0 || len < sizeof candidate - filelen - 1) {
            size_t start = 0;
            if (len) {
                memcpy(candidate, seg, len);
                candidate[len] = '/';
                start = len + 1;
            }
            memcpy(candidate + start, file, filelen + 1);
            execve(candidate, argv, envp);
            if (errno == ENOEXEC) {
                shargv[1] = candidate;
                execve("/bin/sh", shargv, envp);
                return;
            }
            if (errno == EACCES) denied = 1;
            else if (errno != ENOENT && errno != ENOTDIR) return;
        }
        if (!end) break;
        seg = end + 1;  /* includes a final empty component */
    }
    errno = denied ? EACCES : ENOENT;
}

/* SOCK_CLOEXEC and accept4 set the close-on-exec flag atomically where they
 * exist (Linux, FreeBSD). macOS has neither, so there the flag is set after
 * socket()/accept(), and a fork inside that window inherits the descriptor.
 * `linger ls` creates local query sockets in tasks while it starts ssh with
 * IO.Process.spawn, which is fork plus execvp and closes no other
 * descriptors, so on macOS a socket created in that window can be inherited
 * by ssh until ssh exits. Not exported: no new syscall surface (SHIM_CAP). */
#ifdef SOCK_CLOEXEC
#define LINGER_HAVE_SOCK_CLOEXEC 1
#else
#define LINGER_HAVE_SOCK_CLOEXEC 0
#endif

static int unix_socket_cloexec(void) {
#if LINGER_HAVE_SOCK_CLOEXEC
    return socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
#else
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) {
        int e = errno;
        close(fd);
        errno = e;
        return -1;
    }
    return fd;
#endif
}

static int accept_cloexec(int fd) {
#if LINGER_HAVE_SOCK_CLOEXEC
    return accept4(fd, NULL, NULL, SOCK_CLOEXEC);
#else
    /* BSD accept copies the listener's O_NONBLOCK, which accept4 never does: clear
     * it, so an accepted socket is blocking on every platform. */
    int c = accept(fd, NULL, NULL);
    int fl;
    if (c < 0) return -1;
    if (fcntl(c, F_SETFD, FD_CLOEXEC) < 0 || (fl = fcntl(c, F_GETFL, 0)) < 0 ||
        fcntl(c, F_SETFL, fl & ~O_NONBLOCK) < 0) {
        int e = errno;
        close(c);
        errno = e;
        return -1;
    }
    return c;
#endif
}

/* -------------------------------------------------------------------- */
/* process-wide init                                                     */

/* linger_ignore_sighup : IO Unit  (daemon: survive controlling-tty death) */
LEAN_EXPORT lean_obj_res linger_ignore_sighup(void) {
    signal(SIGHUP, SIG_IGN);
    return io_ok_unit();
}

/* linger_disable_thp : IO Int64  (prctl PR_SET_THP_DISABLE on Linux: 0, or -errno; elsewhere 0) */
LEAN_EXPORT lean_obj_res linger_disable_thp(void) {
#ifdef __linux__
    int64_t r = prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0) < 0 ? -(int64_t)errno : 0;
#else
    int64_t r = 0;
#endif
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

/* -------------------------------------------------------------------- */
/* fds                                                                   */

/* linger_close : UInt32 -> IO Unit */
LEAN_EXPORT lean_obj_res linger_close(uint32_t fd) {
    close((int)fd); /* errors on close are not actionable */
    return io_ok_unit();
}

static int set_nonblock(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    return fl < 0 ? -1 : fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

/* linger_set_nonblock : UInt32 -> IO Unit */
LEAN_EXPORT lean_obj_res linger_set_nonblock(uint32_t fd) {
    if (set_nonblock((int)fd) < 0)
        return io_err("fcntl(O_NONBLOCK)");
    return io_ok_unit();
}

/* linger_read : UInt32 -> USize -> IO (Option ByteArray)
 * none          = EOF (incl. EIO from a pty master whose child died)
 * some #[]      = nothing available right now (EAGAIN on nonblocking fd)
 * some bytes    = data. EINTR is retried. */
LEAN_EXPORT lean_obj_res linger_read(uint32_t fd, size_t max) {
    if (max == 0) return io_msg("read: zero-length read cannot distinguish EOF");
    if (max > 65536) max = 65536;
    unsigned char buf[65536];
    ssize_t n;
    do { n = read((int)fd, buf, max); } while (n < 0 && errno == EINTR);
    if (n < 0) {
        if (errno == EAGAIN || errno == EWOULDBLOCK) {
            lean_object *some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, lean_alloc_sarray(1, 0, 0));
            return lean_io_result_mk_ok(some);
        }
        if (errno == EIO) /* pty master: slave side gone */
            return lean_io_result_mk_ok(lean_box(0));
        return io_err("read");
    }
    if (n == 0) return lean_io_result_mk_ok(lean_box(0));
    lean_object *arr = lean_alloc_sarray(1, (size_t)n, (size_t)n);
    memcpy(lean_sarray_cptr(arr), buf, (size_t)n);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, arr);
    return lean_io_result_mk_ok(some);
}

/* linger_write : UInt32 -> @& ByteArray -> USize -> IO Int64
 * One write(2) attempt from offset `off`, one value for each outcome.
 * >=0: bytes written (0 only when `off` is at or past the end, with no
 * write(2)). -EAGAIN: nothing written, the descriptor is nonblocking and
 * full (EWOULDBLOCK reported as EAGAIN). -1: nothing written, the reader is
 * gone: EPIPE, ECONNRESET, or EIO from a terminal, which is how a pty reports
 * that its other side closed; EIO from anything else is a device error. A
 * daemon meets the last two as normal events, not exceptions. EINTR retried;
 * other errors throw. */
LEAN_EXPORT lean_obj_res linger_write(uint32_t fd, b_lean_obj_arg bytes, size_t off) {
    size_t len = lean_sarray_size(bytes);
    if (off >= len) return lean_io_result_mk_ok(lean_box_uint64(0));
    ssize_t n;
    do {
        n = write((int)fd, lean_sarray_cptr(bytes) + off, len - off);
    } while (n < 0 && errno == EINTR);
    if (n < 0) {
        int e = errno;
        if (e == EAGAIN || e == EWOULDBLOCK)
            return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)-EAGAIN));
        if (e == EPIPE || e == ECONNRESET || (e == EIO && isatty((int)fd)))
            return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)-1));
        return io_err_code("write", e);
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)n));
}

/* -------------------------------------------------------------------- */
/* the signals the pipe carries                                          */

/* The signals linger_signal_pipe's pipe carries: a child's end, and the four the system stops a
 * process with at logout or shutdown. */
static const int piped_signals[] = { SIGCHLD, SIGHUP, SIGINT, SIGQUIT, SIGTERM };
enum { piped_count = sizeof piped_signals / sizeof piped_signals[0] };

/* One flag for each of them, set from when the handler writes its byte to the pipe until
 * linger_signal_read has read that byte: the handler writes a kind's byte only when it is the one
 * that sets the flag, so the pipe holds at most one byte of each kind, however many signals of it
 * come before a read. A handler may touch only a lock-free atomic object. */
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "the signal pipe's flags must be lock-free");
static atomic_int piped_pending[piped_count];

/* Where `sig` is among the signals the pipe carries, piped_count for one it does not carry. */
static size_t piped_kind(int sig) {
    size_t k = 0;
    while (k < piped_count && piped_signals[k] != sig) k++;
    return k;
}

/* The byte a handler writes for `sig`: 0 for SIGCHLD, a child's end, else the signal's number. */
static unsigned char piped_byte(int sig) { return sig == SIGCHLD ? 0 : (unsigned char)sig; }

/* Which of the signals the pipe carries the byte `b` tells, piped_count for one no handler
 * writes. */
static size_t byte_kind(unsigned char b) {
    size_t k = 0;
    while (k < piped_count && piped_byte(piped_signals[k]) != b) k++;
    return k;
}

/* The signals the pipe carries, as a set. */
static void piped_set(sigset_t *set) {
    sigemptyset(set);
    for (size_t i = 0; i < piped_count; i++) sigaddset(set, piped_signals[i]);
}

/* Block, in the calling thread alone, the signals the pipe carries (linger_exec_image): by
 * pthread_sigmask, since XNU's sigprocmask changes the mask of every thread of the process. */
static void block_piped(void) {
    sigset_t set;
    piped_set(&set);
    pthread_sigmask(SIG_BLOCK, &set, NULL);
}

/* Unblock the signals the pipe carries, once their handlers are in place (linger_signal_pipe) or
 * their default actions are back (signal_pipe_failed), as linger_exec_image blocked them for the
 * image it starts, every thread of which begins with them blocked: Lean runs `main` on a thread of
 * its own, which lean_run_main (src/runtime/thread.cpp) starts with a 1 GiB stack and joins, so
 * the process's first thread waits in that join, runs no Lean code and keeps the mask it began
 * with. A signal that came while every thread blocked it waits, on Linux, in the process's own
 * pending set, for whichever thread unblocks it, and on XNU in the process's first thread's:
 * bsd/kern/kern_sig.c's get_signalthread finds no thread that takes it and falls back to the
 * first, and psignal_internal adds it to that thread's uu_siglist, which only that thread
 * delivers. */
static void unblock_piped(void) {
    sigset_t set;
    piped_set(&set);
    /* sigprocmask, not pthread_sigmask: on XNU it is process-wide (unblock_procsigmask walks every
     * thread), so it unblocks the first thread, where held signals wait; it sets an AST on the
     * caller alone and wakes nobody, so that thread takes them with the next signal the process
     * takes, and a kind held across an exec waits for that signal on macOS alone. On Linux it is
     * the calling thread's, and the kernel hands this thread each held signal before it returns. */
    sigprocmask(SIG_UNBLOCK, &set, NULL);
}

/* -------------------------------------------------------------------- */
/* poll                                                                  */

/* linger_poll : @& Array UInt32 -> @& Array UInt32 -> Int32 -> IO (Array UInt32)
 * fds and requested-events arrays (same length), timeout in ms (<0 =
 * infinite). Returns revents per fd; all-zero on EINTR or timeout. */
LEAN_EXPORT lean_obj_res linger_poll(b_lean_obj_arg fds, b_lean_obj_arg events,
                                  uint32_t timeout_ms) {
    size_t n = lean_array_size(fds);
    if (n != lean_array_size(events))
        return io_msg("poll: fds/events length mismatch");
    if (n > 4096)
        return io_msg("poll: too many fds");
    struct pollfd pfds[4096];
    for (size_t i = 0; i < n; i++) {
        pfds[i].fd = (int)lean_unbox_uint32(lean_array_get_core(fds, i));
        pfds[i].events = (short)lean_unbox_uint32(lean_array_get_core(events, i));
        pfds[i].revents = 0;
    }
    int r = poll(pfds, (nfds_t)n, (int32_t)timeout_ms);
    if (r < 0 && errno != EINTR) return io_err("poll");
    lean_object *out = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; i++)
        lean_array_set_core(out, i,
                            lean_box_uint32(r < 0 ? 0 : (uint32_t)(uint16_t)pfds[i].revents));
    return lean_io_result_mk_ok(out);
}

/* -------------------------------------------------------------------- */
/* pty                                                                   */

/* linger_environ : IO (Array ByteArray)
 * This process's environment as its exec gave it, each entry's bytes up to its NUL, in order: an
 * entry with no `=`, one with nothing before it and one that is not UTF-8 are kept as they are. */
LEAN_EXPORT lean_obj_res linger_environ(void) {
    extern char **environ;
    size_t n = 0;
    while (environ[n]) n++;
    lean_object *entries = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; i++) {
        size_t len = strlen(environ[i]);
        lean_object *entry = lean_alloc_sarray(1, len, len);
        memcpy(lean_sarray_cptr(entry), environ[i], len);
        lean_array_set_core(entries, i, entry);
    }
    return lean_io_result_mk_ok(entries);
}

/* The environment `exact` lists, each ByteArray an entry, as one block the child's envp points
 * into: NULL, with errno, when one holds a NUL, which no entry can, or memory runs out. */
static char **exact_envp(b_lean_obj_arg exact) {
    size_t n = lean_array_size(exact), total = 0;
    for (size_t i = 0; i < n; i++) {
        b_lean_obj_arg entry = lean_array_get_core(exact, i);
        size_t len = lean_sarray_size(entry);
        if (memchr(lean_sarray_cptr(entry), 0, len)) {
            errno = EINVAL;
            return NULL;
        }
        total += len + 1;
    }
    char **envp = malloc((n + 1) * sizeof(char *) + total);
    if (!envp) return NULL;
    char *at = (char *)(envp + n + 1);
    for (size_t i = 0; i < n; i++) {
        b_lean_obj_arg entry = lean_array_get_core(exact, i);
        size_t len = lean_sarray_size(entry);
        memcpy(at, lean_sarray_cptr(entry), len);
        at[len] = '\0';
        envp[i] = at;
        at += len + 1;
    }
    envp[n] = NULL;
    return envp;
}

/* linger_spawn_pty : UInt32 -> UInt32 -> @& String -> @& String
 *                 -> @& Array String -> Bool -> @& Array ByteArray
 *                 -> Bool -> Bool -> Bool -> Bool -> IO (Except (UInt8 × String) UInt64)
 * open a pty and fork+execve a child on its slave, with PATH lookup. Returns
 * pid<<32 | masterFd. cwd "" = inherit; a cwd the child cannot enter is a
 * failure, whatever $HOME is. Without `exact`, the child's environment is this
 * process's, unchanged; with `exact`, it is exactly the entries of exact_env,
 * in order, byte for byte. Child resets SIGPIPE/SIGHUP to default before exec,
 * and with dispositions, mask, descriptors and huge_pages does what spawn_reset
 * says.
 *
 * A program that cannot start is answered Except.error (why, the OS's words):
 * why 1 is its directory (125, as env -C), 2 no such program (127), 3 found
 * but not runnable (126), and 4 found but given more words and environment
 * than an exec takes (E2BIG, 126 too). A started one is Except.ok
 * (pid<<32 | masterFd). The other setup failures throw.
 *
 * Uses the POSIX posix_openpt family rather than forkpty(3): forkpty
 * lives in libutil, which the Lean toolchain does not bundle and which
 * modern glibc (>= 2.34) folds into libc with no link stub — so
 * -lutil is unportable. posix_openpt/grantpt/unlockpt/ptsname/setsid/
 * TIOCSCTTY are all plain libc and do exactly what forkpty wraps. */
LEAN_EXPORT lean_obj_res linger_spawn_pty(uint32_t cols, uint32_t rows,
                                       b_lean_obj_arg cwd,
                                       b_lean_obj_arg prog, b_lean_obj_arg args,
                                       uint8_t exact, b_lean_obj_arg exact_env,
                                       uint8_t dispositions, uint8_t mask,
                                       uint8_t descriptors, uint8_t huge_pages) {
    struct winsize ws;
    memset(&ws, 0, sizeof ws);
    ws.ws_col = (unsigned short)cols;
    ws.ws_row = (unsigned short)rows;

    /* argv/env must be materialized before fork: no allocation after. */
    size_t nargs = lean_array_size(args);
    char **argv = exec_argv(prog, args);
    if (!argv) return io_err("calloc");

    /* master pty, set up before fork so the slave name is known to the child */
    int master = posix_openpt(O_RDWR | O_NOCTTY);
    if (master < 0) { int e = errno; free(argv); return io_err_code("posix_openpt", e); }
    if (grantpt(master) < 0 || unlockpt(master) < 0) {
        int e = errno;
        close(master); free(argv);
        return io_err_code("grantpt/unlockpt", e);
    }
    /* ptsname's static buffer must be read before fork (async-signal-safe
     * territory after); copy it out. */
    char slavePath[128];
    const char *pn = ptsname(master);
    if (!pn) {
        int e = errno;
        close(master); free(argv);
        return io_err_code("ptsname", e);
    }
    if (strlen(pn) >= sizeof slavePath) {
        close(master); free(argv);
        return io_msg("spawn_pty: pty slave path too long");
    }
    memcpy(slavePath, pn, strlen(pn) + 1);
    if (fcntl(master, F_SETFD, FD_CLOEXEC) < 0) { /* child must not inherit the master */
        int e = errno;
        close(master); free(argv);
        return io_err_code("fcntl(master CLOEXEC)", e);
    }

    /* Pre-resolve everything the child would otherwise have to allocate for:
     * after fork it may only call async-signal-safe operations. */
    extern char **environ;
    char **owned = NULL;
    if (exact) {
        owned = exact_envp(exact_env);
        if (!owned) {
            int e = errno;
            close(master); free(argv);
            return e == EINVAL ? io_msg("spawn_pty: an environment entry holds a NUL")
                               : io_err_code("malloc", e);
        }
    }
    char **envp = exact ? owned : environ;
    const char *dir = lean_string_cstr(cwd);
    const char *path = env_value(envp, "PATH=");

    /* execvp's ENOEXEC fallback, pre-allocated: a file that is executable but not a
     * valid executable image (a script with no shebang) is handed to the shell. The
     * rewrite to execve dropped that silently, which narrowed `linger attach <name>
     * <cmd>` for exactly those files. Built here, not in the child, for the same
     * async-signal-safe reason as argv and envp; the child only fills in slot 1. */
    char **shargv = shell_argv(argv, nargs);
    if (!shargv) {
        int e = errno;
        close(master); free(argv); free(owned);
        return io_err_code("calloc", e);
    }

    int errPipe[2];
    int held = spawn_pipe(errPipe);
    if (held < 0) {
        int e = errno;
        close(master); free(argv); free(owned); free(shargv);
        return io_err_code("spawn_pipe", e);
    }
    int limit = fd_limit();

    pid_t pid = fork();
    if (pid != 0) release_stdio((unsigned)held);
    if (pid < 0) {
        int e = errno;
        close(errPipe[0]); close(errPipe[1]);
        close(master); free(argv); free(owned); free(shargv);
        return io_err_code("fork", e);
    }
    if (pid == 0) { /* child: make the slave our controlling tty + stdio */
        close(errPipe[0]);
        signal(SIGPIPE, SIG_DFL);
        signal(SIGHUP, SIG_DFL);
        if (setsid() < 0) spawn_fail(errPipe[1], "setsid", errno);
        int slave = open(slavePath, O_RDWR);
        if (slave < 0) spawn_fail(errPipe[1], "open(pty slave)", errno);
        if (ioctl(slave, TIOCSCTTY, 0) < 0) spawn_fail(errPipe[1], "TIOCSCTTY", errno);
        if (ioctl(slave, TIOCSWINSZ, &ws) < 0) spawn_fail(errPipe[1], "TIOCSWINSZ", errno);
        if (dup2(slave, 0) < 0 || dup2(slave, 1) < 0 || dup2(slave, 2) < 0)
            spawn_fail(errPipe[1], "dup2", errno);
        if (slave > 2) close(slave);
        if (dir[0] != '\0' && chdir(dir) != 0) spawn_fail(errPipe[1], "chdir", errno);
        spawn_reset(dispositions, mask, descriptors, huge_pages, errPipe[1], limit);
        exec_search(argv, shargv, envp, path);
        spawn_fail(errPipe[1], "execve", errno);
    }
    close(errPipe[1]);
    struct spawn_err rec;
    int failed = spawn_report(errPipe[0], &rec);
    close(errPipe[0]);
    free(argv);
    free(owned);
    free(shargv);
    if (failed) {
        int status;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(master);
        uint8_t why = 0;
        if (strcmp(rec.stage, "chdir") == 0) why = 1;
        else if (strcmp(rec.stage, "execve") == 0)
            why = rec.code == ENOENT ? 2 : rec.code == E2BIG ? 4 : 3;
        if (why != 0) return spawn_refused(why, rec.code);
        char buf[128];
        snprintf(buf, sizeof buf, "spawn_pty: %s", rec.stage);
        return io_err_code(buf, rec.code);
    }
    return spawn_started(((uint64_t)(uint32_t)pid << 32) | (uint32_t)master);
}

/* Close each end of `fds` that is open, as cloexec_pipe leaves -1 for an end it did not make. */
static void close_ends(const int fds[2]) {
    if (fds[0] >= 0) close(fds[0]);
    if (fds[1] >= 0) close(fds[1]);
}

/* A started program with pipes (Except.ok): (pid<<32 | input, output<<32 | errors). */
static lean_obj_res piped_started(pid_t pid, int input, int output, int errors) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0,
                  lean_box_uint64(((uint64_t)(uint32_t)pid << 32) | (uint32_t)input));
    lean_ctor_set(pair, 1,
                  lean_box_uint64(((uint64_t)(uint32_t)output << 32) | (uint32_t)errors));
    lean_object *started = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(started, 0, pair);
    return lean_io_result_mk_ok(started);
}

/* linger_spawn_piped : @& String -> @& Array String -> Bool
 *                   -> IO (Except (UInt8 × String) (UInt64 × UInt64))
 * fork+execve a child with PATH lookup, its standard input, output and error
 * each a pipe, with this process's environment and directory. Returns
 * (pid<<32 | input, output<<32 | errors): this process's ends, the write end of
 * the child's input and the read ends of its output and error, each
 * close-on-exec, so no other program this process starts inherits one, and
 * blocking. With `isolated` the child leads a new session and process group;
 * otherwise it shares this process's, and its terminal. As spawn_reset says,
 * the child starts with every signal at its default action, none blocked, its
 * opt-out of transparent huge pages cleared and no descriptor open but 0, 1
 * and 2.
 *
 * A program that cannot start is answered Except.error (why, the OS's words) as
 * linger_spawn_pty answers it: why 2 no such program, 3 found but not runnable,
 * 4 found but given more words and environment than an exec takes (E2BIG). The
 * other setup failures throw. Between fork and exec the child makes only
 * async-signal-safe calls, everything it needs built before the fork. */
LEAN_EXPORT lean_obj_res linger_spawn_piped(b_lean_obj_arg prog, b_lean_obj_arg args,
                                         uint8_t isolated) {
    /* argv/env must be materialized before fork: no allocation after. */
    size_t nargs = lean_array_size(args);
    char **argv = exec_argv(prog, args);
    if (!argv) return io_err("calloc");
    char **shargv = shell_argv(argv, nargs);
    if (!shargv) {
        int e = errno;
        free(argv);
        return io_err_code("calloc", e);
    }
    extern char **environ;
    char **envp = environ;
    const char *path = env_value(envp, "PATH=");

    int errPipe[2];
    int held = spawn_pipe(errPipe);
    if (held < 0) {
        int e = errno;
        free(argv); free(shargv);
        return io_err_code("spawn_pipe", e);
    }
    /* The child's input, output and error: its end of each becomes 0, 1 or 2, and
     * this process keeps the other. Both ends are above 2, the slots spawn_pipe
     * holds until the fork. */
    int in[2] = { -1, -1 }, out[2] = { -1, -1 }, err[2] = { -1, -1 };
    if (cloexec_pipe(in) < 0 || cloexec_pipe(out) < 0 || cloexec_pipe(err) < 0) {
        int e = errno;
        close_ends(in); close_ends(out); close_ends(err);
        close(errPipe[0]); close(errPipe[1]);
        release_stdio((unsigned)held);
        free(argv); free(shargv);
        return io_err_code("pipe", e);
    }
    int limit = fd_limit();

    pid_t pid = fork();
    if (pid != 0) release_stdio((unsigned)held);
    if (pid < 0) {
        int e = errno;
        close(errPipe[0]); close(errPipe[1]);
        close_ends(in); close_ends(out); close_ends(err);
        free(argv); free(shargv);
        return io_err_code("fork", e);
    }
    if (pid == 0) {
        /* child: no handler of this process's runs here once the dispositions are
         * reset, and dup2 leaves 0, 1 and 2 open across the exec */
        spawn_reset(1, 1, 0, 1, errPipe[1], limit);
        if (isolated && setsid() < 0) spawn_fail(errPipe[1], "setsid", errno);
        if (dup2(in[0], 0) < 0 || dup2(out[1], 1) < 0 || dup2(err[1], 2) < 0)
            spawn_fail(errPipe[1], "dup2", errno);
        spawn_reset(0, 0, 1, 0, errPipe[1], limit);
        exec_search(argv, shargv, envp, path);
        spawn_fail(errPipe[1], "execve", errno);
    }
    close(errPipe[1]);
    close(in[0]); close(out[1]); close(err[1]);
    struct spawn_err rec;
    int failed = spawn_report(errPipe[0], &rec);
    close(errPipe[0]);
    free(argv);
    free(shargv);
    if (failed) {
        int status;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(in[1]); close(out[0]); close(err[0]);
        if (strcmp(rec.stage, "execve") == 0)
            return spawn_refused(rec.code == ENOENT ? 2 : rec.code == E2BIG ? 4 : 3, rec.code);
        char buf[128];
        snprintf(buf, sizeof buf, "spawn_piped: %s", rec.stage);
        return io_err_code(buf, rec.code);
    }
    return piped_started(pid, in[1], out[0], err[0]);
}

/* linger_winsize_get : UInt32 -> IO UInt64   (cols<<32 | rows) */
LEAN_EXPORT lean_obj_res linger_winsize_get(uint32_t fd) {
    struct winsize ws;
    if (ioctl((int)fd, TIOCGWINSZ, &ws) < 0) return io_err("TIOCGWINSZ");
    return lean_io_result_mk_ok(
        lean_box_uint64(((uint64_t)ws.ws_col << 32) | ws.ws_row));
}

/* linger_winsize_set : UInt32 -> UInt32 -> UInt32 -> IO Unit
 * On a pty master this also delivers SIGWINCH to the foreground pgrp. */
LEAN_EXPORT lean_obj_res linger_winsize_set(uint32_t fd, uint32_t cols, uint32_t rows) {
    struct winsize ws;
    memset(&ws, 0, sizeof ws);
    ws.ws_col = (unsigned short)cols;
    ws.ws_row = (unsigned short)rows;
    if (ioctl((int)fd, TIOCSWINSZ, &ws) < 0) return io_err("TIOCSWINSZ");
    return io_ok_unit();
}

/* -------------------------------------------------------------------- */
/* unix sockets                                                          */

static int fill_sockaddr(const char *path, struct sockaddr_un *sa) {
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof sa->sun_path) return -1;
    memset(sa, 0, sizeof *sa);
    sa->sun_family = AF_UNIX;
    memcpy(sa->sun_path, path, len + 1);
    return 0;
}

/* linger_unix_listen : @& String -> IO UInt32  (caller unlinks stale paths) */
LEAN_EXPORT lean_obj_res linger_unix_listen(b_lean_obj_arg path) {
    struct sockaddr_un sa;
    if (fill_sockaddr(lean_string_cstr(path), &sa) < 0)
        return io_msg("listen: socket path empty or too long");
    int fd = unix_socket_cloexec();
    if (fd < 0) return io_err("socket");
    if (bind(fd, (struct sockaddr *)&sa, sizeof sa) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("bind", e);
    }
    if (listen(fd, 64) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("listen", e);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* linger_socket_pair : IO UInt64  a connected pair of Unix stream sockets, both close-on-exec
 * and blocking: the first descriptor in the low 32 bits, the second in the high ones. */
LEAN_EXPORT lean_obj_res linger_socket_pair(void) {
    int fds[2];
#if LINGER_HAVE_SOCK_CLOEXEC
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, fds) < 0) return io_err("socketpair");
#else
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, fds) < 0) return io_err("socketpair");
    if (fcntl(fds[0], F_SETFD, FD_CLOEXEC) < 0 || fcntl(fds[1], F_SETFD, FD_CLOEXEC) < 0) {
        int e = errno;
        close(fds[0]);
        close(fds[1]);
        return io_err_code("fcntl(FD_CLOEXEC)", e);
    }
#endif
    uint64_t packed = (uint64_t)(uint32_t)fds[0] | ((uint64_t)(uint32_t)fds[1] << 32);
    return lean_io_result_mk_ok(lean_box_uint64(packed));
}

/* A datagram socket, close-on-exec and nonblocking. */
static int dgram_socket(void) {
    int fd = socket(AF_UNIX, SOCK_DGRAM, 0);
    if (fd >= 0 && (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0 || set_nonblock(fd) < 0)) {
        int e = errno;
        close(fd);
        errno = e;
        return -1;
    }
    return fd;
}

/* linger_dgram_bind : @& String -> IO UInt32
 * A datagram socket bound at path, close-on-exec and nonblocking, for a
 * program's readiness notifications, which read(2) takes one datagram at a
 * time (caller unlinks stale paths). */
LEAN_EXPORT lean_obj_res linger_dgram_bind(b_lean_obj_arg path) {
    struct sockaddr_un sa;
    if (fill_sockaddr(lean_string_cstr(path), &sa) < 0)
        return io_msg("bind: socket path empty or too long");
    int fd = dgram_socket();
    if (fd < 0) return io_err("socket");
    if (bind(fd, (struct sockaddr *)&sa, sizeof sa) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("bind", e);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* linger_dgram_send : @& String -> @& ByteArray -> IO Int64
 * Send bytes as one datagram to the socket at path: the bytes sent, or
 * -errno, EAGAIN when its queue is full. */
LEAN_EXPORT lean_obj_res linger_dgram_send(b_lean_obj_arg path, b_lean_obj_arg bytes) {
    struct sockaddr_un sa;
    if (fill_sockaddr(lean_string_cstr(path), &sa) < 0)
        return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)-ENAMETOOLONG));
    int fd = dgram_socket();
    if (fd < 0) return io_err("socket");
    ssize_t n;
    do {
        n = sendto(fd, lean_sarray_cptr(bytes), lean_sarray_size(bytes), 0,
                   (struct sockaddr *)&sa, sizeof sa);
    } while (n < 0 && errno == EINTR);
    int64_t r = n < 0 ? -(int64_t)errno : (int64_t)n;
    close(fd);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

/* A connected descriptor (Except.ok), or why a connect connected none (Except.error): 0 when a
 * process listens there and its queue of connections is full, which a nonblocking connect reports
 * at once on Linux (EAGAIN, and EWOULDBLOCK), 1 when none listens there (ECONNREFUSED), which XNU
 * also reports of a full queue, 2 when nothing is at the path (ENOENT) and 3 for any other, an
 * over-long path's included, so that the Lean side reads no errno number, which differs by
 * platform (Os.Connect.Failure). */
static lean_obj_res connected_or_why(int fd, int code) {
    if (fd >= 0) {
        lean_object *ok = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(ok, 0, lean_box_uint32((uint32_t)fd));
        return lean_io_result_mk_ok(ok);
    }
    uint8_t why = (code == EAGAIN || code == EWOULDBLOCK) ? 0
        : code == ECONNREFUSED ? 1
        : code == ENOENT ? 2 : 3;
    lean_object *err = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(err, 0, lean_box(why));
    return lean_io_result_mk_ok(err);
}

/* linger_unix_connect : @& String -> Bool -> IO (Except UInt8 UInt32)
 * Connect to the Unix stream socket at path, close-on-exec (connected_or_why), nonblocking with
 * `nonblocking`, so that a full queue fails at once and a connected descriptor stays
 * nonblocking. EINTR is retried; failing to create or configure the socket throws. */
LEAN_EXPORT lean_obj_res linger_unix_connect(b_lean_obj_arg path, uint8_t nonblocking) {
    struct sockaddr_un sa;
    if (fill_sockaddr(lean_string_cstr(path), &sa) < 0)
        return connected_or_why(-1, ENAMETOOLONG);
    int fd = unix_socket_cloexec();
    if (fd < 0) return io_err("socket");
    if (nonblocking && set_nonblock(fd) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("fcntl(O_NONBLOCK)", e);
    }
    int r;
    do { r = connect(fd, (struct sockaddr *)&sa, sizeof sa); }
    while (r < 0 && errno == EINTR);
    if (r < 0) {
        int e = errno;
        close(fd);
        return connected_or_why(-1, e);
    }
    return connected_or_why(fd, 0);
}

/* linger_accept : UInt32 -> IO Int64
 * >=0: connection fd. -1: nothing to accept (EAGAIN -- listen fd is
 * nonblocking to close the poll/accept race). EINTR retried. */
LEAN_EXPORT lean_obj_res linger_accept(uint32_t fd) {
    int c;
    do { c = accept_cloexec((int)fd); }
    while (c < 0 && errno == EINTR);
    if (c < 0) {
        if (errno == EAGAIN || errno == EWOULDBLOCK || errno == ECONNABORTED)
            return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)-1));
        return io_err("accept");
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)c));
}

/* linger_peer_cred : UInt32 -> IO (UInt32 × UInt32)
 * The process at the other end of the Unix stream connection fd and its effective user, as the
 * kernel recorded them when that end listened or connected, so for a connection to a listener
 * the process that called listen(2) and its user then: SO_PEERCRED on Linux, LOCAL_PEERPID and
 * getpeereid(3) on macOS (untested here: no macOS host runs the suites). Fails with errno when
 * the kernel cannot tell, as for a descriptor that is no such connection. Lean core reads no
 * socket option. */
LEAN_EXPORT lean_obj_res linger_peer_cred(uint32_t fd) {
#ifdef __APPLE__
    pid_t pid = 0;
    socklen_t len = sizeof pid;
    if (getsockopt((int)fd, SOL_LOCAL, LOCAL_PEERPID, &pid, &len) < 0)
        return io_err("getsockopt(LOCAL_PEERPID)");
    uid_t uid;
    gid_t gid;
    if (getpeereid((int)fd, &uid, &gid) < 0) return io_err("getpeereid");
#else
    struct ucred cred;
    socklen_t len = sizeof cred;
    if (getsockopt((int)fd, SOL_SOCKET, SO_PEERCRED, &cred, &len) < 0)
        return io_err("getsockopt(SO_PEERCRED)");
    pid_t pid = cred.pid;
    uid_t uid = cred.uid;
#endif
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)pid));
    lean_ctor_set(pair, 1, lean_box_uint32((uint32_t)uid));
    return lean_io_result_mk_ok(pair);
}

/* linger_flock : @& String -> UInt32 -> IO Int64
 * Exclusive, non-blocking lock on the file at `path`, created with the mode
 * `mode` if missing and given exactly that mode (fchmod), as linger_open_file
 * gives one. Returns the held fd (>= 0) or -1 if someone else holds it.
 *
 * flock, not an O_EXCL/mkdir lock file: the kernel releases it when the
 * holder dies or the fd closes, so a SIGKILLed or power-cut daemon
 * leaves nothing stale behind and no staleness timeout has to be
 * invented. The caller must keep the fd open for as long as it wants
 * the lock. The lock is the inode's, not the path's: a holder may unlink
 * the file, after which another process creates and locks a fresh one, so
 * a caller that wants the path's lock checks, once it holds this one, that
 * the path still names the file it locked (linger_names_held). */
LEAN_EXPORT lean_obj_res linger_flock(b_lean_obj_arg path, uint32_t mode) {
    int fd = open(lean_string_cstr(path), O_RDWR | O_CREAT | O_CLOEXEC, (mode_t)mode);
    if (fd < 0) return io_err("open(lockfile)");
    if (fchmod(fd, (mode_t)mode) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("fchmod(lockfile)", e);
    }
    int r;
    do { r = flock(fd, LOCK_EX | LOCK_NB); } while (r < 0 && errno == EINTR);
    if (r < 0) {
        int e = errno;
        close(fd);
        if (e == EWOULDBLOCK) return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)-1));
        return io_err_code("flock", e);
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(int64_t)fd));
}

/* linger_names_held : UInt32 -> @& String -> IO Bool
 * Whether `path` names the file `fd` holds open: fstat(fd) and stat(path)
 * report the same device and inode. A path that names nothing (ENOENT,
 * ENOTDIR) names another file; any other failure is an error. */
LEAN_EXPORT lean_obj_res linger_names_held(uint32_t fd, b_lean_obj_arg path) {
    struct stat held, named;
    if (fstat((int)fd, &held) < 0) return io_err("fstat(lock)");
    if (stat(lean_string_cstr(path), &named) < 0) {
        if (errno == ENOENT || errno == ENOTDIR) return lean_io_result_mk_ok(lean_box(0));
        return io_err("stat(lock)");
    }
    int same = held.st_dev == named.st_dev && held.st_ino == named.st_ino;
    return lean_io_result_mk_ok(lean_box(same ? 1 : 0));
}

/* -------------------------------------------------------------------- */
/* files and directories with a mode                                     */

/* linger_open_file : @& String -> UInt32 -> Bool -> IO UInt32
 * The file at `path`, open for writing and empty, with exactly the mode
 * `mode`: open(2) creates it with that mode, which the umask may narrow and
 * never widen, so it is never open to more than `mode` allows, or empties the
 * one there, and fchmod(2) then gives it the mode whole, before a byte goes
 * in. With `fresh`, O_EXCL: a file already there is an error (EEXIST), and
 * keeps its mode and its bytes. Returns the fd (close-on-exec), which the
 * caller writes and closes, so what it writes reaches the file this opened, a
 * FIFO's reader included. EINTR is retried: an open of a FIFO waits for its
 * reader. */
LEAN_EXPORT lean_obj_res linger_open_file(b_lean_obj_arg path, uint32_t mode, uint8_t fresh) {
    int fd;
    do {
        fd = open(lean_string_cstr(path),
                  O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC | (fresh ? O_EXCL : 0), (mode_t)mode);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) return io_err("open(file)");
    if (fchmod(fd, (mode_t)mode) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("fchmod(file)", e);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* linger_make_dir : @& String -> UInt32 -> IO Bool
 * mkdir(2) at `path` with the mode `mode`, which the umask may narrow and
 * never widen, then chmod(2) to give it the mode whole: true once made; false
 * when something is already there (EEXIST), which keeps its mode. */
LEAN_EXPORT lean_obj_res linger_make_dir(b_lean_obj_arg path, uint32_t mode) {
    const char *p = lean_string_cstr(path);
    if (mkdir(p, (mode_t)mode) < 0) {
        if (errno == EEXIST) return lean_io_result_mk_ok(lean_box(0));
        return io_err("mkdir");
    }
    if (chmod(p, (mode_t)mode) < 0) return io_err("chmod(dir)");
    return lean_io_result_mk_ok(lean_box(1));
}

/* Why no directory is open (Except.error): its kind and the OS's words for it. */
static lean_obj_res dir_refused(uint8_t why, int code) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(why));
    lean_ctor_set(pair, 1, lean_mk_string(strerror(code)));
    lean_object *refused = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(refused, 0, pair);
    return lean_io_result_mk_ok(refused);
}

/* linger_open_dir : @& String -> Bool -> IO (Except (UInt8 × String) (UInt32 × UInt32 × UInt32))
 * The directory at `path`, open read-only as one (O_DIRECTORY) and close-on-exec, through a link
 * at the path's last name only with `follow` (O_NOFOLLOW otherwise), and what fstat(2) reports of
 * the directory the descriptor holds (Except.ok): the descriptor, the user that owns that
 * directory and its mode bits (07777), so that a caller judges the directory it holds, whatever
 * the path names by then. Or why none is open (Except.error): 0 when nothing is at the path
 * (ENOENT), 1 when a link is, which is not followed, 2 when anything else that is not a directory
 * is (ENOTDIR, and ELOOP when following), and 3 for any other failure, each with the OS's words.
 * Without `follow`, Linux answers ENOTDIR and macOS ELOOP for a link, so lstat(2) of the path
 * tells a link from anything else: it only names the failure, which opens nothing either way.
 * O_NONBLOCK keeps the open from waiting, as on a FIFO, which O_DIRECTORY refuses. EINTR is
 * retried. */
LEAN_EXPORT lean_obj_res linger_open_dir(b_lean_obj_arg path, uint8_t follow) {
    const char *p = lean_string_cstr(path);
    int fd;
    do {
        fd = open(p, O_RDONLY | O_DIRECTORY | O_NONBLOCK | O_CLOEXEC | (follow ? 0 : O_NOFOLLOW));
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        int e = errno;
        struct stat named;
        if (e == ENOENT) return dir_refused(0, e);
        if (e != ENOTDIR && e != ELOOP) return dir_refused(3, e);
        int link = !follow && lstat(p, &named) == 0 && S_ISLNK(named.st_mode);
        return dir_refused(link ? 1 : 2, e);
    }
    struct stat held;
    if (fstat(fd, &held) < 0) {
        int e = errno;
        close(fd);
        return io_err_code("fstat(dir)", e);
    }
    lean_object *found = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(found, 0, lean_box_uint32((uint32_t)held.st_uid));
    lean_ctor_set(found, 1, lean_box_uint32((uint32_t)(held.st_mode & 07777)));
    lean_object *opened = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(opened, 0, lean_box_uint32((uint32_t)fd));
    lean_ctor_set(opened, 1, found);
    lean_object *ok = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(ok, 0, opened);
    return lean_io_result_mk_ok(ok);
}

/* linger_list_dir : @& String -> IO (Except (UInt8 × String) (Array String))
 * The name of each entry of the directory at `path`, `.` and `..` aside, in the order readdir(3)
 * gives them (Except.ok), or why this tells none (Except.error): 0 when nothing is at the path
 * (ENOENT, of open(2)), and 1 for any other failure, of open(2), fdopendir(3) or a readdir(3)
 * partway, each with the OS's words. readdir(3) returns NULL both at the end of the directory and
 * on a failure, and sets errno only on a failure, as POSIX specifies, so errno is cleared before
 * each call and read after one that returns NULL: a listing that failed partway, with EIO or
 * ESTALE, is a failure, never the names it read before, as Lean's own listing reports it. A name
 * that is not UTF-8 is read with U+FFFD for each byte that is not, as Lean's runtime makes every
 * string, and names no session's file. The directory is opened close-on-exec, retried on EINTR. */
LEAN_EXPORT lean_obj_res linger_list_dir(b_lean_obj_arg path) {
    int fd;
    do {
        fd = open(lean_string_cstr(path), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        int e = errno;
        return dir_refused(e == ENOENT ? 0 : 1, e);
    }
    DIR *dir = fdopendir(fd);
    if (dir == NULL) {
        int e = errno;
        close(fd);
        return dir_refused(1, e);
    }
    lean_object *names = lean_mk_empty_array();
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(dir);
        if (entry == NULL) {
            int e = errno;
            if (e != 0) {
                closedir(dir);
                lean_dec(names);
                return dir_refused(1, e);
            }
            break;
        }
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0) continue;
        names = lean_array_push(names, lean_mk_string(entry->d_name));
    }
    closedir(dir);
    lean_object *ok = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(ok, 0, names);
    return lean_io_result_mk_ok(ok);
}

/* linger_fchmod : UInt32 -> UInt32 -> IO Unit
 * Give the file the descriptor `fd` holds open exactly the mode `mode`, fchmod(2): the file it
 * holds, whatever its path names by then. */
LEAN_EXPORT lean_obj_res linger_fchmod(uint32_t fd, uint32_t mode) {
    if (fchmod((int)fd, (mode_t)mode) < 0) return io_err("fchmod");
    return io_ok_unit();
}

/* -------------------------------------------------------------------- */
/* durability                                                            */

/* linger_fsync_path : @& String -> Bool -> IO Bool
 * Open `path` read-only (with `directory`, as a directory: O_DIRECTORY),
 * flush it to the device and close it: true once flushed. O_NONBLOCK keeps
 * the open from waiting for a writer when the path is a FIFO, which fsync
 * then refuses (EINVAL). fsync(2) on macOS hands the data to the drive and
 * stops there, so the drive's own cache can still lose it on power loss;
 * fcntl(F_FULLFSYNC) asks the drive to write that cache too. A file system
 * that does not offer it (an SMB mount answers ENOTSUP) gets fsync. A file
 * system that cannot flush a directory at all answers EINVAL, as some
 * network and FUSE ones do: false, since nothing more can be asked of it.
 * EINTR is retried; any other flush error is reported, never retried, since
 * the kernel may drop the pages it failed to write. */
LEAN_EXPORT lean_obj_res linger_fsync_path(b_lean_obj_arg path, uint8_t directory) {
    int fd;
    do {
        fd = open(lean_string_cstr(path),
                  O_RDONLY | O_NONBLOCK | O_CLOEXEC | (directory ? O_DIRECTORY : 0));
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) return io_err("open(fsync)");
    int r = -1;
#ifdef __APPLE__
    do { r = fcntl(fd, F_FULLFSYNC); } while (r < 0 && errno == EINTR);
    if (r < 0 && (errno == ENOTSUP || errno == ENOTTY))
#endif
    {
        do { r = fsync(fd); } while (r < 0 && errno == EINTR);
    }
    int e = errno;
    close(fd);
    if (r == 0) return lean_io_result_mk_ok(lean_box(1));
    if (directory && e == EINVAL) return lean_io_result_mk_ok(lean_box(0));
    return io_err_code("fsync", e);
}

/* -------------------------------------------------------------------- */
/* names placed without replacing                                        */

/* linger_rename_new : @& String -> @& String -> IO Bool
 * Rename `src` to `dst` in one step, only while `dst` names nothing:
 * renameat2(RENAME_NOREPLACE) on Linux, renamex_np(RENAME_EXCL) on macOS.
 * true once renamed, false when `dst` already names something (EEXIST). A
 * file system that cannot rename without replacing answers EINVAL on Linux
 * and ENOTSUP on macOS, an error like any other, never a plain rename. */
LEAN_EXPORT lean_obj_res linger_rename_new(b_lean_obj_arg src, b_lean_obj_arg dst) {
#ifdef __APPLE__
    int r = renamex_np(lean_string_cstr(src), lean_string_cstr(dst), RENAME_EXCL);
#else
    long r = syscall(SYS_renameat2, AT_FDCWD, lean_string_cstr(src), AT_FDCWD,
                     lean_string_cstr(dst), RENAME_NOREPLACE);
#endif
    if (r == 0) return lean_io_result_mk_ok(lean_box(1));
    if (errno == EEXIST) return lean_io_result_mk_ok(lean_box(0));
    return io_err("rename(no replace)");
}

/* linger_set_times : @& String -> Bool -> UInt64 -> IO Bool
 * Set the access and modification times of the entry at `path`, a link itself and not what it
 * names (AT_SYMLINK_NOFOLLOW), to `seconds` since the epoch, or to now with `now`; its status
 * change time becomes now. true once set, false when the path names nothing (ENOENT). */
LEAN_EXPORT lean_obj_res linger_set_times(b_lean_obj_arg path, uint8_t now, uint64_t seconds) {
    struct timespec times[2];
    times[0].tv_sec = (time_t)seconds;
    times[0].tv_nsec = 0;
    times[1] = times[0];
    if (utimensat(AT_FDCWD, lean_string_cstr(path), now ? NULL : times, AT_SYMLINK_NOFOLLOW) == 0)
        return lean_io_result_mk_ok(lean_box(1));
    if (errno == ENOENT) return lean_io_result_mk_ok(lean_box(0));
    return io_err("utimensat");
}

/* -------------------------------------------------------------------- */
/* processes                                                             */

/* linger_kill : UInt32 -> UInt32 -> IO Unit  (ESRCH is not an error) */
LEAN_EXPORT lean_obj_res linger_kill(uint32_t pid, uint32_t sig) {
    if (kill((pid_t)pid, (int)sig) < 0 && errno != ESRCH) return io_err("kill");
    return io_ok_unit();
}

/* linger_kill_group : UInt32 -> UInt32 -> IO Bool
 * kill(-pgid, sig): sig to every process of the process group pgid. False when the group has
 * no process left (ESRCH). A pgid of 0 or 1 never arrives (Os.Shell.signalGroup): -1 would
 * signal every process the user may signal, and 0 the caller's own group. */
LEAN_EXPORT lean_obj_res linger_kill_group(uint32_t pgid, uint32_t sig) {
    if (pgid <= 1 || pgid > 0x7FFFFFFF) return io_msg("kill_group: not a process group");
    if (kill(-(pid_t)pgid, (int)sig) == 0) return lean_io_result_mk_ok(lean_box(1));
    if (errno == ESRCH) return lean_io_result_mk_ok(lean_box(0));
    return io_err("kill(-pgid)");
}

/* linger_alive : UInt32 -> IO Bool  (kill(pid, 0)) */
LEAN_EXPORT lean_obj_res linger_alive(uint32_t pid) {
    int r = kill((pid_t)pid, 0);
    return lean_io_result_mk_ok(lean_box(r == 0 ? 1 : 0));
}

/* linger_waitpid_nohang : UInt32 -> Bool -> IO Int64
 * -1: the requested child is still running. -2: not our child or already
 * reaped (ECHILD -- the caller then asks linger_alive). 0..255: the exit
 * code; 256+sig: killed by signal sig. The two ranges keep an exit code
 * apart from a signal (Os.Shell.reapNohang). An ended child is
 * reaped unless keep is set; with keep it stays waitable, so its zombie
 * holds its pid (WNOWAIT).
 *
 * waitid, not waitpid, because only waitid can leave the zombie. With
 * WNOHANG and nothing to report it returns 0 and leaves si_pid as the
 * caller set it, hence the zeroed siginfo. There is no fourth outcome to
 * report: the only other errno waitid can set here is EINVAL for bad
 * options, and the options are constant. Selectors (pid 0, negative pid_t)
 * never arrive -- Os.Shell.checkPid rejects them -- so a failure
 * that is not ECHILD is answered -2 rather than "running", which degrades
 * to a liveness probe instead of waiting forever on a child that cannot
 * be reaped. */
LEAN_EXPORT lean_obj_res linger_waitpid_nohang(uint32_t pid, uint8_t keep) {
    siginfo_t info;
    memset(&info, 0, sizeof info);
    int r;
    do { r = waitid(P_PID, (id_t)pid, &info, WEXITED | WNOHANG | (keep ? WNOWAIT : 0)); }
    while (r < 0 && errno == EINTR);
    int64_t out;
    if (r < 0) {
        out = -2;
    } else if (info.si_pid == 0) {
        out = -1;
    } else if (info.si_code == CLD_EXITED) {
        out = info.si_status & 0xFF;
    } else if (info.si_code == CLD_KILLED || info.si_code == CLD_DUMPED) {
        out = 256 + info.si_status;
    } else {
        out = -1; /* WEXITED only: no other state change is reported */
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)out));
}

/* The write end of the pipe linger_signal_pipe makes, for its handler: set once, before the
 * handlers are installed, and never changed after. */
static volatile sig_atomic_t signal_write = -1;

/* Write a signal's byte to the pipe, unless the pipe already holds one of its kind that nobody
 * has read, so that a poll() waiting on the read end wakes and learns which, in the order they
 * came: 0 for SIGCHLD, a child's end, and the signal's own number otherwise. The pipe then holds
 * at most five bytes, one of each kind, however many signals come with no reader, and a write
 * never meets a full pipe. A write that fails, as one to a closed read end does (the Lean runtime
 * ignores SIGPIPE, so it fails with EPIPE), clears the flag it set, so the next signal of its kind
 * writes again; there is no reader left to lose anything. The handler restores errno for the code
 * the signal interrupted. */
static void on_signal(int sig) {
    int saved = errno;
    size_t k = piped_kind(sig);
    if (k < piped_count && atomic_exchange(&piped_pending[k], 1) == 0) {
        unsigned char byte = piped_byte(sig);
        if (write((int)signal_write, &byte, 1) != 1) atomic_store(&piped_pending[k], 0);
    }
    errno = saved;
}

/* A failure of linger_signal_pipe to make its pipe: the five signals the pipe carries get their
 * default actions back, which the process may have set aside, as a job a shell starts with `&`
 * ignores SIGINT and SIGQUIT, linger_ignore_sighup ignores SIGHUP and a process may inherit
 * SIGCHLD ignored, which has the kernel reap its children unread, and only then are they
 * unblocked (unblock_piped), as linger_exec_image blocked them, so that a process left without
 * handlers is stopped by the four stop signals as any process is, one that came while they were
 * blocked included, and reads how each child ended, and `err` is returned. A failure to adopt a
 * pipe does not come here: it leaves them as they are, blocked, for the pipe its caller makes
 * next, whose handlers then hear a signal that came meanwhile. */
static lean_obj_res signal_pipe_failed(lean_obj_res err) {
    struct sigaction dfl;
    memset(&dfl, 0, sizeof dfl);
    dfl.sa_handler = SIG_DFL;
    sigemptyset(&dfl.sa_mask);
    for (size_t i = 0; i < sizeof piped_signals / sizeof piped_signals[0]; i++)
        sigaction(piped_signals[i], &dfl, NULL);
    unblock_piped();
    return err;
}

/* What an adopted pipe holds that the previous image's handlers wrote and nobody read, which a
 * build that wrote one byte per signal may have left any number of, of each kind: it is read out
 * and put back, the first byte of each kind alone, in the order they came, each with its kind's
 * flag set, as this image's handler would have left it, so that the pipe holds at most one byte of
 * each kind and the next signal of a kind it holds writes none until a read takes it. It runs
 * before this image installs its handlers, so none writes meanwhile. A byte no handler writes is
 * dropped. */
static void adopt_held(int read_end, int write_end) {
    unsigned char kept[piped_count];
    size_t held = 0;
    unsigned char buf[256];
    for (;;) {
        ssize_t n = read(read_end, buf, sizeof buf);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        for (ssize_t i = 0; i < n; i++) {
            size_t k = byte_kind(buf[i]);
            if (k < piped_count && atomic_exchange(&piped_pending[k], 1) == 0)
                kept[held++] = buf[i];
        }
    }
    if (held > 0 && write(write_end, kept, held) != (ssize_t)held)
        for (size_t i = 0; i < held; i++) atomic_store(&piped_pending[byte_kind(kept[i])], 0);
}

/* linger_signal_pipe : UInt32 -> UInt32 -> IO UInt64
 * A pipe this process's handlers for SIGCHLD and for SIGHUP, SIGINT, SIGQUIT and SIGTERM write
 * a byte to for each kind of signal that came since the last read (on_signal): 0 when a child
 * ends, else the signal's number. Returns write<<32 | read.
 * With `adopt_read` and `adopt_write` both 0xFFFFFFFF it makes the pipe, both ends nonblocking
 * and close on exec, so a program the daemon starts inherits neither, and a handler ends at exec;
 * otherwise it adopts the pipe whose ends those are, as an image linger_exec_image started
 * inherits it, with the bytes the previous image's handlers wrote and nobody read, at most one of
 * each kind once it has adopted them (adopt_held), and makes both ends nonblocking. poll() cannot
 * wait for a process or a signal and Lean core has no pipe, so a daemon that sleeps until
 * something happens needs this to hear its program end and the system stop it. Call it once,
 * before starting the program: it installs the process's handlers for these five signals, then
 * unblocks them (unblock_piped), as linger_exec_image blocked them, so one that came meanwhile is
 * delivered: on Linux before this returns, on macOS with the next signal the process takes. A
 * handler runs on whichever thread the kernel hands its signal to, the process's first thread,
 * which runs no Lean code, among them: the flags keep the pipe to one byte of each kind whichever
 * thread writes it, and a read loses none to a handler that runs during it (linger_signal_read).
 * SA_NOCLDSTOP: a stop is no end; SA_RESTART: read and write resume after a signal (poll still
 * returns EINTR, which linger_poll reports as no event, and the next poll sees the byte). When a
 * handler cannot be installed, the ones already installed are put back as they were, a pipe it
 * made is closed, and it fails. When it fails to make a pipe, it gives the five signals their
 * default actions, whatever the process inherited or set, and unblocks them all the same
 * (signal_pipe_failed), so each stop signal stops the process and each child's end waits for a
 * reap; when it fails to adopt one, it leaves them as they were, blocked after an exec, so a
 * signal that comes before the caller's own pipe waits for that pipe's handlers. */
LEAN_EXPORT lean_obj_res linger_signal_pipe(uint32_t adopt_read, uint32_t adopt_write) {
    int fds[2];
    int made = adopt_read == 0xFFFFFFFFu && adopt_write == 0xFFFFFFFFu;
    if (made) {
        if (pipe(fds) < 0) return signal_pipe_failed(io_err("pipe"));
        for (int i = 0; i < 2; i++) {
            if (fcntl(fds[i], F_SETFD, FD_CLOEXEC) < 0 || set_nonblock(fds[i]) < 0) {
                int e = errno;
                close(fds[0]);
                close(fds[1]);
                return signal_pipe_failed(io_err_code("fcntl", e));
            }
        }
        /* a pipe of its own holds nothing yet, whatever a pipe it failed to adopt left set */
        for (size_t k = 0; k < piped_count; k++) atomic_store(&piped_pending[k], 0);
    } else {
        fds[0] = (int)adopt_read;
        fds[1] = (int)adopt_write;
        if (fcntl(fds[0], F_SETFD, FD_CLOEXEC) < 0 || fcntl(fds[1], F_SETFD, FD_CLOEXEC) < 0 ||
            set_nonblock(fds[0]) < 0 || set_nonblock(fds[1]) < 0)
            return io_err("fcntl(adopted signal pipe)");
        adopt_held(fds[0], fds[1]);
    }
    signal_write = fds[1];
    enum { count = sizeof piped_signals / sizeof piped_signals[0] };
    struct sigaction before[count];
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigemptyset(&sa.sa_mask);
    for (int i = 0; i < count; i++) {
        int sig = piped_signals[i];
        sa.sa_flags = sig == SIGCHLD ? SA_RESTART | SA_NOCLDSTOP : SA_RESTART;
        if (sigaction(sig, &sa, &before[i]) < 0) {
            int e = errno;
            /* put back what this replaced before the pipe goes, so no handler writes to a
             * descriptor number the process reuses */
            while (i-- > 0) sigaction(piped_signals[i], &before[i], NULL);
            signal_write = -1;
            if (made) {
                close(fds[0]);
                close(fds[1]);
            }
            lean_obj_res err = io_err_code("sigaction", e);
            return made ? signal_pipe_failed(err) : err;
        }
    }
    unblock_piped();
    return lean_io_result_mk_ok(
        lean_box_uint64(((uint64_t)(uint32_t)fds[1] << 32) | (uint64_t)(uint32_t)fds[0]));
}

/* linger_signal_read : UInt32 -> IO ByteArray
 * What the signal pipe's read end `fd` holds, without waiting, since its ends are nonblocking: its
 * bytes, in the order they came, and none when it holds none; then the flag of each kind among
 * them is cleared, so that the next signal of that kind writes its byte again. Clearing after the
 * read, and never before, loses no kind: a signal that comes between the two finds its flag still
 * set and writes nothing, and the caller acts on the byte it read, once this returns, as it would
 * on that signal, as a waitpid after it finds a child that ended meanwhile. EINTR is retried; a
 * read that fails otherwise throws. */
LEAN_EXPORT lean_obj_res linger_signal_read(uint32_t fd) {
    unsigned char buf[64];
    size_t got = 0;
    for (;;) {
        ssize_t n = read((int)fd, buf + got, sizeof buf - got);
        if (n > 0) {
            got += (size_t)n;
            if (got == sizeof buf) break;
            continue;
        }
        if (n < 0 && errno == EINTR) continue;
        if (n < 0 && errno != EAGAIN && errno != EWOULDBLOCK) return io_err("read(signal pipe)");
        break;
    }
    for (size_t i = 0; i < got; i++) {
        size_t k = byte_kind(buf[i]);
        if (k < piped_count) atomic_store(&piped_pending[k], 0);
    }
    lean_object *arr = lean_alloc_sarray(1, got, got);
    memcpy(lean_sarray_cptr(arr), buf, got);
    return lean_io_result_mk_ok(arr);
}

/* linger_exec_image : @& String -> @& Array String -> @& Array UInt32 -> IO Unit
 * Replace this process's image with the program at `prog`, by execve, with `args` after it as
 * its words and this process's environment. execve keeps the process's id, its children and
 * every descriptor not marked close-on-exec: each of `keep` is unmarked first, so it stays open
 * at its number. The signals the signal pipe carries are blocked in the calling thread first
 * (block_piped), whose mask the new image begins with, every thread of it, so one that comes
 * before the new image installs its handlers waits for them, pending, which the exec keeps,
 * instead of taking its default action (linger_signal_pipe unblocks them); until the exec ends
 * them, the image's other threads take them as before, and their handlers write to the pipe the
 * new image adopts. Returns only when the exec fails: it then marks close-on-exec again on each of
 * `keep` it unmarked, puts the mask back as it was, and fails with execve's errno, so the image
 * carries on as it was. */
LEAN_EXPORT lean_obj_res linger_exec_image(b_lean_obj_arg prog, b_lean_obj_arg args,
                                         b_lean_obj_arg keep) {
    char **argv = exec_argv(prog, args);
    if (!argv) return io_msg("exec: out of memory");
    size_t n = lean_array_size(keep);
    int *cleared = calloc(n + 1, sizeof(int));
    if (!cleared) {
        free(argv);
        return io_msg("exec: out of memory");
    }
    sigset_t before;
    pthread_sigmask(SIG_SETMASK, NULL, &before);
    block_piped();
    int e = 0;
    size_t done = 0;
    for (; done < n; done++) {
        int fd = (int)lean_unbox_uint32(lean_array_get_core(keep, done));
        int flags = fcntl(fd, F_GETFD);
        if (flags < 0 || fcntl(fd, F_SETFD, flags & ~FD_CLOEXEC) < 0) {
            e = errno;
            break;
        }
        cleared[done] = flags & FD_CLOEXEC;
    }
    extern char **environ;
    if (!e) {
        execve(lean_string_cstr(prog), argv, environ);
        e = errno;
    }
    for (size_t i = 0; i < done; i++) {
        int fd = (int)lean_unbox_uint32(lean_array_get_core(keep, i));
        if (cleared[i]) fcntl(fd, F_SETFD, FD_CLOEXEC);
    }
    pthread_sigmask(SIG_SETMASK, &before, NULL);
    free(cleared);
    free(argv);
    return io_err_code("execve", e);
}

/* linger_exec_fd : UInt32 -> @& String -> @& Array String -> IO Unit
 * Replace this process's image with the program the descriptor fd holds open, by fexecve(3),
 * with `name` as its first word, `args` after it and this process's environment. The exec keeps
 * the process's id, the calling thread's signal mask and every descriptor not marked
 * close-on-exec; fd itself may close on exec, as the image of a program, which the kernel opens
 * before it closes those, needs no path. Returns only when the exec fails, with its errno. macOS
 * has no image of a process to open, and fails with ENOSYS. */
LEAN_EXPORT lean_obj_res linger_exec_fd(uint32_t fd, b_lean_obj_arg name, b_lean_obj_arg args) {
#ifdef __APPLE__
    (void)fd;
    (void)name;
    (void)args;
    return io_err_code("fexecve", ENOSYS);
#else
    char **argv = exec_argv(name, args);
    if (!argv) return io_msg("exec: out of memory");
    extern char **environ;
    fexecve((int)fd, argv, environ);
    int e = errno;
    free(argv);
    return io_err_code("fexecve", e);
#endif
}

/* linger_signal_session : UInt32 -> UInt32 -> IO UInt32
 * Send sig (0 only tests) to every process whose session id is sid, other
 * than sid itself, and return how many it reached. Processes of another
 * user are not reached, and a failed listing throws.
 *
 * The caller keeps the session's leader, its child, unreaped meanwhile:
 * the zombie holds the pid that is the session's id, so no other session
 * can take that id. On Linux each process is pinned with a pidfd before
 * its session is read, so a pid that its process gave up and another took
 * between the read and the signal is never signalled; a kernel without
 * pidfds (before 5.3) falls back to getsid then kill, like macOS, where
 * that window remains. */
LEAN_EXPORT lean_obj_res linger_signal_session(uint32_t sid, uint32_t sig) {
    uint32_t reached = 0;
#ifdef __APPLE__
    int cap = proc_listallpids(NULL, 0);
    if (cap < 0) return io_err("proc_listallpids");
    cap += 64; /* room for processes started since the count */
    pid_t *pids = malloc((size_t)cap * sizeof *pids);
    if (pids == NULL) return io_err("malloc");
    int n = proc_listallpids(pids, cap * (int)sizeof *pids);
    if (n < 0) {
        free(pids);
        return io_err("proc_listallpids");
    }
    for (int i = 0; i < n; i++) {
        if (pids[i] <= 0 || pids[i] == (pid_t)sid || getsid(pids[i]) != (pid_t)sid) continue;
        if (kill(pids[i], (int)sig) == 0) reached++;
    }
    free(pids);
#else
    DIR *dir = opendir("/proc");
    if (dir == NULL) return io_err("opendir(/proc)");
    struct dirent *entry;
    while ((entry = readdir(dir)) != NULL) {
        char *end;
        long pid = strtol(entry->d_name, &end, 10);
        if (end == entry->d_name || *end != '\0' || pid <= 0 || pid == (long)sid) continue;
        /* getsid alone first: it is one cheap syscall per process on the host */
        if (getsid((pid_t)pid) != (pid_t)sid) continue;
        int fd = (int)syscall(SYS_pidfd_open, (pid_t)pid, 0);
        if (fd < 0 && errno == ESRCH) continue;
        /* read again once pinned: the pid may have changed hands since */
        if (fd >= 0 && getsid((pid_t)pid) != (pid_t)sid) {
            close(fd);
            continue;
        }
        long r = fd >= 0 ? syscall(SYS_pidfd_send_signal, fd, (int)sig, NULL, 0)
                         : (long)kill((pid_t)pid, (int)sig);
        if (r == 0) reached++;
        if (fd >= 0) close(fd);
    }
    closedir(dir);
#endif
    return lean_io_result_mk_ok(lean_box_uint32(reached));
}

/* -------------------------------------------------------------------- */
/* process handles                                                       */

/* A descriptor (Except.ok), or why there is none (Except.error): its kind, 0 for a process that
 * has ended (ESRCH, and ENOENT for its /proc entry), 1 for a call this system lacks (ENOSYS), 2
 * for one this process may not make (EPERM, EACCES), 3 for a descriptor the process does not hold
 * (EBADF), 4 for any other, and the OS's words for it, so that the Lean side reads no errno
 * number, which differs by platform. */
static lean_obj_res fd_or_why(long fd, int code) {
    if (fd >= 0) {
        lean_object *ok = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(ok, 0, lean_box_uint32((uint32_t)fd));
        return lean_io_result_mk_ok(ok);
    }
    uint8_t why = (code == ESRCH || code == ENOENT) ? 0
        : code == ENOSYS ? 1
        : (code == EPERM || code == EACCES) ? 2
        : code == EBADF ? 3 : 4;
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(why));
    lean_ctor_set(pair, 1, lean_mk_string(strerror(code)));
    lean_object *err = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(err, 0, pair);
    return lean_io_result_mk_ok(err);
}

/* linger_pidfd_open : UInt32 -> IO (Except (UInt8 × String) UInt32)
 * A pidfd of the process pid, pidfd_open(2): a descriptor, which closes on exec, that refers to
 * that process alone for as long as it is open, so that a signal through it reaches that process
 * or, once it has ended, none, whatever process holds the pid then, and that polls readable once
 * the process has ended. Linux before 5.3 and macOS have none (ENOSYS). */
LEAN_EXPORT lean_obj_res linger_pidfd_open(uint32_t pid) {
#ifdef __APPLE__
    (void)pid;
    return fd_or_why(-1, ENOSYS);
#else
    long fd = syscall(SYS_pidfd_open, (pid_t)pid, 0);
    return fd_or_why(fd, fd < 0 ? errno : 0);
#endif
}

/* linger_pidfd_signal : UInt32 -> UInt32 -> IO Bool
 * pidfd_send_signal(2) of sig, 0 only tests, to the process the pidfd refers to: true once sent,
 * false once that process has ended (ESRCH), whatever process holds its pid then; other failures
 * throw, ENOSYS on macOS among them. */
LEAN_EXPORT lean_obj_res linger_pidfd_signal(uint32_t pidfd, uint32_t sig) {
#ifdef __APPLE__
    (void)pidfd;
    (void)sig;
    return io_err_code("pidfd_send_signal", ENOSYS);
#else
    if (syscall(SYS_pidfd_send_signal, (int)pidfd, (int)sig, NULL, 0) == 0)
        return lean_io_result_mk_ok(lean_box(1));
    if (errno == ESRCH) return lean_io_result_mk_ok(lean_box(0));
    return io_err("pidfd_send_signal");
#endif
}

/* linger_pidfd_getfd : UInt32 -> UInt32 -> IO (Except (UInt8 × String) UInt32)
 * A descriptor in this process, which closes on exec, of the open file that the descriptor fd of
 * the process the pidfd refers to holds, pidfd_getfd(2): the same open file description, so that
 * its offset, its status flags and a flock(2) lock it holds are shared, and the file stays open
 * while either descriptor holds it. The kernel gives one only of a process this one may ptrace:
 * of this user's, and, where Yama's ptrace_scope is 1 or more, of its descendants alone (EPERM);
 * Linux before 5.6 and macOS have none (ENOSYS). */
LEAN_EXPORT lean_obj_res linger_pidfd_getfd(uint32_t pidfd, uint32_t fd) {
#ifdef __APPLE__
    (void)pidfd;
    (void)fd;
    return fd_or_why(-1, ENOSYS);
#else
    long got = syscall(SYS_pidfd_getfd, (int)pidfd, (int)fd, 0);
    return fd_or_why(got, got < 0 ? errno : 0);
#endif
}

/* linger_open_image : UInt32 -> IO (Except (UInt8 × String) UInt32)
 * A read-only descriptor, which closes on exec, of the file the process pid runs, by its link
 * /proc/<pid>/exe, which opens that file even once its path names another file or none. macOS
 * has no /proc (ENOSYS). */
LEAN_EXPORT lean_obj_res linger_open_image(uint32_t pid) {
#ifdef __APPLE__
    (void)pid;
    return fd_or_why(-1, ENOSYS);
#else
    char path[32];
    snprintf(path, sizeof path, "/proc/%u/exe", (unsigned)pid);
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    return fd_or_why(fd, fd < 0 ? errno : 0);
#endif
}

/* -------------------------------------------------------------------- */
/* misc                                                                  */

/* getpid, chmod, both clocks, hostname, stdin tty detection, the
 * full-write loop, a detached start, by /bin/sh, and a terminal's raw
 * mode, by /bin/stty, are Lean/core; see packages/os/Os/WorldCode.lean. */

/* linger_account_home : IO ByteArray
 * The home of the account this process runs as: the pw_dir of the account database's entry for
 * the real user id (getpwuid_r(3) of getuid(2)), its bytes as they are, or none, empty, where the
 * database has no entry for the id or the entry names no home. A buffer too small for the entry
 * (ERANGE) is doubled, up to 1 MiB; any other failure of the lookup throws. */
LEAN_EXPORT lean_obj_res linger_account_home(void) {
    long hint = sysconf(_SC_GETPW_R_SIZE_MAX);
    size_t size = hint > 0 && hint < (1L << 20) ? (size_t)hint : 1024;
    for (;;) {
        char *buf = malloc(size);
        if (!buf) return io_err("malloc");
        struct passwd entry, *found = NULL;
        int r = getpwuid_r(getuid(), &entry, buf, size, &found);
        if (r == ERANGE && size < ((size_t)1 << 20)) {
            free(buf);
            size *= 2;
            continue;
        }
        if (r != 0) {
            free(buf);
            return io_err_code("getpwuid_r", r);
        }
        size_t len = found && found->pw_dir ? strlen(found->pw_dir) : 0;
        lean_object *home = lean_alloc_sarray(1, len, len);
        if (len) memcpy(lean_sarray_cptr(home), found->pw_dir, len);
        free(buf);
        return lean_io_result_mk_ok(home);
    }
}

/* linger_tcgetpgrp : UInt32 -> IO Int64
 * The foreground process group of the terminal open on fd, the session's pty
 * master: tcgetpgrp(3), which reports the group of the terminal's foreground
 * job as the line discipline holds it, or -errno. */
LEAN_EXPORT lean_obj_res linger_tcgetpgrp(uint32_t fd) {
    pid_t g = tcgetpgrp((int)fd);
    int64_t r = g < 0 ? -(int64_t)errno : (int64_t)g;
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

/* linger_tty_echo : UInt32 -> IO Int64
 * Whether the terminal open on fd, a pty master, echoes what is typed: its
 * termios ECHO flag, as the program last set it through its own end, 1 or 0,
 * or -errno. A pty's two ends share one termios. */
LEAN_EXPORT lean_obj_res linger_tty_echo(uint32_t fd) {
    struct termios t;
    int64_t r = tcgetattr((int)fd, &t) < 0 ? -(int64_t)errno : ((t.c_lflag & ECHO) ? 1 : 0);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

/* linger_term_get : UInt32 -> IO ByteArray
 * The terminal settings of fd as tcgetattr(3) reads them, the bytes of its
 * struct termios, which linger_term_set puts back as they were. */
LEAN_EXPORT lean_obj_res linger_term_get(uint32_t fd) {
    struct termios t;
    memset(&t, 0, sizeof t);
    if (tcgetattr((int)fd, &t) < 0) return io_err("tcgetattr");
    lean_object *bytes = lean_alloc_sarray(1, sizeof t, sizeof t);
    memcpy(lean_sarray_cptr(bytes), &t, sizeof t);
    return lean_io_result_mk_ok(bytes);
}

/* linger_term_set : UInt32 -> @& ByteArray -> IO Unit
 * Put back on fd the settings linger_term_get read, at once (TCSANOW): what
 * a program hands its terminal back with, which starts no process and no
 * thread. Bytes that are not one struct termios are refused (EINVAL). */
LEAN_EXPORT lean_obj_res linger_term_set(uint32_t fd, b_lean_obj_arg settings) {
    struct termios t;
    if (lean_sarray_size(settings) != sizeof t) return io_err_code("tcsetattr", EINVAL);
    memcpy(&t, lean_sarray_cptr(settings), sizeof t);
    if (tcsetattr((int)fd, TCSANOW, &t) < 0) return io_err("tcsetattr");
    return io_ok_unit();
}

static void *thread_room_probe(void *arg) { return arg; }

/* linger_thread_room : IO Bool
 * Whether this process can start a thread now: one that returns at once,
 * started and joined. Lean's runtime aborts the process when a task's thread
 * cannot start, so a caller asks first and gives up as an error instead. */
LEAN_EXPORT lean_obj_res linger_thread_room(void) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, thread_room_probe, NULL) != 0)
        return lean_io_result_mk_ok(lean_box(0));
    pthread_join(thread, NULL);
    return lean_io_result_mk_ok(lean_box(1));
}

/* linger_read_link : @& String -> IO String
 * What the symbolic link at path names, whole, as readlink(2) reads it, or
 * "" when there is none to read: no link there (ENOENT, ENOTDIR, EINVAL), as
 * a descriptor's link under /proc once the descriptor has closed, or a target
 * of 4096 bytes or more, which /proc refuses with ENAMETOOLONG and readlink
 * would cut short. Other failures, as EACCES, throw. Lean core reads no link,
 * and Linux names the socket a descriptor holds only by its link,
 * socket:[INODE]. */
LEAN_EXPORT lean_obj_res linger_read_link(b_lean_obj_arg path) {
    char buf[4096];
    ssize_t n = readlink(lean_string_cstr(path), buf, sizeof buf);
    if (n < 0) {
        if (errno == ENOENT || errno == ENOTDIR || errno == EINVAL || errno == ENAMETOOLONG)
            return lean_io_result_mk_ok(lean_mk_string(""));
        return io_err("readlink");
    }
    if ((size_t)n >= sizeof buf) return lean_io_result_mk_ok(lean_mk_string(""));
    return lean_io_result_mk_ok(lean_mk_string_from_bytes(buf, (size_t)n));
}

#ifdef __APPLE__
/* Push "kind" and a space, then the text's len bytes, onto found. */
static lean_object *push_entry(lean_object *found, const char *kind, const char *text, size_t len) {
    char entry[16 + SOCK_MAXADDRLEN];
    size_t k = strlen(kind);
    if (len > sizeof entry - k - 1) len = sizeof entry - k - 1;
    memcpy(entry, kind, k);
    entry[k] = ' ';
    memcpy(entry + k + 1, text, len);
    return lean_array_push(found, lean_mk_string_from_bytes(entry, k + 1 + len));
}

/* A port as in_sockinfo holds it, in network byte order, the high byte
 * first in memory. */
static unsigned port_of(int held) {
    uint16_t net = (uint16_t)held;
    unsigned char b[2];
    memcpy(b, &net, sizeof b);
    return ((unsigned)b[0] << 8) | b[1];
}
#endif

/* linger_sockets_of : UInt32 -> IO (Array String)
 * What the process pid listens on or is bound to, one entry for each such
 * socket it holds: "tcp PORT" for a TCP socket that listens, "udp PORT" for a
 * UDP socket bound to a port, "stream PATH" for a Unix stream or
 * sequenced-packet socket that listens and "dgram PATH" for a Unix datagram
 * socket bound to a path; empty for a process that has ended. macOS has no
 * /proc: there it is libproc's PROC_PIDLISTFDS and, for each socket,
 * PROC_PIDFDSOCKETINFO, for a process of our own uid. That path is untested
 * here: no macOS host runs the checks. Linux reads /proc in Lean
 * (Os.Shell.listening), so there this throws. */
LEAN_EXPORT lean_obj_res linger_sockets_of(uint32_t pid) {
#ifdef __APPLE__
    lean_object *found = lean_mk_empty_array();
    errno = 0;
    int size = proc_pidinfo((int)pid, PROC_PIDLISTFDS, 0, NULL, 0);
    if (size <= 0) {
        if (errno == 0 || errno == ESRCH) return lean_io_result_mk_ok(found);
        lean_dec(found);
        return io_err("proc_pidinfo(PROC_PIDLISTFDS)");
    }
    /* room for descriptors opened since */
    size += 32 * (int)sizeof(struct proc_fdinfo);
    struct proc_fdinfo *fds = malloc((size_t)size);
    if (!fds) {
        lean_dec(found);
        return io_msg("sockets_of: out of memory");
    }
    errno = 0;
    int got = proc_pidinfo((int)pid, PROC_PIDLISTFDS, 0, fds, size);
    if (got <= 0) {
        int e = errno;
        free(fds);
        if (e == 0 || e == ESRCH) return lean_io_result_mk_ok(found);
        lean_dec(found);
        return io_err_code("proc_pidinfo(PROC_PIDLISTFDS)", e);
    }
    int n = got / (int)sizeof(struct proc_fdinfo);
    for (int i = 0; i < n; i++) {
        if (fds[i].proc_fdtype != PROX_FDTYPE_SOCKET) continue;
        struct socket_fdinfo si;
        errno = 0;
        int r = proc_pidfdinfo((int)pid, fds[i].proc_fd, PROC_PIDFDSOCKETINFO, &si, sizeof si);
        if (r < (int)sizeof si) {
            /* closed since, or the process has ended */
            if (errno == 0 || errno == EBADF || errno == ESRCH) continue;
            int e = errno;
            free(fds);
            lean_dec(found);
            return io_err_code("proc_pidfdinfo(PROC_PIDFDSOCKETINFO)", e);
        }
        struct socket_info *so = &si.psi;
        int listens = (so->soi_options & SO_ACCEPTCONN) != 0;
        char port[16];
        if (so->soi_kind == SOCKINFO_TCP && listens) {
            int len = snprintf(port, sizeof port, "%u", port_of(so->soi_proto.pri_tcp.tcpsi_ini.insi_lport));
            found = push_entry(found, "tcp", port, (size_t)len);
        } else if (so->soi_kind == SOCKINFO_IN && so->soi_protocol == IPPROTO_UDP
                   && port_of(so->soi_proto.pri_in.insi_lport) != 0) {
            int len = snprintf(port, sizeof port, "%u", port_of(so->soi_proto.pri_in.insi_lport));
            found = push_entry(found, "udp", port, (size_t)len);
        } else if (so->soi_kind == SOCKINFO_UN) {
            const char *path = so->soi_proto.pri_un.unsi_addr.ua_sun.sun_path;
            size_t len = strnlen(path, sizeof so->soi_proto.pri_un.unsi_addr.ua_sun.sun_path);
            if (len == 0) continue;
            if (so->soi_type == SOCK_DGRAM)
                found = push_entry(found, "dgram", path, len);
            else if ((so->soi_type == SOCK_STREAM || so->soi_type == SOCK_SEQPACKET) && listens)
                found = push_entry(found, "stream", path, len);
        }
    }
    free(fds);
    return lean_io_result_mk_ok(found);
#else
    (void)pid;
    return io_msg("sockets_of: on Linux the descriptors are read from /proc");
#endif
}
