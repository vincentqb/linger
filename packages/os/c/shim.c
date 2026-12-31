#define _GNU_SOURCE
#include <lean/lean.h>

#include <dirent.h>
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
#include <sched.h>
#include <sys/prctl.h>
#endif
#ifdef __APPLE__
#include <libproc.h>
#include <netinet/in.h>
#include <uuid/uuid.h>
#else
#include <sys/syscall.h>
#ifndef SYS_pidfd_open
#define SYS_pidfd_open 434
#endif
#ifndef SYS_pidfd_send_signal
#define SYS_pidfd_send_signal 424
#endif
#if defined(__linux__) && !defined(SYS_close_range)
#define SYS_close_range 436
#endif
#ifndef SYS_renameat2
#if defined(__x86_64__)
#define SYS_renameat2 316
#elif defined(__aarch64__)
#define SYS_renameat2 276
#endif
#endif
#ifndef RENAME_NOREPLACE
#define RENAME_NOREPLACE (1 << 0)
#endif
#endif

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

struct spawn_err { char stage[24]; int code; };

static void release_stdio(unsigned held) {
    int e = errno;
    for (int fd = 0; fd <= STDERR_FILENO; fd++)
        if (held & (1u << fd)) close(fd);
    errno = e;
}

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
    strncpy(rec.stage, stage, sizeof rec.stage - 1);
    ssize_t n;
    do { n = write(fd, &rec, sizeof rec); } while (n < 0 && errno == EINTR);
    _exit(127);
}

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

static int spawn_report(int fd, struct spawn_err *out) {
    return read_full(fd, out, sizeof *out) == sizeof *out;
}

static int fd_limit(void) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_NOFILE, &rl) < 0 || rl.rlim_cur >= (rlim_t)INT_MAX) return INT_MAX;
    return (int)rl.rlim_cur;
}

static void close_from_3(int keep, int limit) {
#ifdef __APPLE__
    struct proc_fdinfo held[256];
    int size, shut;
    do {
        size = proc_pidinfo(getpid(), PROC_PIDLISTFDS, 0, held, sizeof held);
        shut = 0;
        for (int i = 0; i < size / (int)sizeof held[0]; i++)
            if (held[i].proc_fd > 2 && held[i].proc_fd != keep && close(held[i].proc_fd) == 0)
                shut = 1;
    } while (shut);
    if (size > 0) return;
#endif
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

static void spawn_reset(int dispositions, int mask, int descriptors, int huge_pages, int keep,
                        int limit) {
    if (dispositions) {
        struct sigaction dfl;
        memset(&dfl, 0, sizeof dfl);
        dfl.sa_handler = SIG_DFL;
        sigemptyset(&dfl.sa_mask);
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

static const char *env_value(char **envp, const char *key) {
    size_t n = strlen(key);
    for (size_t i = 0; envp[i]; i++)
        if (strncmp(envp[i], key, n) == 0) return envp[i] + n;
    return NULL;
}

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
        seg = end + 1;
    }
    errno = denied ? EACCES : ENOENT;
}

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

LEAN_EXPORT lean_obj_res linger_ignore_sighup(void) {
    signal(SIGHUP, SIG_IGN);
    return io_ok_unit();
}

static int64_t disable_thp(void) {
#ifdef __linux__
    return prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0) < 0 ? -(int64_t)errno : 0;
#else
    return 0;
#endif
}

__attribute__((constructor(101))) static void disable_thp_first(void) { disable_thp(); }

LEAN_EXPORT lean_obj_res linger_disable_thp(void) {
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)disable_thp()));
}

LEAN_EXPORT lean_obj_res linger_no_core(void) {
    struct rlimit rl;
    if (getrlimit(RLIMIT_CORE, &rl) < 0) return io_err("getrlimit");
    rl.rlim_cur = 0;
    if (setrlimit(RLIMIT_CORE, &rl) < 0) return io_err("setrlimit");
    return io_ok_unit();
}

LEAN_EXPORT lean_obj_res linger_close(uint32_t fd) {
    close((int)fd);
    return io_ok_unit();
}

static int set_nonblock(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    return fl < 0 ? -1 : fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

LEAN_EXPORT lean_obj_res linger_set_nonblock(uint32_t fd) {
    if (set_nonblock((int)fd) < 0)
        return io_err("fcntl(O_NONBLOCK)");
    return io_ok_unit();
}

LEAN_EXPORT lean_obj_res linger_tty_open_again(uint32_t fd) {
    char name[PATH_MAX];
    int64_t r;
    int code = ttyname_r((int)fd, name, sizeof name);
    if (code != 0) {
        r = -(int64_t)code;
    } else if (ptsname((int)fd)) {
        r = -(int64_t)ENOTTY;
    } else {
        int again;
        do {
            again = open(name, O_RDWR | O_NONBLOCK | O_NOCTTY | O_CLOEXEC);
        } while (again < 0 && errno == EINTR);
        struct stat was, is;
        if (again < 0) {
            r = -(int64_t)errno;
        } else if (fstat((int)fd, &was) < 0 || fstat(again, &is) < 0) {
            r = -(int64_t)errno;
            close(again);
        } else if (!S_ISCHR(is.st_mode) || is.st_rdev != was.st_rdev || is.st_dev != was.st_dev ||
                   is.st_ino != was.st_ino) {
            r = -(int64_t)ENODEV;
            close(again);
        } else {
            r = again;
        }
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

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
        if (errno == EIO)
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

static const int piped_signals[] = { SIGCHLD, SIGHUP, SIGINT, SIGQUIT, SIGTERM };
enum { piped_count = sizeof piped_signals / sizeof piped_signals[0] };

_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "the signal pipe's flags must be lock-free");
static atomic_int piped_pending[piped_count];

static size_t piped_kind(int sig) {
    size_t k = 0;
    while (k < piped_count && piped_signals[k] != sig) k++;
    return k;
}

static unsigned char piped_byte(int sig) { return sig == SIGCHLD ? 0 : (unsigned char)sig; }

static size_t byte_kind(unsigned char b) {
    size_t k = 0;
    while (k < piped_count && piped_byte(piped_signals[k]) != b) k++;
    return k;
}

static void piped_set(sigset_t *set) {
    sigemptyset(set);
    for (size_t i = 0; i < piped_count; i++) sigaddset(set, piped_signals[i]);
}

static void block_piped(void) {
    sigset_t set;
    piped_set(&set);
    pthread_sigmask(SIG_BLOCK, &set, NULL);
}

static void unblock_piped(void) {
    sigset_t set;
    piped_set(&set);
    sigprocmask(SIG_UNBLOCK, &set, NULL);
}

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

    size_t nargs = lean_array_size(args);
    char **argv = exec_argv(prog, args);
    if (!argv) return io_err("calloc");

    int master = posix_openpt(O_RDWR | O_NOCTTY);
    if (master < 0) { int e = errno; free(argv); return io_err_code("posix_openpt", e); }
    if (grantpt(master) < 0 || unlockpt(master) < 0) {
        int e = errno;
        close(master); free(argv);
        return io_err_code("grantpt/unlockpt", e);
    }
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
    if (fcntl(master, F_SETFD, FD_CLOEXEC) < 0) {
        int e = errno;
        close(master); free(argv);
        return io_err_code("fcntl(master CLOEXEC)", e);
    }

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
    if (pid == 0) {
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

static void close_ends(const int fds[2]) {
    if (fds[0] >= 0) close(fds[0]);
    if (fds[1] >= 0) close(fds[1]);
}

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

struct piped_child {
    char **argv, **shargv, **envp;
    const char *path;
    int isolated, piped, in, out, err, report, limit;
};

static int piped_begin(void *arg) {
    const struct piped_child *c = arg;
    spawn_reset(1, 0, 0, 0, c->report, c->limit);
    if (c->isolated && setsid() < 0) spawn_fail(c->report, "setsid", errno);
    if (c->piped && (dup2(c->in, 0) < 0 || dup2(c->out, 1) < 0 || dup2(c->err, 2) < 0))
        spawn_fail(c->report, "dup2", errno);
    if (c->piped) close_from_3(c->report, c->limit);
    spawn_reset(0, 1, 0, 0, c->report, c->limit);
    exec_search(c->argv, c->shargv, c->envp, c->path);
    spawn_fail(c->report, "execve", errno);
    return 127;
}

static pid_t start_copied(int (*begin)(void *), void *arg) {
    pid_t pid = fork();
    if (pid == 0) _exit(begin(arg));
    return pid;
}

static pid_t start_shared(int (*begin)(void *), void *arg) {
#ifdef __linux__
    _Alignas(16) char stack[65536];
    sigset_t all, was;
    sigfillset(&all);
    pthread_sigmask(SIG_SETMASK, &all, &was);
    pid_t pid = clone(begin, stack + sizeof stack, CLONE_VM | CLONE_VFORK | SIGCHLD, arg);
    int e = errno;
    pthread_sigmask(SIG_SETMASK, &was, NULL);
    errno = e;
    return pid;
#else
    return start_copied(begin, arg);
#endif
}

LEAN_EXPORT lean_obj_res linger_spawn_piped(b_lean_obj_arg prog, b_lean_obj_arg args,
                                         uint8_t isolated, uint8_t piped) {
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
    int in[2] = { -1, -1 }, out[2] = { -1, -1 }, err[2] = { -1, -1 };
    if (piped && (cloexec_pipe(in) < 0 || cloexec_pipe(out) < 0 || cloexec_pipe(err) < 0)) {
        int e = errno;
        close_ends(in); close_ends(out); close_ends(err);
        close(errPipe[0]); close(errPipe[1]);
        release_stdio((unsigned)held);
        free(argv); free(shargv);
        return io_err_code("pipe", e);
    }
    struct piped_child child = { argv, shargv, envp, path, isolated, piped,
                                 in[0], out[1], err[1], errPipe[1], fd_limit() };

    pid_t pid = piped ? start_shared(piped_begin, &child) : start_copied(piped_begin, &child);
    release_stdio((unsigned)held);
    if (pid < 0) {
        int e = errno;
        close(errPipe[0]); close(errPipe[1]);
        close_ends(in); close_ends(out); close_ends(err);
        free(argv); free(shargv);
        return io_err_code("fork", e);
    }
    close(errPipe[1]);
    if (!piped) {
        free(argv); free(shargv);
        return piped_started(pid, errPipe[0], -1, -1);
    }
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

LEAN_EXPORT lean_obj_res linger_spawn_report(uint32_t fd) {
    if (set_nonblock((int)fd) < 0) return io_err("fcntl");
    struct spawn_err rec;
    if (!spawn_report((int)fd, &rec)) return lean_io_result_mk_ok(lean_box(0));
    char buf[160];
    snprintf(buf, sizeof buf, "%s: %s", rec.stage, strerror(rec.code));
    lean_object *said = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(said, 0, lean_mk_string(buf));
    return lean_io_result_mk_ok(said);
}

LEAN_EXPORT lean_obj_res linger_pty_peer(uint32_t fd) {
    const char *name = ptsname((int)fd);
    if (!name) return io_err("ptsname");
    int peer = open(name, O_RDWR | O_NOCTTY | O_CLOEXEC);
    if (peer < 0) return io_err("open(pty peer)");
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)peer));
}

LEAN_EXPORT lean_obj_res linger_winsize_get(uint32_t fd) {
    struct winsize ws;
    if (ioctl((int)fd, TIOCGWINSZ, &ws) < 0) return io_err("TIOCGWINSZ");
    return lean_io_result_mk_ok(
        lean_box_uint64(((uint64_t)ws.ws_col << 32) | ws.ws_row));
}

LEAN_EXPORT lean_obj_res linger_winsize_set(uint32_t fd, uint32_t cols, uint32_t rows) {
    struct winsize ws;
    memset(&ws, 0, sizeof ws);
    ws.ws_col = (unsigned short)cols;
    ws.ws_row = (unsigned short)rows;
    if (ioctl((int)fd, TIOCSWINSZ, &ws) < 0) return io_err("TIOCSWINSZ");
    return io_ok_unit();
}

static int fill_sockaddr(const char *path, struct sockaddr_un *sa) {
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof sa->sun_path) return -1;
    memset(sa, 0, sizeof *sa);
    sa->sun_family = AF_UNIX;
    memcpy(sa->sun_path, path, len + 1);
    return 0;
}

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

LEAN_EXPORT lean_obj_res linger_shut_write(uint32_t fd) {
    if (shutdown((int)fd, SHUT_WR) < 0) return io_err("shutdown(SHUT_WR)");
    return io_ok_unit();
}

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

LEAN_EXPORT lean_obj_res linger_peer_pid(uint32_t fd) {
#ifdef __APPLE__
    pid_t pid = 0;
    socklen_t len = sizeof pid;
    if (getsockopt((int)fd, SOL_LOCAL, LOCAL_PEERPID, &pid, &len) < 0)
        return io_err("getsockopt(LOCAL_PEERPID)");
#else
    struct ucred cred;
    socklen_t len = sizeof cred;
    if (getsockopt((int)fd, SOL_SOCKET, SO_PEERCRED, &cred, &len) < 0)
        return io_err("getsockopt(SO_PEERCRED)");
    pid_t pid = cred.pid;
#endif
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)pid));
}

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

LEAN_EXPORT lean_obj_res linger_make_dir(b_lean_obj_arg path, uint32_t mode) {
    const char *p = lean_string_cstr(path);
    if (mkdir(p, (mode_t)mode) < 0) {
        if (errno == EEXIST) return lean_io_result_mk_ok(lean_box(0));
        return io_err("mkdir");
    }
    if (chmod(p, (mode_t)mode) < 0) return io_err("chmod(dir)");
    return lean_io_result_mk_ok(lean_box(1));
}

static lean_obj_res dir_refused(uint8_t why, int code) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(why));
    lean_ctor_set(pair, 1, lean_mk_string(strerror(code)));
    lean_object *refused = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(refused, 0, pair);
    return lean_io_result_mk_ok(refused);
}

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

LEAN_EXPORT lean_obj_res linger_fchmod(uint32_t fd, uint32_t mode) {
    if (fchmod((int)fd, (mode_t)mode) < 0) return io_err("fchmod");
    return io_ok_unit();
}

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

LEAN_EXPORT lean_obj_res linger_set_times(b_lean_obj_arg path, uint8_t now, uint64_t seconds) {
    struct timespec times[2];
    times[0].tv_sec = (time_t)(int64_t)seconds;
    times[0].tv_nsec = 0;
    times[1] = times[0];
    if (utimensat(AT_FDCWD, lean_string_cstr(path), now ? NULL : times, AT_SYMLINK_NOFOLLOW) == 0)
        return lean_io_result_mk_ok(lean_box(1));
    if (errno == ENOENT) return lean_io_result_mk_ok(lean_box(0));
    return io_err("utimensat");
}

LEAN_EXPORT lean_obj_res linger_kill(uint32_t pid, uint32_t sig) {
    if (kill((pid_t)pid, (int)sig) < 0 && errno != ESRCH) return io_err("kill");
    return io_ok_unit();
}

LEAN_EXPORT lean_obj_res linger_kill_group(uint32_t pgid, uint32_t sig) {
    if (pgid <= 1 || pgid > 0x7FFFFFFF) return io_msg("kill_group: not a process group");
    if (kill(-(pid_t)pgid, (int)sig) == 0) return lean_io_result_mk_ok(lean_box(1));
    if (errno == ESRCH) return lean_io_result_mk_ok(lean_box(0));
    return io_err("kill(-pgid)");
}

LEAN_EXPORT lean_obj_res linger_alive(uint32_t pid) {
    int r = kill((pid_t)pid, 0);
    return lean_io_result_mk_ok(lean_box(r == 0 ? 1 : 0));
}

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
        out = -1;
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)out));
}

static volatile sig_atomic_t signal_write = -1;

static void on_signal(int sig) {
    int saved = errno;
    size_t k = piped_kind(sig);
    if (k < piped_count && atomic_exchange(&piped_pending[k], 1) == 0) {
        unsigned char byte = piped_byte(sig);
        if (write((int)signal_write, &byte, 1) != 1) atomic_store(&piped_pending[k], 0);
    }
    errno = saved;
}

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

LEAN_EXPORT lean_obj_res linger_signal_pipe(void) {
    int fds[2];
    if (pipe(fds) < 0) return signal_pipe_failed(io_err("pipe"));
    for (int i = 0; i < 2; i++) {
        if (fcntl(fds[i], F_SETFD, FD_CLOEXEC) < 0 || set_nonblock(fds[i]) < 0) {
            int e = errno;
            close(fds[0]);
            close(fds[1]);
            return signal_pipe_failed(io_err_code("fcntl", e));
        }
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
            while (i-- > 0) sigaction(piped_signals[i], &before[i], NULL);
            signal_write = -1;
            close(fds[0]);
            close(fds[1]);
            return signal_pipe_failed(io_err_code("sigaction", e));
        }
    }
    unblock_piped();
    return lean_io_result_mk_ok(
        lean_box_uint64(((uint64_t)(uint32_t)fds[1] << 32) | (uint64_t)(uint32_t)fds[0]));
}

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

LEAN_EXPORT lean_obj_res linger_close_on_exec(uint32_t fd, uint8_t closes) {
    if (fcntl((int)fd, F_SETFD, closes ? FD_CLOEXEC : 0) < 0) return io_err("fcntl(F_SETFD)");
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res linger_exec_image(b_lean_obj_arg prog, b_lean_obj_arg args) {
    char **argv = exec_argv(prog, args);
    if (!argv) return io_msg("exec: out of memory");
    sigset_t before;
    pthread_sigmask(SIG_SETMASK, NULL, &before);
    block_piped();
    extern char **environ;
    execve(lean_string_cstr(prog), argv, environ);
    int e = errno;
    pthread_sigmask(SIG_SETMASK, &before, NULL);
    free(argv);
    return io_err_code("execve", e);
}

static lean_obj_res fd_or_why(long fd, int code) {
    if (fd >= 0) {
        lean_object *ok = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(ok, 0, lean_box_uint32((uint32_t)fd));
        return lean_io_result_mk_ok(ok);
    }
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box(code == ENOSYS));
    lean_ctor_set(pair, 1, lean_mk_string(strerror(code)));
    lean_object *err = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(err, 0, pair);
    return lean_io_result_mk_ok(err);
}

LEAN_EXPORT lean_obj_res linger_pidfd_open(uint32_t pid) {
#ifdef __APPLE__
    (void)pid;
    return fd_or_why(-1, ENOSYS);
#else
    long fd = syscall(SYS_pidfd_open, (pid_t)pid, 0);
    return fd_or_why(fd, fd < 0 ? errno : 0);
#endif
}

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

LEAN_EXPORT lean_obj_res linger_machine(void) {
    char name[256];
#ifdef __APPLE__
    const struct timespec wait = { 1, 0 };
    uuid_t id;
    if (gethostuuid(id, &wait) == 0) {
        uuid_unparse_upper(id, name);
        return lean_io_result_mk_ok(lean_mk_string(name));
    }
#endif
    if (gethostname(name, sizeof name) < 0) return io_err("gethostname");
    name[sizeof name - 1] = '\0';
    return lean_io_result_mk_ok(lean_mk_string(name));
}

LEAN_EXPORT lean_obj_res linger_tcgetpgrp(uint32_t fd) {
    pid_t g = tcgetpgrp((int)fd);
    int64_t r = g < 0 ? -(int64_t)errno : (int64_t)g;
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

LEAN_EXPORT lean_obj_res linger_tty_echo(uint32_t fd) {
    struct termios t;
    int64_t r = tcgetattr((int)fd, &t) < 0 ? -(int64_t)errno : ((t.c_lflag & ECHO) ? 1 : 0);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)r));
}

LEAN_EXPORT lean_obj_res linger_term_get(uint32_t fd) {
    struct termios t;
    memset(&t, 0, sizeof t);
    if (tcgetattr((int)fd, &t) < 0) return io_err("tcgetattr");
    lean_object *bytes = lean_alloc_sarray(1, sizeof t, sizeof t);
    memcpy(lean_sarray_cptr(bytes), &t, sizeof t);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res linger_term_set(uint32_t fd, b_lean_obj_arg settings) {
    struct termios t;
    if (lean_sarray_size(settings) != sizeof t) return io_err_code("tcsetattr", EINVAL);
    memcpy(&t, lean_sarray_cptr(settings), sizeof t);
    if (tcsetattr((int)fd, TCSANOW, &t) < 0) return io_err("tcsetattr");
    return io_ok_unit();
}

static void *thread_room_probe(void *arg) { return arg; }

LEAN_EXPORT lean_obj_res linger_thread_room(void) {
    pthread_t thread;
    if (pthread_create(&thread, NULL, thread_room_probe, NULL) != 0)
        return lean_io_result_mk_ok(lean_box(0));
    pthread_join(thread, NULL);
    return lean_io_result_mk_ok(lean_box(1));
}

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
static lean_object *push_entry(lean_object *found, const char *kind, const char *text, size_t len) {
    char entry[16 + SOCK_MAXADDRLEN];
    size_t k = strlen(kind);
    if (len > sizeof entry - k - 1) len = sizeof entry - k - 1;
    memcpy(entry, kind, k);
    entry[k] = ' ';
    memcpy(entry + k + 1, text, len);
    return lean_array_push(found, lean_mk_string_from_bytes(entry, k + 1 + len));
}

static unsigned port_of(int held) {
    uint16_t net = (uint16_t)held;
    unsigned char b[2];
    memcpy(b, &net, sizeof b);
    return ((unsigned)b[0] << 8) | b[1];
}
#endif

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
