[ "$(code_grep '(^|[^[:alnum:]_])extern([^[:alnum:]_]|$)' '*.lean' | awk -F: '!seen[$1]++ { print $1 }' | tr -d ' ')" = "packages/os/Os/WorldSpec.lean" ] \
  || fail "extern declarations outside packages/os/Os/WorldSpec.lean"
! code_grep '^[[:space:]]*(private[[:space:]]+)?(abbrev|theorem|instance|structure|inductive)[[:space:]]' \
    packages/os/Os/WorldSpec.lean \
  || fail "packages/os/Os/WorldSpec.lean holds a Lean definition: wrappers and checks belong in packages/os/Os/WorldCode.lean"
awk '/^[[:space:]]*(private[[:space:]]+)?def[[:space:]]/ && prev != "@[expose, reducible]" { bad = 1 }
  /^[[:space:]]*(private[[:space:]]+)?def[[:space:]]/ { claim = 1 }
  claim && / := / { if ($0 !~ /Prop :=/) bad = 1; claim = 0 }
  { prev = $0 } END { exit bad }' packages/os/Os/WorldSpec.lean \
  || fail "packages/os/Os/WorldSpec.lean defines something other than a world claim, an exposed and reducible Prop"
! code_grep '^[[:space:]]*(public[[:space:]]+)?opaque[[:space:]]' packages/os/Os/WorldSpec.lean \
  || fail "packages/os/Os/WorldSpec.lean declares a public binding: keep it private and wrap it in packages/os/Os/WorldCode.lean"
! code_grep '(^|[^[:alnum:]_])(unsafe|implemented_by)' '*.lean' \
  || fail "unsafe / @[implemented_by] in Lean — the compiled program may then disagree with every theorem about it"
! code_grep '(^|[^[:alnum:]_])(readDir|walkDir)([^[:alnum:]_]|$)' 'Linger/*.lean' 'packages/*.lean' \
    ':!packages/os/*' ':!Linger/*/Suites/*' ':!*/WorldCode/Checks.lean' \
  || fail "a module of linger's program lists a directory with Lean's own listing, which reads a failure partway as the names it read before: list with Os.Shell.listFound"
[ "$(git ls-files '*.c' '*.h')" = packages/os/c/shim.c ] || fail "more than one C file"
! code_grep '(==|!=)[[:space:]]*[(]?-([2-9]|[1-9][0-9]+)([^0-9]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
    'packages/os/Os/WorldCode.lean' 'packages/os/Os/WorldCode/*' \
    'Verify/*' 'Linger/*/Suites/*' \
  || fail "a negative literal comparison looks like an errno number: compare the sign, or classify the errno in packages/os/c/shim.c"
awk '
  /^static (void|int) (spawn_fail|close_from_3|spawn_reset|exec_search|piped_begin)\(/ { helper = 1; helpers++ }
  /^    if \(pid == 0\) \{/ { child = 1; children++ }
  helper || child {
    if ($0 ~ /(^|[^[:alnum:]_])(malloc|calloc|realloc|free|getenv|setenv|putenv|execvp|snprintf|printf|strerror|lean_[[:alnum:]_]+)[[:space:]]*\(/) {
      print "  forbidden call after fork at " FNR ": " $0
      failed = 1
    }
  }
  helper && /^}/ { helper = 0 }
  child && /^    }/ { child = 0 }
  END {
    if (helpers != 5 || children != 1) {
      print "  fork guard expected five helpers and one child block, saw " helpers ", " children
      failed = 1
    }
    exit failed
  }' packages/os/c/shim.c >&2 || fail "fork child call boundary changed"
