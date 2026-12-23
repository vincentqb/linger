# the OS surface stays where AGENTS.md says it is: the attribute in any form, including
# `@[never_extract, extern "f"]` and `attribute [extern "f"] g`
[ "$(code_grep '(^|[^[:alnum:]_])extern([^[:alnum:]_]|$)' '*.lean' | awk -F: '!seen[$1]++ { print $1 }' | tr -d ' ')" = "packages/os/Os/WorldSpec.lean" ] \
  || fail "extern declarations outside packages/os/Os/WorldSpec.lean"
# The os WorldSpec declares foreign functions and the world claims the boundary rests on, and
# nothing else: no Lean body, no wrapper. A world claim is a `Prop` definition, exposed and
# reducible, each one's `def` right after its `@[expose, reducible]`.
! code_grep '^[[:space:]]*(private[[:space:]]+)?(abbrev|theorem|instance|structure|inductive)[[:space:]]' \
    packages/os/Os/WorldSpec.lean \
  || fail "packages/os/Os/WorldSpec.lean holds a Lean definition: wrappers and checks belong in packages/os/Os/WorldCode.lean"
awk '/^[[:space:]]*(private[[:space:]]+)?def[[:space:]]/ && prev != "@[expose, reducible]" { bad = 1 }
  /^[[:space:]]*(private[[:space:]]+)?def[[:space:]]/ { claim = 1 }
  claim && / := / { if ($0 !~ /Prop :=/) bad = 1; claim = 0 }
  { prev = $0 } END { exit bad }' packages/os/Os/WorldSpec.lean \
  || fail "packages/os/Os/WorldSpec.lean defines something other than a world claim, an exposed and reducible Prop"
# Each binding is private, and packages/os/Os/WorldCode.lean wraps it (its one importer is pinned
# with the import closures below), so a caller reaches the shim only through a wrapper.
! code_grep '^[[:space:]]*(public[[:space:]]+)?opaque[[:space:]]' packages/os/Os/WorldSpec.lean \
  || fail "packages/os/Os/WorldSpec.lean declares a public binding: keep it private and wrap it in packages/os/Os/WorldCode.lean"
# `unsafe` and `@[implemented_by]` — the Lean-side twin of the `@[extern` gate just
# above, and the only route that makes the theorems false OF THE SHIPPED BINARY rather
# than of some value inside it. Measured here, in
# `packages/terminal/Terminal/Proofs/Render/Ends.lean`, on v4.34.0-rc2:
#
#   unsafe def launderImpl (_v : Vt) : Vt := unsafeCast (0 : Nat)
#   @[implemented_by launderImpl] def launder (v : Vt) : Vt := v
#   theorem launder_id (v : Vt) : launder v = v := rfl
#
# → `Build completed successfully (108 jobs)`, `#print axioms launder_id` → "does not
# depend on any axioms", and one `#eval` of the result's `colCount` → `Lean exited with
# code 139`, a segfault. The kernel sees an honest identity; the compiled program reads
# arbitrary memory. So every theorem about `launder` is true and none of them is about
# what runs — and no proof can ever see that, because `@[implemented_by]` is by
# construction the part the kernel does not check. A source-tree gate is the only
# possible oracle, the SHIM_CAP species: evadeable by deliberately editing this line,
# not by reverting a fix. Control: on the tree carrying that exhibit, every other gate
# in this file said OK.
#
# TREE-WIDE and fail-closed — measured zero hits across the tracked `.lean` files, so
# there is nothing to grandfather and no exemption list to rot. Tests and suites are
# inside it on purpose: a suite that laundered a value would be asserting about a state
# the binary cannot produce, which is this defect wearing a test's clothes.
#
# `unsafe` is matched as "not preceded by an identifier character", which catches the
# keyword AND every `unsafe*` name in one alternative (`unsafeCast`, `unsafeIO`,
# `unsafeBaseIO`, `unsafePerformIO`, …) instead of the single name the exhibit above
# uses. `implemented_by` is unanchored for the same reason: `@[implemented_by f]` and
# `attribute [implemented_by f] g` both set it.
#
# DECLINED: adding `opaque`. Measured: most `opaque` hits over tracked `.lean` are
# actual `@[extern` declarations in `packages/os/Os/WorldSpec.lean`, so the gate could
# only ever read "opaque outside the boundary". What that would catch is not a forge:
# with no `@[extern]` and no `@[implemented_by]` the compiler emits no value at all, so
# `opaque x : Vt` is a liveness hazard, not an implementation that disagrees with the
# model. The remaining uses are mostly the English word in unbackticked prose, which
# `code_grep` keeps, so the helper does not make it cheaper either.
! code_grep '(^|[^[:alnum:]_])(unsafe|implemented_by)' '*.lean' \
  || fail "unsafe / @[implemented_by] in Lean — the compiled program may then disagree with every theorem about it (see the comment on this gate)"
# Every listing of a directory linger acts on reports a failure partway (`Os.Shell.listFound`, the
# shim's `linger_list_dir`), as the world claim `Os.Dir.Whole` speaks of it: Lean's own listing
# (`System.FilePath.readDir`, and `walkDir` over it) reads no errno once readdir(3) returns NULL, so
# that one cut short by EIO or ESTALE reads as the names it read before, and a sweep, a prune or a
# move would take a session's file for one it missed (`listings_keep`). The suites, the verifier
# and the checks of world claims observe with it; no module of linger's program lists with it.
! code_grep '(^|[^[:alnum:]_])(readDir|walkDir)([^[:alnum:]_]|$)' 'Linger/*.lean' 'packages/*.lean' \
    ':!packages/os/*' ':!Linger/*/Suites/*' ':!*/WorldCode/Checks.lean' \
  || fail "a module of linger's program lists a directory with Lean's own listing, which reads a failure partway as the names it read before: list with Os.Shell.listFound"
[ "$(git ls-files '*.c' '*.h')" = packages/os/c/shim.c ] || fail "more than one C file"
# The shim returns -errno and errno numbers differ by platform: 918c671's
# `r == -111` meant ECONNREFUSED only on Linux.
! code_grep '(==|!=)[[:space:]]*[(]?-([2-9]|[1-9][0-9]+)([^0-9]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
    'packages/os/Os/WorldCode.lean' 'packages/os/Os/WorldCode/*' \
    'Verify/*' 'Linger/*/Suites/*' \
  || fail "a negative literal comparison looks like an errno number: compare the sign, or classify the errno in packages/os/c/shim.c"
# Lean/libuv may have worker threads when the application forks. The child
# paths, spawnPty's and spawnPiped's, and the four helpers they run, which report a failure,
# reset what the program would inherit and execute it, must not allocate, format through
# stdio, mutate the environment, or use execvp's libc internals. Inventory the
# regions as well: deleting a marker must fail rather than checking nothing.
# This is a source guard for the listed calls, not a whole-program safety proof.
awk '
  /^static void (spawn_fail|close_from_3|spawn_reset|exec_search)\(/ { helper = 1; helpers++ }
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
    if (helpers != 4 || children != 2) {
      print "  fork guard expected four helpers and two child blocks, saw " helpers ", " children
      failed = 1
    }
    exit failed
  }' packages/os/c/shim.c >&2 || fail "fork child call boundary changed"
