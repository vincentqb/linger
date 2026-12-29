# A binary's build number is the step of linger's history it is built at
# (`Linger.Session.Build.stamp`), so a later step's binary has a higher one, and an attach hands a
# daemon over only to a higher build: it is the number of the last `step N:` commit, or of the next
# one while the tree or its index differs from HEAD, as it does while a step is committed.
build_stamp="$(code_grep '"linger-build:[0-9]+"' Linger/Session/CoreCode/Build.lean \
  | sed -n 's/.*"linger-build:\([0-9][0-9]*\)".*/\1/p')"
[ "$(printf '%s\n' "$build_stamp" | grep -c .)" -eq 1 ] \
  || fail "Linger/Session/CoreCode/Build.lean must hold one stamp, \"linger-build:\" and the step"
last_step="$(git log --no-color --format=%s | sed -n 's/^step \([0-9][0-9]*\):.*/\1/p' | sort -n | tail -1)"
if [ -n "$last_step" ]; then
  want_build="$last_step"
  # The comparison writes nothing: `git diff` refreshes the index under its lock, which a gate
  # killed meanwhile leaves behind, and `git status` with optional locks off does not
  # (Verify.Hygiene).
  stamp_changes="$(GIT_OPTIONAL_LOCKS=0 git status --porcelain --untracked-files=no)" \
    || fail "git status cannot tell whether this tree differs from HEAD"
  [ -z "$stamp_changes" ] || want_build=$((last_step + 1))
  [ "$build_stamp" = "$want_build" ] \
    || fail "the build stamp says $build_stamp, but this tree is step $want_build: write it in Linger/Session/CoreCode/Build.lean"
fi
# README.md says once which lingers this one works with, those of build `Remote.floor` and later,
# under which `one_request` refuses a host.
floor_build="$(code_grep '^def Remote[.]floor : Nat := [0-9]+$' 'Linger/App/*.lean' \
  | sed -n 's/.*:= \([0-9][0-9]*\)$/\1/p')"
[ "$(tr '\n' ' ' < README.md | grep -oE 'build [0-9]+ and later')" = "build $floor_build and later" ] \
  || fail "README.md must say once that linger works with \"build ${floor_build:-N} and later\", as Remote.floor does"
