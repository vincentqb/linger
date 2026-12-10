# A binary's build number is the step of linger's history it is built at
# (`Linger.Session.Build.stamp`), so a later step's binary has a higher one, and an attach hands a
# daemon over only to a higher build: it is the number of the last `step N:` commit, or of the next
# one while the tree differs from HEAD, as it does while a step is committed.
build_stamp="$(code_grep '"linger-build:[0-9]+"' Linger/Session/CoreCode/Build.lean \
  | sed -n 's/.*"linger-build:\([0-9][0-9]*\)".*/\1/p')"
[ "$(printf '%s\n' "$build_stamp" | grep -c .)" -eq 1 ] \
  || fail "Linger/Session/CoreCode/Build.lean must hold one stamp, \"linger-build:\" and the step"
last_step="$(git log --no-color --format=%s | sed -n 's/^step \([0-9][0-9]*\):.*/\1/p' | sort -n | tail -1)"
if [ -n "$last_step" ]; then
  want_build="$last_step"
  git diff --quiet HEAD -- || want_build=$((last_step + 1))
  [ "$build_stamp" = "$want_build" ] \
    || fail "the build stamp says $build_stamp, but this tree is step $want_build: write it in Linger/Session/CoreCode/Build.lean"
fi
