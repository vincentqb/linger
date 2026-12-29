build_stamp="$(code_grep '"linger-build:[0-9]+"' Linger/Session/CoreCode/Build.lean \
  | sed -n 's/.*"linger-build:\([0-9][0-9]*\)".*/\1/p')"
[ "$(printf '%s\n' "$build_stamp" | grep -c .)" -eq 1 ] \
  || fail "Linger/Session/CoreCode/Build.lean must hold one stamp, \"linger-build:\" and the step"
last_step="$(git log --no-color --format=%s | sed -n 's/^step \([0-9][0-9]*\):.*/\1/p' | sort -n | tail -1)"
if [ -n "$last_step" ]; then
  want_build="$last_step"
  stamp_changes="$(GIT_OPTIONAL_LOCKS=0 git status --porcelain --untracked-files=no)" \
    || fail "git status cannot tell whether this tree differs from HEAD"
  [ -z "$stamp_changes" ] || want_build=$((last_step + 1))
  [ "$build_stamp" = "$want_build" ] \
    || fail "the build stamp says $build_stamp, but this tree is step $want_build: write it in Linger/Session/CoreCode/Build.lean"
fi
