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
# The first build whose `serve` fences a control (`Serve.Remote.fencedBuild`), which linger reads in
# a host's welcome, is the step that brought the fence: the step of the oldest commit that wrote its
# definition, or this tree's while it writes it first, so that a step renumbered before it lands
# carries its threshold along; README.md names it twice, as the hosts an attach on name@host sends
# notifications and those on which `serve` opens no writable attach. A shallow clone, which may lack
# that commit, checks only that it is no later than this build.
fenced_build="$(code_grep '^def Remote[.]fencedBuild : Nat := [0-9]+$' 'Linger/App/*.lean' \
  | sed -n 's/.*:= \([0-9][0-9]*\)$/\1/p')"
[ "$(printf '%s\n' "$fenced_build" | grep -c .)" -eq 1 ] \
  || fail "Linger/App must define Remote.fencedBuild once, as a number: the first build whose serve fences a control"
if [ "$(git rev-parse --is-shallow-repository)" = true ]; then
  [ "$fenced_build" -le "$build_stamp" ] \
    || fail "Remote.fencedBuild says $fenced_build, a build after this one, $build_stamp"
else
  fenced_first="$(git log --reverse --no-color --format=%s -S'def Remote.fencedBuild : Nat :=' -- Linger/App \
    | head -1)"
  fenced_step="$build_stamp"
  [ -z "$fenced_first" ] \
    || fenced_step="$(printf '%s\n' "$fenced_first" | sed -n 's/^step \([0-9][0-9]*\):.*/\1/p')"
  [ "$fenced_build" = "$fenced_step" ] \
    || fail "Remote.fencedBuild says $fenced_build, but the step that first wrote it is ${fenced_step:-no step}: write that step's number there"
fi
for phrase in "a host of build $fenced_build or later" "a build before $fenced_build"; do
  tr '\n' ' ' < README.md | grep -q "$phrase" \
    || fail "README.md must name the first build whose serve fences a control as \"$phrase\""
done
# The first build whose `send` tells what its session's daemon dropped (`Remote.sendCountBuild`),
# the first whose `serve` tells what a daemon dropped of keys (`Remote.keyCountBuild`) and the
# first whose `serve` tells a client it has yet to answer that it still works on its requests
# (`Remote.noticeBuild`), which linger reads in a host's welcome, are the steps that brought them:
# the step of the oldest commit that wrote the count or the notice (`Send.Heard`'s confirmed count,
# which a later step took away, `Near.answer`, `Effect.pending`), or this tree's while it writes it
# first; README.md names each as the hosts whose answers linger takes as no confirmation, or whose
# silence it never takes for a lost link. A shallow clone checks only that each is no later than
# this build.
counted_build() {                         # counted_build <name> <marker> <path> <what>
  counted="$(code_grep "^def Remote[.]$1 : Nat := [0-9]+\$" 'Linger/App/*.lean' \
    | sed -n 's/.*:= \([0-9][0-9]*\)$/\1/p')"
  [ "$(printf '%s\n' "$counted" | grep -c .)" -eq 1 ] \
    || fail "Linger/App must define Remote.$1 once, as a number: the first build whose $4"
  if [ "$(git rev-parse --is-shallow-repository)" = true ]; then
    [ "$counted" -le "$build_stamp" ] \
      || fail "Remote.$1 says $counted, a build after this one, $build_stamp"
  else
    counted_first="$(git log --reverse --no-color --format=%s -S"$2" -- "$3" | head -1)"
    counted_step="$build_stamp"
    [ -z "$counted_first" ] \
      || counted_step="$(printf '%s\n' "$counted_first" | sed -n 's/^step \([0-9][0-9]*\):.*/\1/p')"
    [ "$counted" = "$counted_step" ] \
      || fail "Remote.$1 says $counted, but the step that first wrote $2 in $3 is ${counted_step:-no step}: write that step's number there"
  fi
  tr '\n' ' ' < README.md | grep -q "a build before $counted" \
    || fail "README.md must name the first build whose $4 as \"a build before $counted\""
}
counted_build sendCountBuild '| confirmed (dropped : Nat)' Linger/App/CoreSpec/Commands.lean \
  "send tells what its session's daemon dropped"
counted_build keyCountBuild 'def Near.answer' Linger/App/CoreSpec.lean \
  "serve tells what a daemon dropped of keys"
counted_build noticeBuild 'def Effect.pending' Linger/App/CoreSpec/Serve.lean \
  "serve tells a client it has yet to answer that it still works on its requests"
