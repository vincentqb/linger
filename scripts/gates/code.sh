CODE_AWK='
BEGIN { re = ENVIRON["CG_RE"] }
$0 ~ re { printf "%s:%d:%s\n", FILENAME, FNR, $0; hits++ }
END { exit (hits > 0 ? 0 : 1) }'
code_grep() {
  cg_re="$1"; shift
  cg_files="$(git ls-files --error-unmatch -- "$@" 2>/dev/null)" \
    || fail "code_grep: a pathspec in $* matches nothing tracked (a gate points at a path that moved)"
  CG_RE="$cg_re" awk "$CODE_AWK" $cg_files /dev/null
}
code_count() { code_grep "$@" | awk 'END { print NR + 0 }'; }
flat_has() {
  printf '%s\n' "$1" | CG_RE="(^|[[:space:]])$2([[:space:]]|$)" awk "$CODE_AWK" >/dev/null
}
