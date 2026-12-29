#!/bin/sh
if [ -z "${BASH_VERSION:-}" ]; then
  exec bash "$0" "$@"
fi
set -euo pipefail
export LC_ALL=C

cd "$(git rev-parse --show-toplevel)"
inventory="$(mktemp "${TMPDIR:-/tmp}/linger-hygiene.XXXXXX")"
trap 'rm -f "$inventory"' EXIT
git ls-files --stage -z > "$inventory"

failed=0
texts=()
fail() {
  printf 'hygiene: %s: %s\n' "$file" "$1" >&2
  failed=1
}

text_awk='
function complain(message, at) {
  printf "hygiene: %s:%d: %s\n", file, at ? at : FNR, message
  bad = 1
}
function lex(rest,    c, k, t) {
  while (rest != "") {
    if (depth) {
      if (!match(rest, /[/]-|-[/]/)) return
      depth += substr(rest, RSTART, 1) == "/" ? 1 : -1
      rest = substr(rest, RSTART + 2)
      if (!depth) { if (expected && rest == "") held = opened; else complain("comment", opened) }
    } else if (raw != "") {
      if (!(k = index(rest, raw))) return
      rest = substr(rest, k + length(raw)); raw = ""
    } else if (top % 2) {
      if (!match(rest, /["\\{]/)) return
      c = substr(rest, RSTART, 1); rest = substr(rest, RSTART + (c == "\\" ? 2 : 1))
      if (c == "\"") top--
      else if (c == "{" && inter[top]) braces[++top] = 0
    } else {
      if (!match(rest, token)) return
      t = substr(rest, RSTART, RLENGTH); rest = substr(rest, RSTART + RLENGTH)
      if (t == "--") { if (challenge || $0 !~ allowed) complain("comment"); return }
      if (t == "/-") { depth = 1; opened = FNR; expected = !challenge && rest ~ /^-/ }
      else if (t == "{") braces[top]++
      else if (t == "}") { if (braces[top] > 0) braces[top]--; else if (top) top-- }
      else if (t == q) { if (match(rest, char)) rest = substr(rest, RLENGTH + 1) }
      else if (t == "\"") inter[++top] = 0
      else if (t ~ /!$/ && rest ~ /^"/) { inter[++top] = 1; rest = substr(rest, 2) }
      else if (t == "r" && match(rest, /^#*"/)) {
        raw = "\"" substr(rest, 1, RLENGTH - 1); rest = substr(rest, RLENGTH + 1) }
    }
  }
}
BEGIN {
  q = "\047"
  token = "[[:alnum:]_][[:alnum:]_" q "!?]*|[\"{}]|--|/-|" q
  char = "^(\\\\(x[[:xdigit:]]+|u[[:xdigit:]]+|.)|[^\\\\" q "[:cntrl:]]|[^[:print:][:cntrl:]]+)" q
  allowed = "^-- \\\\cite[{][a-z0-9-]+(, [a-z0-9-]+)*[}]$" \
    "|^((public|private|meta) )*import [^ ]+ -- shake: keep$|^module -- shake: keep-all$"
}
FNR == 1 {
  if (held) complain("comment", held)
  file = substr(FILENAME, 3); held = depth = top = 0; raw = ""
  lean = file ~ /[.]lean$/; challenge = file ~ /(^|[/])Challenge[.]lean$/
  mark = lean || file ~ /[.]([mM][dD]|bib|json|txt)$/ ? "" : file ~ /[.][ch]$/ ? "/[/*]" \
    : file ~ /[.]lua$/ ? "--" : "^[[:space:]]*#|[[:space:]]#[[:space:]]"
}
/\r/ { complain("carriage return") }
/[[:space:]]$/ {
  if (!(file ~ /[.][mM][dD]$/ && /[^[:space:]]  $/)) complain("trailing whitespace")
}
/^(<<<<<<<|=======|>>>>>>>)([[:space:]]|$)/ { complain("conflict marker") }
mark != "" && $0 ~ mark && !(FNR == 1 && /^#!/) { complain("comment") }
held { if ($0 !~ /^ *#guard_msgs/) complain("comment", held); held = 0 }
lean && (depth || raw != "" || top || /"|--|[/]-/) { lex($0) }
END { if (held) complain("comment", held); exit bad }'
package_challenge='^packages/[^/]+/Challenge[.]lean$'

while IFS= read -r -d '' entry; do
  metadata="${entry%%$'\t'*}"
  file="${entry#*$'\t'}"
  mode="${metadata%% *}"
  if [[ "${metadata##* }" != 0 ]]; then
    fail "unmerged index entry"
    continue
  fi
  case "$mode" in
    120000|160000) continue ;;
    100644|100755) ;;
    *) fail "unsupported Git file mode"; continue ;;
  esac
  if [[ ! -f "./$file" || -L "./$file" ]]; then
    fail "tracked path is not a regular file"
    continue
  fi

  limit=256
  if [[ "$file" == Challenge.lean || "$file" =~ $package_challenge ]]; then
    limit=512
  fi
  bytes="$(wc -c < "./$file")"
  if [[ "$bytes" -gt $((limit * 1024)) ]]; then
    fail "file exceeds $limit KiB"
    continue
  fi
  { content="$(cat "./$file" && printf x)"; } 2> /dev/null
  content="${content%x}"
  [[ "$bytes" -eq ${#content} ]] || continue
  texts+=("./$file")
  if [[ "$mode" == 100755 && "$content" != '#!'* ]]; then
    fail "executable without shebang"
  elif [[ "$mode" == 100644 && "$content" == '#!'* ]]; then
    fail "shebang without executable mode"
  fi
  if [[ -n "$content" && "$content" != *$'\n' ]]; then
    fail "missing final newline"
  fi
  if [[ "$content" == *$'\n\n' ]]; then
    fail "extra trailing blank lines"
  fi
done < "$inventory"
[[ ${#texts[@]} -eq 0 ]] || awk "$text_awk" "${texts[@]}" >&2 || failed=1

file=refs.bib
unmatched="$({ { git grep -hE '^-- \\cite[{]' -- '*.lean' || true
      git grep -hoE '\\cite[{][^}]*[}]' -- '*.md' || true; } \
    | sed 's/.*[{]//; s/[}].*//' | tr ', ' '\n\n' | sort -u
  [[ ! -f "$file" ]] || sed -n 's/^@[a-z]*[{]\([^,]*\),$/\1/p' "$file" | sort -u; } \
  | sort | uniq -u | sed '/^$/d' | tr '\n' ' ')"
[[ -z "$unmatched" ]] || fail "cited or listed, not both: $unmatched"

exit "$failed"
