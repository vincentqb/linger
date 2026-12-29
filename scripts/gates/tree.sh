if git ls-files '*.py' | grep -q .; then
  git ls-files '*.py'
  fail "a .py file is tracked; the suites and the coverage gate are Lean (see Verify/)"
fi

git ls-files 'Tests/*' 'Linger/*/Tests/*' | grep -qvE '\.lean$' \
  && fail "a non-Lean file under a Tests/ directory (orchestration belongs in scripts/)" || true
git ls-files 'scripts/*' | grep -qvE '\.sh$' \
  && fail "a non-shell file under scripts/ (Lean suites belong in Verify/)" || true
git ls-files 'tests/*' 'Tools/*' 'Manager/*' 'Tests/*' 'Linger/Core/*' 'Linger/Runtime/*' \
    'Linger/Tools/*' 'Linger/Manager/*' | grep -q . \
  && fail "legacy directory: use scripts/, or a component under Linger/" || true

layout_bad="$( { git ls-files -- 'Linger/*.lean' | awk -F/ '{ print $3 "\t" $0 }'
    git ls-files -- 'packages/*/*/*.lean' \
      | awk -F/ '{ print ($4 == "Theorems" && NF > 4 ? "Theorems/" : $4) "\t" $0 }'; } \
  | awk -F'\t' '$1 !~ /^(CoreSpec|CoreCode|WorldSpec|WorldCode|Proofs|Tests|Suites)([.]lean)?$/ \
      && $1 != "Solution.lean" && $1 != "Theorems/" { print "  " $2 }')"
[ -z "$layout_bad" ] || {
  printf '%s\n' "$layout_bad" >&2
  fail "a module has no role below its component: name it <component>/<role>/..., or move it under Proofs/, Tests/ or Suites/"; }

thm_decls="$(git grep -hoE '^ *(public )?(private )?(theorem|lemma|def|abbrev) [A-Za-z][A-Za-z0-9_.]*' \
  -- '*.lean' | sed 's/.*[[:space:]]//; s/.*[.]//' | sort -u)"
emitter_claims="$(awk '
  /^def emitters / { on = 1 }
  on { text = text " " $0 }
  on && /[)][]]/ { on = 0 }
  END {
    while (match(text, /[(]"[^"]*"[[:space:]]*,[[:space:]]*"[^"]*"[[:space:]]*[)]/)) {
      row = substr(text, RSTART, RLENGTH); text = substr(text, RSTART + RLENGTH); rows++
      sub(/^[(]"[^"]*"[[:space:]]*,[[:space:]]*"/, "", row); sub(/"[[:space:]]*[)]$/, "", row)
      if (row == "type abbreviation") continue
      n = split(row, part, " / ")
      for (k = 1; k <= n; k++) {
        name = part[k]; sub(/^component of /, "", name)
        if (name ~ /^[A-Za-z][A-Za-z0-9_.]*$/) sub(/.*[.]/, "", name)
        print name } }
    print "#rows " rows }' Verify/Coverage.lean)"
[ "$(printf '%s\n' "$emitter_claims" | sed -n 's/^#rows //p')" = 47 ] \
  || fail "Verify/Coverage.lean's emitter table no longer reads as its 47 rows"
emitter_lost="$({ printf '%s\n' "$thm_decls" '#claims'; printf '%s\n' "$emitter_claims" | grep -v '^#rows '; } \
  | awk '$0 == "#claims" { claims = 1; next } !claims { declared[$0]; next } !($0 in declared) { print "  " $0 }')"
[ -z "$emitter_lost" ] || {
  printf '%s\n' "$emitter_lost" >&2
  fail "Verify/Coverage.lean's emitter table names a theorem that is declared nowhere"; }
