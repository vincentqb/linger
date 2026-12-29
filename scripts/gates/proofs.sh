proof_paths="$(git ls-files -- 'Theorems/*.lean' 'Linger/*/Proofs/*.lean' \
  'packages/*/*/Proofs.lean' 'packages/*/*/Proofs/*.lean' 'packages/*/*/Solution.lean' \
  'packages/*/*/Theorems/*.lean')"
[ -n "$proof_paths" ] || fail "no proof modules found"

theorem_parts() {
  tp_files="$(git ls-files -- "$2*.lean" | tr '\n' ' ')"
  LC_ALL=C awk -v theorems="$tp_files" -v challenge="$1" -v dir="$2" '
  function scope(   k, s) { s = ""
    for (k = 1; k <= sn; k++) if (st[k] != "-") s = (s == "" ? st[k] : s "." st[k])
    return s }
  function full(n) { return scope() == "" ? n : scope() "." n }
  function where(n,   m) { m = at[n]; sub(/^ /, "", m); return m }
  FNR == 1 { chal = FILENAME == challenge; sn = 0; attr = "" }
  { d = $0 }
  /^namespace [^ ]+$/ { st[++sn] = $2; next }
  /^((public|private|noncomputable) )*section( [^ ]+)?$/ || /^mutual$/ { st[++sn] = "-"; next }
  /^end( [^ ]+)?$/ { if (sn) sn--; next }
  { while (d ~ /^@[[]/ && (k = index(d, "]"))) {
      attr = attr substr(d, 1, k); d = substr(d, k + 1); sub(/^ +/, "", d) } }
  d == "" { next }
  d !~ /^theorem [^ :]/ { attr = ""; next }
  { n = d; sub(/^theorem +/, "", n); sub(/[ :].*$/, "", n); n = full(n); a = attr; attr = "" }
  chal { if (match(a, /[[,] *(kills|witness) +[^], ]+/)) {
        m = substr(a, RSTART + 1, RLENGTH - 1); sub(/^ +/, "", m); split(m, w, " ")
        of[n] = (full(w[2]) in head) ? full(w[2]) : w[2]; kind[n] = w[1]; links[++nl] = n }
      else if (a !~ /[[,] *consistent *[],]/) { head[n]; heads[++nh] = n }
      next }
  { at[n] = at[n] " " FILENAME; count[n]++ }
  END { if (!nh) print "no headline found in Challenge.lean"
    for (i = 1; i <= nh; i++) { h = heads[i]
      nm = split(at[h], ms, " "); for (j = 1; j <= nm; j++) proves[ms[j]]
      if (count[h] != 1) {
        print h " is proved in " (count[h] ? "more than one module:" at[h] : "no module of " dir); continue }
      m = where(h); part[h] = m
      if (m != last && (m in ended))
        print h ", in " m ", follows " lasth ", in " last ", though an earlier headline is in " m
      if (m != last) ended[last]; last = m; lasth = h }
    for (i = 1; i <= nl; i++) {
      k = links[i]; h = of[k]; t = "the " (kind[k] == "kills" ? "kill " : "witness ") k " of " h
      want = (kind[k] == "kills") ? part[h] : dir "Witnesses.lean"
      if (!count[k]) print t " is proved in no module of " dir
      else if (count[k] > 1) print t " is proved in more than one module:" at[k]
      else if (want != "" && where(k) != want)
        print t " is proved in " where(k) ", not " (kind[k] == "kills" ? "beside it in " : "in ") want }
    nf = split(theorems, f, " ")
    for (i = 1; i <= nf; i++)
      if (substr(f[i], length(dir) + 1) !~ /^(Coverage|Solution|Witnesses)[.]lean$/ && !(f[i] in proves))
        print f[i] " proves no headline, though it is not Coverage.lean, Solution.lean or Witnesses.lean" }' \
    "$1" $tp_files /dev/null
}
parts="$(theorem_parts Challenge.lean Theorems/)"
[ -z "$parts" ] \
  || fail "Theorems/ is not one module for each part of Challenge.lean: $(printf '%s\n' "$parts" | tr '\n' ';')"
for tp_dir in $(git ls-files -- 'packages/*/*/Theorems/*.lean' | sed 's#[^/]*$##' | sort -u); do
  tp_challenge="${tp_dir%/*/Theorems/}/Challenge.lean"
  parts="$(theorem_parts "$tp_challenge" "$tp_dir")"
  [ -z "$parts" ] \
    || fail "$tp_dir is not one module for each part of $tp_challenge: $(printf '%s\n' "$parts" | tr '\n' ';')"
done

! code_grep '(^|[^[:alnum:]_])partial def([^[:alnum:]_]|$)' '*.lean' \
  || fail "partial def: use structural or well-founded recursion, or a do-block loop"
! code_grep '(^|[^[:alnum:]_])set_option([^[:alnum:]_]|$)' '*.lean' \
  || fail "set_option in a Lean file: options belong in lakefile.lean, and a raised limit means restructuring"
! code_grep '^[[:space:]]*((private|public)[[:space:]]+)?axiom[[:space:]]+[^[:space:]]+[[:space:]]*:|(^|[^[:alnum:]_])(native_decide|bv_decide)([^[:alnum:]_]|$)|decide[[:space:]]+[+]native' \
    '*.lean' ':!*/Tests/*' ':!*/Tests.lean' \
  || fail "an axiom or native evaluation outside the unit tests: prove it with the standard axioms"
! code_grep '[(]fuel[[:space:]]*:' '*.lean' \
  || fail "a fuel parameter: recurse on the data or a decreasing measure"
! code_grep '[(][a-z][A-Za-z0-9]*_foldl f hf as [(]f v a[)][)][.]trans [(]hf v a[)]' $proof_paths \
  || fail "hand-rolled fold-preservation lemma: derive it from invariant_foldl"
for c in '^example : failing 400 = [[][]] := by native_decide$' \
         '^example : failingDeep 150 = [[][]] := by native_decide$'; do
  code_grep "$c" packages/terminal/Terminal/Tests/Fuzz.lean >/dev/null || fail "fuzz claim weakened or disabled: $c"
done
csi_loop='(List[.]range|Array[.]range|Nat[.]fold|Nat[.]repeat[[:space:]]+[[:alnum:]_.]+)[[:space:]]+'
csi_count='([(][^)]*[^[:alnum:]_.]|[(])?(a1|n)([^[:alnum:]_]|$)|[(][^)]*[.]arg([^[:alnum:]_]|$)'
! code_grep "$csi_loop($csi_count)" packages/terminal/Terminal/CoreCode/Vt.lean \
  || fail "a loop counts a CSI parameter directly: route it through Vt.repeatAtMost, which clamps it by the screen"
code_grep '^[[:space:]]+v[.]eraseRowSpan v[.]cursor[.]y v[.]cursor[.]x [(]min [(]v[.]cursor[.]x [+] n[)] v[.]cols[)]$' \
  packages/terminal/Terminal/CoreCode/Vt.lean >/dev/null || fail "ECH lost its clamp: its span must end at min (v.cursor.x + n) v.cols"
