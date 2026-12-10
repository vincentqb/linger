# Each field of each bundle, the structure a hole of `Challenge.lean` has for its type, is stated
# by a headline: projected, in the headline or in a declaration of a spec module it reaches by
# name, on the hole (`Os.env.dirMode`), on a binder of the bundle's type (`M.step` of
# `(M : Machine)`) or by the projection's name (`Machine.step M`). A dot call on the hole or on
# such a binder reaches the definition it names (`M.screen` reaches `Machine.screen`, which reads
# `snapshot`), and a type field (`State`) counts once the type of a counted field names it. A kill
# or a witness states nothing, a theorem reaches only through its statement, and comments and
# strings are no code. A name resolves in its declaration's namespaces and in those opened before
# it, but for one the declaration binds: in a binder (`(x : T)`, `fun x`, `∀ x`, `∃ x`), as a
# pattern or a constructor, or before a colon.
#
# The gate reads the text, not the elaborated terms, and errs toward naming a field that is in fact
# stated: a projection counts only on a receiver whose bundle type it sees, so none counts on a
# binder with no type (`∀ M, …`) or on one bound by `match` or `let`, and `{ M with … }` counts
# none of the fields it copies. It passes a field no headline states only where a local it does
# not see bound, or one that shadows a binder of a bundle's type, reads as a declaration or as that
# binder. It fails, too, on a hole whose type it cannot read as a bundle: a structure that extends
# another, or that has a line it does not read.
# shellcheck disable=SC2046  # one tracked path per word, as in code_grep
unstated="$(LC_ALL=C awk -v q="'" '
function clean(s,   o, i, j, c, x, n, e) { o = ""; n = length(s)
  for (i = 1; i <= n; i++) { c = substr(s, i, 1); x = substr(s, i + 1, 1)
    if (dp) { if (c x == "/-") { dp++; i++ } else if (c x == "-/") { dp--; i++; o = o " " }; continue }
    if (str) { if (c == "\\") i++; else if (c == "\"") { str = 0; o = o " " }; continue }
    if (c x == "/-") { dp = 1; i++; continue }
    if (c x == "--") break
    if (c == "\"") { str = 1; continue }
    if (c == "r" && (i == 1 || substr(s, i - 1, 1) !~ idc) && match(substr(s, i + 1), /^#*"/)) {
      e = "\"" substr(s, i + 1, RLENGTH - 1); j = index(substr(s, i + 1 + RLENGTH), e)
      if (j) { i += RLENGTH + j + length(e) - 1; o = o " "; continue } }
    if (c == q && (i == 1 || substr(s, i - 1, 1) !~ idc)) {
      if (x == "\\") { j = index(substr(s, i + 3), q); i += 2 + j; o = o " "; continue }
      j = index(substr(s, i + 2, 4), q); if (j) { i += 1 + j; o = o " "; continue } }
    o = o c }
  return o }
function scope(   k, s) { s = ""
  for (k = 1; k <= sn; k++) if (st[k] != "-") s = (s == "" ? st[k] : s "." st[k])
  return s }
function up(e) { return sub(/[.][^.]*$/, "", e) ? e : "" }
function rx(s) { gsub(/[.?*+]/, "[&]", s); return s }
function known(r, p, id) {
  if (!((r in byname) || (inchal[id] && (r in hole)))) return 0
  if ((r in prot) && index(p, ".") == 0) return 0
  return !(r in priv) || priv[r] == file[id] }
function resolve(p, id,   e, o, k, r) { e = ns[id]
  while (1) { r = (e == "" ? p : e "." p); if (known(r, p, id)) return r
    if (e == "") break; e = up(e) }
  for (k = split(opened[id], o, " "); k > 0; k--) if (known(o[k] "." p, p, id)) return o[k] "." p
  return "" }
function mark(s, f) { if ((s, f) in field) seen[s, f] = 1 }
function reach(id) { if (!(id in reached)) { reached[id] = 1; queue[++qn] = id } }
function dot(s, f) { mark(s, f); if ((s "." f) in byname) reach(byname[s "." f]) }
BEGIN { idc = "[[:alnum:]_" q ".!?]"; idp = "[[:alnum:]_" q ".]"; id1 = "[[:alpha:]_][[:alnum:]_" q "!?]*"
  tok = id1 "([.]" id1 ")*"; group = "([({[]|⦃) *" id1 "( +" id1 ")* +:"
  bind = "(^|[^[:alnum:]_" q ".!?])(fun|λ|∀|∃!?)( +" id1 ")+"; alt = "(^| )[|] [^|=]*=>"
  member = "^  ([({[]|⦃)?" id1 "( |$)" }
FNR == 1 { cur = 0; chal = FILENAME == "Challenge.lean"; sn = 0; opens = ""; pend = ""; vars = ""; dp = 0; str = 0
  attr = "" }
{ line = clean($0) }
line ~ /^[^[:space:]]/ { d = line; cur = 0; invar = 0
  while (d ~ /^@[[]/ && (k = index(d, "]"))) { attr = attr substr(d, 1, k); d = substr(d, k + 1); sub(/^ +/, "", d) }
  mods = ""; while (match(d, /^(private|protected|public|noncomputable|unsafe|partial|nonrec|meta) +/)) {
    mods = mods " " substr(d, 1, RLENGTH); d = substr(d, RLENGTH + 1) }
  nw = split(d, w, " ")
  if (w[1] ~ /^(def|abbrev|theorem|structure|class|inductive|instance|opaque|example)$/) {
    n = (w[1] ~ /^(instance|example)$/ || w[2] !~ ("^" id1)) ? "_" NR : w[2]
    if (!sub(/^_root_[.]/, "", n) && scope() != "") n = scope() "." n
    cur = ++nd; kind[cur] = w[1]; ns[cur] = up(n); opened[cur] = opens pend; pend = ""; bound[cur] = vars
    inchal[cur] = chal; file[cur] = FILENAME; text[cur] = d
    if (mods ~ /protected/) prot[n]
    if (mods ~ /private/) priv[n] = FILENAME
    head[cur] = chal && w[1] == "theorem" && attr !~ /kills|witness|consistent/
    if (chal && w[1] == "def" && d ~ /:= sorry *$/) hole[n] = cur; else byname[n] = cur
    bundle = (w[1] ~ /^(structure|class)$/) ? n : ""; cf = ""
    if (bundle != "" && d ~ /(^| )extends( |$)/) odd[n] = d
    fields = bundle != "" && d ~ /(^| )where *$/
    attr = ""; next }
  if (d != "") attr = ""
  if (w[1] == "namespace" || w[1] == "section" || w[1] == "mutual") {
    sn++; st[sn] = (w[1] == "namespace") ? w[2] : "-"; so[sn] = opens; sv[sn] = vars }
  else if (w[1] == "end") { if (sn) { opens = so[sn]; vars = sv[sn]; sn-- } }
  else if (w[1] == "open") { o = ""
    for (j = 2; (j in w) && w[j] !~ /^(in|hiding|renaming|[(].*)$/; j++) {
      o = o " " w[j]; for (e = scope(); e != ""; e = up(e)) o = o " " e "." w[j] }
    if (w[nw] == "in") pend = pend o; else opens = opens o }
  else if (w[1] == "variable") { vars = vars " " d; invar = 1 }
  next }
invar { vars = vars " " line; next }
cur { text[cur] = text[cur] " " line
  if (bundle == "") next
  if (!fields) { fields = line ~ /(^| )where *$/; next }
  if (line ~ /^  [^ ]+ ::/) next
  if (line ~ member) {
    m = substr(line, 3); sub(/^([({[]|⦃)/, "", m); k = index(m, " : ")
    y = k ? substr(m, k + 3) : ""; if (k) m = substr(m, 1, k - 1)
    if (m !~ ("^" id1 "( +" id1 ")*$")) { split(m, w, " "); m = w[1] }
    if (m == "deriving") next
    cf = m; for (j = split(m, w, " "); j > 0; j--) {
      field[bundle, w[j]]; names[bundle, ++nf[bundle]] = w[j]; type[bundle, w[j]] = y }
    next }
  if (line ~ /^  [^ ]/) { if (!(bundle in odd)) odd[bundle] = substr(line, 3); next }
  for (j = split(cf, w, " "); j > 0; j--) type[bundle, w[j]] = type[bundle, w[j]] " " line }
END {
  for (h in hole) { t = text[hole[h]]; sub(/ *:= *sorry *$/, "", t); sub(/^[^:]*: */, "", t); split(t, w, " ")
    s = resolve(w[1], hole[h])
    if (s != "" && nf[s] && !(s in odd)) { bundles[s]; holes[h] = s; nb++ }
    else print "unread " h " : " w[1] ((s in odd) ? ", which it cannot read at: " odd[s] : "") }
  for (id = 1; id <= nd; id++) if (head[id]) reach(id)
  for (i = 1; i <= qn; i++) { id = queue[i]; split("", local); split("", skip)
    t = text[id]; if (kind[id] == "theorem") sub(/:=.*/, "", t)
    while (match(t, alt)) t = substr(t, 1, RSTART - 1) " " substr(t, RSTART + RLENGTH)
    b = bound[id] " " t
    while (match(b, group)) { m = substr(b, RSTART, RLENGTH); b = substr(b, RSTART + RLENGTH)
      sub(/^([({[]|⦃) */, "", m); sub(/ *:$/, "", m); s = ""
      if (match(b, "^ +" tok)) { s = substr(b, 1, RLENGTH); sub(/^ +/, "", s); s = resolve(s, id) }
      for (j = split(m, w, " "); j > 0; j--) { skip[w[j]]; if (s in bundles) local[w[j]] = s } }
    b = " " t
    while (match(b, bind)) { m = substr(b, RSTART, RLENGTH); b = substr(b, RSTART + RLENGTH)
      for (j = split(m, w, " "); j > 1; j--) skip[w[j]] }
    b = "   " t
    while (match(b, tok)) { pre = substr(b, RSTART - 1, 1); pre3 = RSTART > 3 ? substr(b, RSTART - 3, 3) : ""
      x = substr(b, RSTART, RLENGTH); b = substr(b, RSTART + RLENGTH); n = split(x, c, ".")
      if (pre ~ idp || pre3 == " | ") continue
      if (c[1] in local) { if (n > 1) dot(local[c[1]], c[2]); continue }
      if ((c[1] in skip) || (n == 1 && b ~ /^ *:([^:=]|$)/)) continue
      for (k = n; k > 0; k--) { p = c[1]; for (j = 2; j <= k; j++) p = p "." c[j]
        if ((r = resolve(p, id)) == "") continue
        if (k < n && (r in holes)) dot(holes[r], c[k + 1])
        if (k < n && (r in bundles)) mark(r, c[k + 1])
        if (r in byname) reach(byname[r])
        break } } }
  for (more = 1; more; ) { more = 0
    for (s in bundles) for (j = 1; j <= nf[s]; j++) if ((s, names[s, j]) in seen) for (k = 1; k <= nf[s]; k++) {
      f = names[s, k]
      if (!((s, f) in seen) && type[s, f] ~ /^ *(Type|Sort)/ &&
          type[s, names[s, j]] ~ ("(^|[^[:alnum:]_" q ".])" rx(f) "([^[:alnum:]_" q "!?]|$)")) {
        seen[s, f]; more = 1 } } }
  if (!qn || !nb) print "unread no headline or no bundle"
  for (s in bundles) for (j = 1; j <= nf[s]; j++) if (!((s, names[s, j]) in seen)) print s "." names[s, j] }
' Challenge.lean $(git ls-files -- 'Linger/*/CoreSpec.lean' 'Linger/*/CoreSpec/*.lean' \
  'Linger/*/WorldSpec.lean' 'Linger/*/WorldSpec/*.lean') /dev/null)"
unread="$(printf '%s\n' "$unstated" | sed -n 's/^unread //p')"
[ -z "$unread" ] || fail "the field gate cannot read a hole's bundle: $(printf '%s\n' "$unread" | sort | tr '\n' ';')"
[ -z "$unstated" ] || fail "a bundle's field is projected in no headline: $(printf '%s\n' "$unstated" | sort | tr '\n' ';')"
