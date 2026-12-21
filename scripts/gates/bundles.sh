# Each bundle is pinned in Lean, where the build checks it: each field `f := N` of a bundle
# `def X : T where` in a CoreCode module, and each name `def f : T := X.f` that module defines as
# one, needs a theorem `X_f` of a Proofs module of its component stating `X.f = N` (`X.f = f`) by
# `rfl`, pointwise or not, with N named in full or by its last parts. A field changed to another
# function fails the build, and a pin deleted fails here: a pin counts only in its own component,
# since two components' bundles may share a name and a pin's text, as `Linger.Session.impl` and
# `Linger.App.Serve.impl` share `impl_State : impl.State = State`.
# shellcheck disable=SC2086  # deliberate word split, as in code_grep
pins="$(awk '
  function rx(s) { gsub(/[.?*+]/, "[&]", s); return s }
  function tail(n,   k, p, i, s) { k = split(n, p, "."); s = ""
    for (i = 1; i < k; i++) s = "(" s rx(p[i]) "[.])?"
    return s rx(p[k]) }
  function need(x, f, n,   k) { k = c[2] " " x "_" f ": " x "." f " = " n; named[k] = c[2] " " x "_" f
    wants++; want[k] = "^theorem " rx(x "_" f) "( .*)? : [(]?" rx(x "." f) "( [^=]*)? = " tail(n) "( [^=]*)? := rfl$" }
  function flush() { gsub(/[[:space:]]+/, " ", t); split(t, q, " ")
    if (t ~ / := rfl$/) have[c[2] " " q[2], ++count[c[2] " " q[2]]] = t; t = "" }
  { d = $0; sub(/^(@[[][^]]*[]] )?((public|private|protected) )?(noncomputable )?/, "", d) }
  FNR == 1 { flush(); b = ""; split(FILENAME, c, "/") }
  FILENAME ~ /[/]CoreCode/ {
    if (d ~ /^def [^ ]+ : [^:]+ where$/) { split(d, w, " "); b = w[2]; bundle[FILENAME, b]; next }
    if (b != "" && $0 ~ /^  [^ ]+ := [[:alpha:]_][^ ]*$/) { need(b, $1, $3); next }
    if ($0 !~ /^  /) b = ""
    if (d ~ /^def / && $(NF - 1) == ":=" && split($NF, p, ".") == 2 && (FILENAME, p[1]) in bundle) {
      split(d, w, " "); if (w[2] == p[2]) need(p[1], p[2], p[2]) } }
  FILENAME ~ /[/]Proofs[/]/ {
    if (t != "" && $0 ~ /^ /) { t = t " " $0; next }
    flush(); if (d ~ /^theorem /) t = d }
  END { flush(); if (!wants) print "no bundle found"
    for (k in want) { ok = 0; n = named[k]
      for (i = 1; i <= count[n] && !ok; i++) ok = (have[n, i] ~ want[k])
      if (!ok) print k } }' \
  $(git ls-files -- 'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/Proofs/*.lean') /dev/null)"
[ -z "$pins" ] || fail "a bundle's field has no rfl pin in a Proofs module: $(printf '%s\n' "$pins" | sort | tr '\n' ';')"
# A title is composed from the specification alone and the cut between glyphs (`Terminal.Cut`),
# which every title linger writes takes and which imports only `Terminal.CoreSpec`.
import_closure Linger/Display/CoreCode/Title.lean 'import Linger.Target.CoreSpec;import Linger.Display.CoreSpec;import Terminal.CoreCode.Cut;'
import_closure Linger/Os/CoreCode/Env.lean 'public import Linger.Os.CoreSpec;'
