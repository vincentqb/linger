VT_ALL_RE='^[[:space:]]*(meta[[:space:]]+)*import[[:space:]]+all[[:space:]]+'
VT_FRIEND_EXACT='packages/terminal/Terminal/CoreCode/Vt.lean packages/terminal/Terminal/CoreCode/Render.lean packages/terminal/Terminal/CoreCode/Mediation.lean Linger/Session/CoreCode/Checkpoint.lean packages/terminal/Terminal/CoreCode/Replay.lean packages/terminal/Terminal/CoreCode/Parser.lean'
VT_FRIEND_DIRS='Theorems/'
VT_FRIEND_RE='^(Linger/[^/]+|packages/terminal/Terminal)/(Proofs|Tests)/|^packages/terminal/Terminal/Theorems/'
code_grep "$VT_ALL_RE" '*.lean' \
| awk -F: -v seed='packages/terminal/Terminal/CoreCode/Vt.lean' -v exact="$VT_FRIEND_EXACT" -v dirs="$VT_FRIEND_DIRS" \
    -v friend_re="$VT_FRIEND_RE" \
    "$IMPORT_AWK"'
  BEGIN { ne = split(exact, E, " "); nd = split(dirs, D, " ") }
  { tgt = import_mod($3); gsub(/[.]/, "/", tgt)
    if (tgt ~ /^Terminal[/]/) tgt = "packages/terminal/" tgt
    n++; src[n] = $1; ln[n] = $2; raw[n] = $3; dst[n] = tgt ".lean" }
  END {
    q[1] = seed; inset[seed] = 1; qn = 1
    for (qi = 1; qi <= qn; qi++)
      for (i = 1; i <= n; i++)
        if (dst[i] == q[qi] && !(src[i] in inset)) {
          inset[src[i]] = 1; via[src[i]] = i; qn++; q[qn] = src[i] }
    bad = 0
    for (i = 1; i <= n; i++) {
      f = src[i]
      if (!(f in inset) || (f in seen)) continue
      seen[f] = 1
      ok = 0
      for (j = 1; j <= ne; j++) if (f == E[j]) ok = 1
      for (j = 1; j <= nd; j++) if (substr(f, 1, length(D[j])) == D[j]) ok = 1
      if (f ~ friend_re) ok = 1
      if (ok) continue
      bad++
      printf "  %s has all-access to Terminal.Vt -- its private fields, its\n", f
      printf "  private constructor and Vt.ofDecoded -- by this chain of import all:\n"
      for (cur = f; cur != seed; cur = dst[via[cur]])
        printf "    %s:%s:%s\n", src[via[cur]], ln[via[cur]], raw[via[cur]] }
    for (j = 1; j <= ne; j++)
      if (!(E[j] in inset)) { bad++
        printf "  %s is a RECORDED friend that no longer reaches Terminal.Vt", E[j]
        printf " (renamed, moved, or its import all went)\n" }
    if (bad > 0) printf "  permitted: %s -- plus anything under: %s, or matching %s\n", exact, dirs, friend_re
    exit (bad == 0 ? 0 : 1) }' >&2 \
  || fail "the Terminal.Vt friend set changed (import all TRANSITS: it re-grants whatever the imported module itself has all-access to)"
