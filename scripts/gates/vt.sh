# The `Vt` friend set — who may forge a `Vt`. `import all M` grants M's OWN all-access
# set, including whatever M has all-access to, so **`import all` TRANSITS** and
# `git grep -l 'import all Terminal.Vt'` is NOT an enumeration of the friend set.
# Measured in the real position, not a scratch file: one added
# `import all Terminal.Render` in `Linger/Session/WorldCode/Client.lean` plus a five-field
# `{ cols := 0, rows := 0, grid := #[], … }` gives `./lake build linger` exit 0 AND
# `sh scripts/gates.sh` exit 0. Two hops is the same: `import all Linger.Display.Proofs.Listing` from
# a file holding neither `import all Terminal.Vt` nor `import all Terminal.Render`
# compiles the identical forge. As with the toolkit's import closure above, the compiler
# consents, so a grep is the only possible oracle: without one, joining the friend set
# would cost one line that nothing objected to, and `private` on 20 fields would be worth
# one line of anyone's diff.
#
# CLOSURE, not edges. Transit follows `import all` edges ONLY (measured:
# `import all Linger.Session` — a plain `public import`er of `Vt` — does not
# transit, and neither does the `Linger` umbrella, whose imports are all `public`), so
# the closure over those edges IS the friend set and nothing else can widen it. Gating
# the edges instead would mean recording all of them, though few matter, and
# would fire on every legitimate rewire of the `packages/terminal/Terminal/Proofs/Render/*` chain — noise on the
# common change, which is how a gate stops being read.
#
# The permitted region is an EXACT file list plus the proof and fixture directories,
# linger's `Theorems/` and the terminal package's, and each component's `Proofs/` and
# `Tests/`, and that split is by edit frequency: commits add a `.lean` under those more often
# than one beside `Vt`, and few of those join the closure. So a per-file list over
# `Theorems/**` would be edited reflexively, while the core list changes rarely, which
# is what makes it a checkpoint. The proof and fixture directories are friends BY
# DECLARATION (see `packages/terminal/Terminal/CoreCode/Vt.lean`, "## Every door"), and a component's `Tests/` deliberately forges invalid
# states in its negative fixtures, so listing its files one by one would gate a
# non-property. Everything else is outside and fail-closed — `Verify/**`, each component's
# `Suites/`, `Linger/App/WorldCode/Main.lean`, every shell and the other component modules. Replay joins only
# to read shared immutable rows.
# The suites are outside deliberately: a pty suite asserts on bytes the real binary
# emitted, so a forged `Vt` there would be an assertion about a state the binary cannot
# reach — the very bug the seal exists to prevent.
#
# EXACT means both directions, as with the toolkit lists above: a recorded friend
# that stops reaching `Vt` fails too, so a future step taking a friend import out is a
# reviewable edit here rather than a silent one. No cardinality number is recorded: a
# count is blind to identity, so it would pass one friend swapped for another.
#
# The regex is deliberately LOOSER than column 0, because `  import all Foo` (leading
# spaces) and `meta import all Foo` both compile — measured, along with the two that do
# not: `public import all` and `private import all` are rejected by Lean, and a tab is
# refused before it reaches here. Anchoring at column 0 would leave a one-space evasion.
# The prose hazard the loose regex used to buy is now `code_grep`'s, not this gate's —
# a backticked `import all Foo` anywhere in a docstring is invisible to it. What
# survives is narrower and still worth writing down: do not begin a docstring line with
# a BARE, unbackticked `import all`.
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
    # Breadth-first BACKWARDS from the seal, so via[] is a shortest witness chain and
    # the two-hop case prints as the two hops it is rather than as one bare filename.
    q[1] = seed; inset[seed] = 1; qn = 1
    for (qi = 1; qi <= qn; qi++)
      for (i = 1; i <= n; i++)
        if (dst[i] == q[qi] && !(src[i] in inset)) {
          inset[src[i]] = 1; via[src[i]] = i; qn++; q[qn] = src[i] }
    bad = 0
    for (i = 1; i <= n; i++) {   # input order: git grep sorts, so the report is stable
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
