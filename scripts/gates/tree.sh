# Program and test sources stay Lean; pre-commit is an external framework.
# `scripts/` holds the shell verifier, while `Verify/` holds the executable suites.
if git ls-files '*.py' | grep -q .; then
  git ls-files '*.py'
  fail "a .py file is tracked; the suites and the coverage gate are Lean (see Verify/)"
fi

# Avoid the Tests/tests collision on case-insensitive filesystems and keep
# production modules under the project namespace.
git ls-files 'Tests/*' 'Linger/*/Tests/*' | grep -qvE '\.lean$' \
  && fail "a non-Lean file under a Tests/ directory (orchestration belongs in scripts/)" || true
git ls-files 'scripts/*' | grep -qvE '\.sh$' \
  && fail "a non-shell file under scripts/ (Lean suites belong in Verify/)" || true
git ls-files 'tests/*' 'Tools/*' 'Manager/*' 'Tests/*' 'Linger/Core/*' 'Linger/Runtime/*' \
    'Linger/Tools/*' 'Linger/Manager/*' | grep -q . \
  && fail "legacy directory: use scripts/, or a component under Linger/" || true

# A module's role is the first component of its name that is `CoreSpec`, `CoreCode`,
# `WorldSpec` or `WorldCode`, and the roles' gates above hold each role to its rules; any other
# module is tooling, held to none of them, which no program module can import. So each module of a
# component or a package has its role right below the component or the package's root, or is a
# proof, a test, a suite, or a package's solution or one of its parts under `Theorems/`, and no
# module of the program is tooling by a misplaced name.
layout_bad="$( { git ls-files -- 'Linger/*.lean' | awk -F/ '{ print $3 "\t" $0 }'
    git ls-files -- 'packages/*/*/*.lean' \
      | awk -F/ '{ print ($4 == "Theorems" && NF > 4 ? "Theorems/" : $4) "\t" $0 }'; } \
  | awk -F'\t' '$1 !~ /^(CoreSpec|CoreCode|WorldSpec|WorldCode|Proofs|Tests|Suites)([.]lean)?$/ \
      && $1 != "Solution.lean" && $1 != "Theorems/" { print "  " $2 }')"
[ -z "$layout_bad" ] || {
  printf '%s\n' "$layout_bad" >&2
  fail "a module has no role below its component: name it <component>/<role>/..., or move it under Proofs/, Tests/ or Suites/"; }

# Every declaration name cited in backticks must resolve to a declaration, in every tracked
# `.lean` file, comments included. This is gated rather than reviewed because reviewing it
# produced a FALSE CLEAN: a one-off check grepped each name with
# `git grep -w`, which matches prose and comments, so `scrollbackAnsi_le`, which a document
# and two code comments named and nothing then declared, satisfied it. A doc that promises a
# theorem is unfalsifiable until something looks for the declaration, so this looks for
# `theorem|lemma|def|abbrev`.
#
# Basenames, because a citation is written unqualified while the declaration sits in a
# namespace; a qualified citation such as `Wire.decode_encode_chunked` is checked by its
# basename too. CamelCase names (types, structures) and file/section names are skipped:
# the target here is the `snake_case` claim names, which is what a reader would try to
# look up. Two lists hold names cited but not declared in Lean here: claims a comment states
# are absent, which must stay undeclared, and names from C, Zig, the Lean toolchain, GitHub
# or ExactJSON, the keys of a session's record, plus one lemma-name prefix. Every listed name must
# still be cited, so an extraction that finds nothing fails too.
cite_absent='mmap_id_gridAnsi sb_csiDispatch_any load_legacy_save save_no_legacy'
cite_foreign="lean_chmod lean_io_process_get_pid pid_t tty_do_resize screen_resize_y close_range \
  native_decide lean_exe workflow_dispatch org_ foldl_append sd_notify status_text codec_extTreeMap \
  render_no_control started_by derive_json tty_check_change kinfo_proc f_raw lean_run_main \
  uu_siglist do_erase_display do_erase_line input_restore_state ws_col srm_OPT_ALTBUF_CURSOR \
  clear_screen screen_write_clearscreen screen_write_clearendofscreen screen_erase_in_display \
  screen_move_into_scrollback screen_index screen_scroll drop_scrollback screen_write_clearhistory \
  screen_alternate_on screen_alternate_off screen_clear_scrollback character_replacement \
  screen_resize window_pane_resize set_geometry screen_restore_cursor screen_toggle_screen_buffer \
  pending_wrap do_wrap screen_ensure_bounds screen_write_cursormove"
cite_scan() {                                # file:line:basename per backticked snake_case name
  git grep -noE '`[A-Za-z][A-Za-z0-9_.]*`' -- '*.lean' \
  | awk -F: '{ name = $3; gsub(/`/, "", name); base = name; sub(/.*[.]/, "", base)
      if (name !~ /[.](md|lean|sh)$/ && ((name ~ /^[a-z]/ && name ~ /_/) || base ~ /^[a-z][A-Za-z0-9]*_/))
        print $1 ":" $2 ":" base }'
}
thm_decls="$(git grep -hoE '^ *(public )?(private )?(theorem|lemma|def|abbrev) [A-Za-z][A-Za-z0-9_.]*' \
  -- '*.lean' | sed 's/.*[[:space:]]//; s/.*[.]//' | sort -u)"
# Verify/Coverage.lean backs each renderer and replay reference with the claims covering
# it; those resolve too. The rows are counted, so a row the extraction misses fails.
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
        print "Verify/Coverage.lean:emitters:" name } }
    print "#rows " rows }' Verify/Coverage.lean)"
[ "$(printf '%s\n' "$emitter_claims" | sed -n 's/^#rows //p')" = 47 ] \
  || fail "Verify/Coverage.lean's emitter table no longer reads as its 47 rows"
{ printf '%s\n' "$thm_decls" '#cites'; cite_scan; printf '%s\n' "$emitter_claims" | grep -v '^#rows '; } \
| CITE_ABSENT="$cite_absent" CITE_FOREIGN="$cite_foreign" awk -F: '
  BEGIN { n = split(ENVIRON["CITE_ABSENT"], L, " "); for (i = 1; i <= n; i++) absent[L[i]] = 1
          n = split(ENVIRON["CITE_FOREIGN"], L, " "); for (i = 1; i <= n; i++) foreign[L[i]] = 1 }
  !cites { if ($0 == "#cites") cites = 1; else declared[$0] = 1; next }
  ($3 in absent) || ($3 in foreign) { cited[$3] = 1; next }
  !($3 in declared) { printf "  %s:%s cites `%s`, which is declared nowhere\n", $1, $2, $3; bad = 1 }
  END {
    for (name in absent) if (name in declared) {
      printf "  `%s` is declared, but a comment states that it is absent\n", name; bad = 1 }
    for (name in absent) if (!(name in cited)) {
      printf "  `%s` is listed as absent but nothing cites it\n", name; bad = 1 }
    for (name in foreign) if (!(name in cited)) {
      printf "  `%s` is listed as foreign but nothing cites it\n", name; bad = 1 }
    exit bad }' >&2 \
  || fail "a cited declaration does not exist — repoint the citation, or list a claim stated as absent in cite_absent"
