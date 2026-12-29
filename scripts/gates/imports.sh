# Import gates read the module header: `module_imports` gives its import lines, and
# `import_closure <file> <imports>` pins a module's exact imports, so that taking one out, as adding
# one, is a reviewable edit here. The challenge library's audit already holds every module to its
# role's imports (`CoreCode` imports only `CoreSpec` and `CoreCode`, and so on), and a package
# imports nothing of linger's, so these pin what roles do not: which pure modules a policy reads.
import_re='^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+'
module_imports() {
  # Imports precede the module body. Stop at `public section` so a later
  # multiline help string such as "import [SAVE]" is not a module dependency.
  code_grep "$import_re|^[[:space:]]*public[[:space:]]+section([[:space:]]|$)" "$@" \
  | awk -F: '
      $3 ~ /^[[:space:]]*public[[:space:]]+section([[:space:]]|$)/ { body[$1] = 1; next }
      !body[$1] { print }'
}
# import_mod(line) is the module an import line names: the line less its modifiers,
# `all` and a trailing `--` comment, which Lean accepts after the name. Each gate that
# maps import lines to modules prepends IMPORT_AWK to its awk program, so all share one
# parse, as all share code_grep.
IMPORT_AWK='
function import_mod(line) {
  sub(/^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?/, "", line)
  sub(/[[:space:]]+--.*/, "", line); sub(/[[:space:]]+$/, "", line)
  return line }'
import_closure() {
  # Read through `code_grep`: a backticked quotation cannot satisfy the gate.
  # Include leading whitespace, because an indented import still compiles.
  # ';'-joined to keep the diagnostic one line.
  tk_got="$(module_imports "$1" | sed 's/^[^:]*:[0-9]*://' | tr '\n' ';')"
  [ "$tk_got" = "$2" ] || { \
    printf '  %s import lines:\n' "$1" >&2; \
    { module_imports "$1" >&2 || printf '    (none)\n' >&2; }; \
    printf '  want: %s\n   got: %s\n' "${2:-(no imports)}" "${tk_got:-(no imports)}" >&2; \
    fail "$1 left its declared import closure — review the library boundary"; }
}
# Named targets must build the promised roots, not just happen to succeed.
# Read declaration lines through code_grep, then compare their verbatim Name
# literals: multiple backticks on a roots line are Lean syntax, not prose.
library_decl() {                             # `lean_lib $1` with its indented fields, in $2 or lakefile.lean
  lake_decl lean_lib "$1" "${2:-lakefile.lean}"
}
lake_decl() {                                # `$1 $2` (`package linger`) with its indented fields, in $3 or lakefile.lean
  code_grep '.' "${3:-lakefile.lean}" \
    | sed 's/^[^:]*:[0-9]*://' \
    | awk -v kind="$1" -v name="$2" '
        /^--/ { next }
        /^(@[[][^]]*[]][[:space:]]+)?[a-z_]+[[:space:]]/ {
          sub(/^@[[][^]]*[]][[:space:]]+/, ""); active = ($1 == kind && $2 == name)
          if (active) { $1 = $1; printf "%s ", $0 }
          next
        }
        /^[[:space:]]/ { if (active) { $1 = $1; printf "%s ", $0 }; next }
        { active = 0 }'
}
library_roots() {
  lr_got="$(library_decl "$1")"
  [ "$lr_got" = "lean_lib $1 where roots := $2 ${3:+$3 }" ] \
    || fail "$1 lost its independent library roots or options: $lr_got"
}
# Every library but Verify shares implementationOptions, which turns on linter.missingDocs:
# the libraries overlap, and Lake builds a module with one containing library's options.
# scripts/verify.sh also checks every Linger module outside Proofs/ and Tests/ directly; the
# globs below build those two with these options.
[ "$(library_decl Linger)" = "lean_lib Linger where leanOptions := implementationOptions " ] \
  || fail "the Linger library lost implementationOptions: $(library_decl Linger)"
# The checks of linger's world claims are a default target, so every build compiles them: the
# Checks library builds exactly each component's `WorldCode/Checks.lean`, which no program module
# imports, and `Verify.Checks`, the root of the checks executable, runs them. No program module
# imports the modules below a `WorldCode/Checks` either, such as the hang guard the checks wait
# under (`Os.WorldCode.Checks.Guard`), which the modules of checks, the suites' harness and the
# shim's smoke tests import.
checks_want="$(git ls-files -- 'Linger/*/WorldCode/Checks.lean' | sed 's/[.]lean$//; s#/#.#g' \
  | awk '{ printf "%s`%s", (NR > 1 ? ", " : ""), $0 }')"
[ -n "$checks_want" ] || fail "no module holds linger's checks"
[ "$(library_decl Checks)" = "lean_lib Checks where roots := #[$checks_want] leanOptions := implementationOptions " ] \
  || fail "the Checks library must build exactly each WorldCode/Checks.lean: $(library_decl Checks)"
checks_imported="$(module_imports '*/CoreSpec*.lean' '*/CoreCode*.lean' '*/WorldSpec*.lean' \
    '*/WorldCode*.lean' ':!*/WorldCode/Checks.lean' ':!*/WorldCode/Checks/*' Linger.lean \
  | awk -F: "$IMPORT_AWK"'
  import_mod($3) ~ /[.]WorldCode[.]Checks([.]|$)/ { print "  " $1 ": " $3 }')"
[ -z "$checks_imported" ] || {
  printf '%s\n' "$checks_imported" >&2
  fail "a module of the program imports a module of checks, whose code would then ship in linger"; }
# The challenge library is the challenges' and the checks', never the program's or its proofs':
# each challenge takes `meta import SoftwareChallenge`, each module of checks, a component's or a
# package's `WorldCode/Checks.lean`, `meta import SoftwareChallenge.Attributes`, and each driver
# that runs checks, `Verify/Checks.lean` and `packages/os/OsChecks.lean`, those two and `import
# SoftwareChallenge.Tests`; any other import of one of its modules, plain, public, private or meta,
# fails, so no program, proof or suite module reaches the library's tactics, attributes or runner.
challenge_imports="$(module_imports '*.lean' | awk -F: "$IMPORT_AWK"'
  { file = $1; line = $0; sub(/^[^:]*:[0-9]*:/, "", line)
    if (import_mod(line) !~ /^SoftwareChallenge([.]|$)/) next
    sub(/[[:space:]]+--.*/, "", line); sub(/^[[:space:]]+/, "", line); sub(/[[:space:]]+$/, "", line)
    if (file ~ /^(packages[/][^/]+[/])?Challenge[.]lean$/ && line == "meta import SoftwareChallenge") next
    if (file ~ /^(Linger[/][^/]+|packages[/][^/]+[/][^/]+)[/]WorldCode[/]Checks[.]lean$/ \
        && line == "meta import SoftwareChallenge.Attributes") next
    if (file ~ /^(Verify[/]Checks|packages[/]os[/]OsChecks)[.]lean$/ \
        && (line == "meta import SoftwareChallenge.Attributes" || line == "import SoftwareChallenge.Tests")) next
    print "  " $1 ":" $2 ": " line }')"
[ -z "$challenge_imports" ] || {
  printf '%s\n' "$challenge_imports" >&2
  fail "a module imports the challenge library outside the challenges, the modules of checks and the drivers that run them"; }
# Linger's modules and each package's library are libraries another project imports, so none
# reaches a challenge, a module named `Challenge` (linger's, a package's, or a dependency's such as
# ExactJSON's `RPC.Challenge`), the headline proofs (`Theorems`) or the verifier (`Verify`); only
# the suites under `Linger/*/Suites/`, which the verifier runs, import its harness.
library_reach="$(module_imports 'Linger/*.lean' 'packages/*/*/*.lean' | awk -F: "$IMPORT_AWK"'
  { file = $1; mod = import_mod($3)
    if (mod ~ /(^|[.])Challenge$/ || mod ~ /^Theorems([.]|$)/) { print "  " $1 ":" $2 ": " mod; next }
    if (mod ~ /^Verify([.]|$)/ && file !~ /^Linger[/][^/]+[/]Suites[/][^/]+[.]lean$/) print "  " $1 ":" $2 ": " mod }')"
[ -z "$library_reach" ] || {
  printf '%s\n' "$library_reach" >&2
  fail "a library module imports a challenge, a headline proof or the verifier"; }
[ "$(git grep -c 'def implementationOptions : Array LeanOption := #\[⟨`linter.missingDocs, true⟩\]$' -- lakefile.lean)" = lakefile.lean:1 ] \
  || fail "implementationOptions no longer enables linter.missingDocs"
# Each package under packages/ builds with linger's options and its own statement step, and
# shares the checkout's packages, so its code meets the same bar and building it alone fetches
# nothing.
for p in $checkout_packages; do
  pkg="packages/$p"
  grep -qx "package $p where" "$pkg/lakefile.lean" || fail "$pkg/lakefile.lean does not declare package $p"
  for opt in '⟨`autoImplicit, false⟩' '⟨`relaxedAutoImplicit, false⟩' '⟨`warningAsError, true⟩' \
      '⟨`linter.extra.unreachableTactic, true⟩' '⟨`linter.redundantVisibility, true⟩' \
      '⟨`linter.extra.unnecessarySeqFocus, true⟩' 'packagesDir := "../../.lake/packages"' \
      'def implementationOptions : Array LeanOption := #[⟨`linter.missingDocs, true⟩]' \
      '@[default_target] target statement pkg : Unit := do'; do
    grep -qF "$opt" "$pkg/lakefile.lean" || fail "$pkg/lakefile.lean lost $opt"
  done
  for file in Challenge.lean lake-manifest.json lean-toolchain .lean-fmt.toml; do
    [ -n "$(git ls-files -- "$pkg/$file")" ] || fail "$pkg has no tracked $file"
  done
  cmp -s lean-toolchain "$pkg/lean-toolchain" || fail "$pkg/lean-toolchain differs from linger's"
  cmp -s .lean-fmt.toml "$pkg/.lean-fmt.toml" || fail "$pkg/.lean-fmt.toml differs from linger's"
done
# With `set_option` banned, the package's options and these declarations' fields are every
# option a module is built with, so each declaration that can carry options is pinned.
[ "$(lake_decl package linger)" = "package linger where leanOptions := #[⟨\`autoImplicit, false⟩, ⟨\`relaxedAutoImplicit, false⟩, ⟨\`warningAsError, true⟩, ⟨\`linter.extra.unreachableTactic, true⟩, ⟨\`linter.redundantVisibility, true⟩, ⟨\`linter.extra.unnecessarySeqFocus, true⟩] " ] \
  || fail "the package options changed: $(lake_decl package linger)"
[ "$(library_decl Verify)" = "lean_lib Verify where " ] \
  || fail "the Verify library gained fields: $(library_decl Verify)"
for exe in "linger \`Linger.App.WorldCode.Main" "lingertest \`Linger.Os.Suites.Shim" "suites \`Verify.Main" "checks \`Verify.Checks"; do
  [ "$(lake_decl lean_exe "${exe% *}")" = "lean_exe ${exe% *} where root := ${exe#* } " ] \
    || fail "the ${exe% *} executable must declare only its root: $(lake_decl lean_exe "${exe% *}")"
done
# Proofs and fixtures build every module under their directories, so every module is
# checked without a root module importing it: the legacy `Theorems/` tree and each
# component's `Proofs/` and `Tests/`, in component order. The glob omits the root
# itself, so a Theorems.lean or Tests.lean would never be built. A default target's roots are
# what `lake lint --builtin-lint` lints, so Theorems names each module of `Theorems/` as one.
lib_globs() {                                # lib_globs <lib> <component subdirectory>
  lg_roots=''
  [ "$1" != Theorems ] || lg_roots="roots := #[$(git ls-files -- 'Theorems/*.lean' \
    | sed 's/[.]lean$//; s#/#.#g' | awk '{ printf "%s`%s", (NR > 1 ? ", " : ""), $0 }')] "
  lg_parts=''
  [ -z "$(git ls-files -- "$1/*.lean")" ] || lg_parts=".submodules \`$1"
  for lg_c in $(git ls-files -- "Linger/*/$2/*.lean" | cut -d/ -f2 | sort -u); do
    lg_parts="${lg_parts:+$lg_parts, }.submodules \`Linger.$lg_c.$2"
  done
  printf 'lean_lib %s where %sglobs := #[%s] leanOptions := implementationOptions ' "$1" "$lg_roots" "$lg_parts"
}
for lib in 'Theorems Proofs' 'Tests Tests'; do
  lr_lib="${lib% *}"; lr_dir="${lib#* }"
  lr_want="$(lib_globs "$lr_lib" "$lr_dir")"
  lr_got="$(library_decl "$lr_lib")"
  [ "$lr_got" = "$lr_want" ] \
    || fail "the $lr_lib library must build exactly the $lr_dir directories: want $lr_want, got $lr_got"
  [ -z "$(git ls-files -- "$lr_lib.lean")" ] \
    || fail "$lr_lib.lean is tracked, but the $lr_lib library builds only the modules under its directories"
done

# Check every member of the proof family, not only the root headers: an
# intermediate VT or renderer lemma must not pull session policy into the target. The cut between
# glyphs (`Terminal.Cut`) is a member: the door's title and a title linger writes rest on its
# lemmas, and it imports only `Terminal.CoreSpec`.
module_imports packages/terminal/Terminal/Proofs/Vt.lean 'packages/terminal/Terminal/Proofs/Vt/*' packages/terminal/Terminal/Proofs/Mediation.lean packages/terminal/Terminal/Proofs/Title.lean \
  packages/terminal/Terminal/Proofs/Replay.lean packages/terminal/Terminal/Proofs/Parser.lean packages/terminal/Terminal/Proofs/Render.lean 'packages/terminal/Terminal/Proofs/Render/*' \
  packages/terminal/Terminal/Proofs/Conform/Parse.lean packages/terminal/Terminal/Proofs/Marked.lean packages/terminal/Terminal/Proofs/Cut.lean \
| awk -F: "$IMPORT_AWK"'
  { mod = import_mod($3)
    if (mod !~ /^(Terminal[.](CoreCode[.](Vt|Render|Mediation|Title|Replay|Parser|Cut)|CoreSpec([.]Classes)?)|Terminal[.]Proofs[.]((Vt|Render)([.][[:alnum:]_]+)*|Mediation|Title|Replay|Parser|Marked|Cut|Conform[.]Parse)|Init[.]Data[.]String[.]Legacy)$/) {
      print "  " $0; bad = 1
    }
  }
  END { exit bad }' >&2 || fail "the VT proofs import outside the standalone library boundary"

# Entry and manager policies have explicit, small import closures. `main`
# composes their executors with the session backend. The session library never
# imports them, even through an intermediate module: every library import stays in
# the closure that the check after `Linger.lean`'s list below declares.
import_closure Linger/Import/CoreSpec.lean 'public import Linger.Session.CoreSpec;'
import_closure Linger/Import/CoreCode/Resurrect.lean 'public import Linger.Import.CoreSpec;import Linger.Target.CoreCode.Name;import Linger.Display.CoreCode.Status;public import Terminal.CoreCode.Vt;public import Linger.Session.CoreSpec;import Linger.Target.CoreSpec;'
import_closure Linger/Selector/CoreCode/Fetch.lean 'public import Linger.Selector.CoreSpec;'
import_closure Linger/Selector/CoreSpec.lean 'public import Linger.Display.CoreSpec;public import Linger.Os.CoreSpec;public import Linger.Target.CoreSpec;public import Input.CoreSpec;public import Fuzzy.CoreSpec;'
import_closure packages/fuzzy/Fuzzy/CoreCode.lean 'public import Fuzzy.CoreSpec;'
import_closure packages/fuzzy/Fuzzy/CoreSpec.lean ''
import_closure Linger/Selector/CoreCode/Picker.lean 'import Input.CoreCode;public import Linger.Selector.CoreSpec;import Fuzzy.CoreCode;import Linger.Display.CoreCode.Listing;public import Linger.Display.CoreSpec;import Linger.Target.CoreCode.Remote;import Terminal.CoreCode.Vt;import Terminal.CoreCode.Render;import Linger.Display.CoreCode.View;import ExactJSON.Codec;import ExactJSON.Solution.Read;import ExactJSON.Solution.Framing;public import Linger.Selector.CoreCode.Fetch;'
import_closure Linger/Display/CoreCode/View.lean 'public import Linger.Display.CoreSpec;import Linger.Display.CoreCode.Status;'
import_closure Linger/Display/CoreSpec.lean 'public import Terminal.CoreSpec;public import ExactJSON.Value;public import Linger.Target.CoreSpec;'
import_closure Linger/Display/CoreCode/Status.lean 'public import Linger.Display.CoreSpec;'
import_closure packages/input/Input/CoreCode.lean 'public import Input.CoreSpec;'
import_closure packages/input/Input/CoreSpec.lean ''
import_closure packages/input/Input/Proofs.lean 'public import Input.CoreCode;import all Input.CoreCode;'
import_closure packages/os/Os/CoreSpec.lean ''
import_closure packages/os/Os/CoreCode/Wait.lean ''
import_closure packages/os/Os/CoreCode/Listen.lean 'public import Os.CoreSpec;'
import_closure Linger/App/CoreCode/Entry.lean 'public import Linger.App.CoreSpec.Commands;'
import_closure Linger/App/CoreSpec.lean 'public import Linger.Os.CoreSpec;public import Linger.Session.CoreSpec;public import Linger.Display.CoreSpec;public import Linger.Import.CoreSpec;public import Linger.Selector.CoreSpec;public import Linger.App.CoreSpec.Screen;public import Linger.App.CoreSpec.Commands;public import Linger.App.CoreSpec.Patience;public import Linger.App.CoreSpec.Remote;public import Linger.App.CoreSpec.Relay;public import Linger.App.CoreSpec.Serve;public import Linger.App.CoreSpec.Frozen;public import ExactJSON.Value;public import ExactJSON.Canonical;public import ExactJSON.RPC.Spec;'
import_closure Linger/App/CoreSpec/Commands.lean 'public import Linger.Os.CoreSpec;public import Linger.Session.CoreSpec;public import Linger.Session.CoreSpec.Attach;'
import_closure Linger/App/CoreSpec/Frozen.lean 'public import Linger.App.CoreSpec.Remote;public import Linger.App.CoreSpec.Screen;'
import_closure Linger/App/CoreSpec/Remote.lean 'public import Linger.Display.CoreSpec;public import Linger.App.CoreSpec.Commands;public import ExactJSON.Value;public import ExactJSON.RPC.Spec;'
import_closure Linger/App/CoreSpec/Relay.lean ''
import_closure Linger/App/CoreSpec/Serve.lean 'public import Linger.Os.CoreSpec;public import Linger.Session.CoreSpec;public import Linger.Session.CoreSpec.Attach;public import Linger.Display.CoreSpec;public import Linger.App.CoreSpec.Screen;public import Linger.App.CoreSpec.Commands;public import Linger.App.CoreSpec.Remote;public import ExactJSON.Value;public import ExactJSON.Canonical;public import ExactJSON.RPC.Spec;'
import_closure Linger/Target/CoreCode/Name.lean 'import Linger.Target.CoreSpec;'
import_closure Linger/Target/CoreCode/Remote.lean 'import Linger.Target.CoreCode.Name;public import Linger.Target.CoreSpec;'
