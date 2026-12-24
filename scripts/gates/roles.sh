# Headline theorems. The challenge library reads Challenge.lean: its statement step holds each
# headline to a kill marked `@[kills headline]`, and to a witness marked `@[witness headline]` when
# a hypothesis is about a hole, and writes comparator.json, and `./lake comparator` checks that
# Theorems.Solution proves the same statements. What the library does not see is outside linger,
# which it trusts: so a statement's meaning rests on no package's code either, as a spec module
# imports, from anywhere, only spec modules, a CoreSpec or WorldSpec one, the modules ExactJSON's
# own challenge states its laws over, `ExactJSON.Value`, its values and classes,
# `ExactJSON.Rfc8259`, RFC 8259's grammar, and `ExactJSON.Canonical`, its canonical text, or
# `ExactJSONRPC.Spec`, the JSON-RPC envelope and `respond` its JSON-RPC's challenge states its laws
# over, and none of them all of one.
spec_imports_bad="$(module_imports 'Linger/*/CoreSpec*.lean' 'Linger/*/WorldSpec*.lean' \
| awk -F: "$IMPORT_AWK"'
  function role(mod,    n, i, part) {
    n = split(mod, part, ".")
    for (i = 1; i <= n; i++) if (part[i] ~ /^(CoreSpec|CoreCode|WorldSpec|WorldCode)$/) return part[i]
    return "" }
  { mod = import_mod($3); r = role(mod)
    if ($3 ~ /import[[:space:]]+all[[:space:]]/ \
        || (r != "CoreSpec" && r != "WorldSpec" && mod != "ExactJSON.Value" \
          && mod != "ExactJSON.Rfc8259" && mod != "ExactJSON.Canonical" \
          && mod != "ExactJSONRPC.Spec"))
      print "  " $0 }')"
[ -z "$spec_imports_bad" ] || {
  printf '%s\n' "$spec_imports_bad" >&2
  fail "a spec module imports code: it may import only CoreSpec and WorldSpec modules, ExactJSON.Value, ExactJSON.Rfc8259, ExactJSON.Canonical and ExactJSONRPC.Spec"; }
# The roles' rules, which the challenge library no longer reads from a module's name: a CoreSpec
# module imports only CoreSpec modules, a WorldSpec module only CoreSpec and WorldSpec ones and a
# CoreCode module only CoreSpec and CoreCode ones, linger's or a package's, and pure code, CoreSpec
# and CoreCode, names no IO, initializer or `dbg` tracing. ExactJSON, whose modules have no role,
# is pure code: a CoreSpec module may import its values and classes, `ExactJSON.Value`, RFC 8259's
# grammar, `ExactJSON.Rfc8259`, its canonical text, `ExactJSON.Canonical`, and its JSON-RPC's
# envelope, `ExactJSONRPC.Spec`, and a CoreCode module any of its modules.
role_imports_bad="$(module_imports '*/CoreSpec*.lean' '*/CoreCode*.lean' '*/WorldSpec*.lean' \
| awk -F: "$IMPORT_AWK"'
  function role(name, sep,    n, i, part) {
    n = split(name, part, sep)
    for (i = 1; i <= n; i++) {
      p = part[i]; sub(/[.]lean$/, "", p)
      if (p ~ /^(CoreSpec|CoreCode|WorldSpec|WorldCode)$/) return p }
    return "" }
  { own = role($1, "/"); mod = import_mod($3); r = role(mod, ".")
    if (mod == "ExactJSON.Value" || mod == "ExactJSON.Rfc8259" || mod == "ExactJSON.Canonical" \
        || mod == "ExactJSONRPC.Spec") r = "CoreSpec"
    else if (mod ~ /^ExactJSON(RPC)?([.]|$)/) r = "CoreCode"
    if (own == "CoreSpec" && r != "CoreSpec" \
        || own == "WorldSpec" && r != "CoreSpec" && r != "WorldSpec" \
        || own == "CoreCode" && r != "CoreSpec" && r != "CoreCode")
      print "  " $1 ": " $3 }')"
[ -z "$role_imports_bad" ] || {
  printf '%s\n' "$role_imports_bad" >&2
  fail "a module imports outside its role: CoreSpec imports CoreSpec, WorldSpec also WorldSpec, CoreCode also CoreCode"; }
# An initializer is a command, so `initialize` counts where a command starts, after its attributes
# and modifiers: a constructor named for JSON-RPC's `initialize`, as `Serve.Method`'s, is none.
! code_grep '(^|[^[:alnum:]_."])(IO|BaseIO|EIO|dbg_trace|dbgTrace|dbgTraceIfShared)([^[:alnum:]_"]|$)|^[[:space:]]*(@[[][^]]*[]][[:space:]]*)*((private|public|protected|noncomputable|unsafe)[[:space:]]+)*(builtin_)?initialize([^[:alnum:]_"]|$)' \
    '*/CoreSpec*.lean' '*/CoreCode*.lean' \
  || fail "pure code names IO, an initializer or dbg tracing: effects are data there, executed in WorldCode"
# Each challenge's library, linger's and each package's, is named for its package, as
# `LingerChallenge` and `FuzzyChallenge` are, and has one root, the module `Challenge`, which the
# statement step and the lint look for among a package's library roots: a workspace that requires
# linger holds every package's libraries, and Lake takes two libraries of one name for one, so it
# may build, load or link only one of them. A challenge's library silences only its sorry
# warnings, and it proves nothing, so no default target builds it.
for cl_dir in . $checkout_packages; do
  if [ "$cl_dir" = . ]; then
    cl_file=lakefile.lean; cl_lib=LingerChallenge
  else
    cl_file="packages/$cl_dir/lakefile.lean"
    cl_lib="$(printf '%s' "$cl_dir" | awk '{ print toupper(substr($0, 1, 1)) substr($0, 2) }')Challenge"
  fi
  cl_got="$(library_decl "$cl_lib" "$cl_file")"
  [ "$cl_got" = "lean_lib $cl_lib where roots := #[\`Challenge] leanOptions := #[⟨\`warn.sorry, false⟩] " ] \
    || fail "$cl_file must declare its challenge's library as lean_lib $cl_lib, whose one root is the module Challenge and which silences only its sorry warnings: ${cl_got:-it declares no lean_lib $cl_lib}"
  ! grep -qE "^@[[]default_target[]][[:space:]]+lean_lib $cl_lib([[:space:]]|$)" "$cl_file" \
    || fail "$cl_file: the $cl_lib library proves nothing; keep it out of the default targets"
done
# Nor does any other library, linger's or a package's, share its name with another package's.
cl_shared="$(code_grep '^[[:space:]]*(@[[][^]]*[]][[:space:]]*)?lean_lib[[:space:]]' lakefile.lean 'packages/*/lakefile.lean' \
  | sed 's/^[^:]*:[0-9]*:[[:space:]]*//; s/^@[[][^]]*[]][[:space:]]*//; s/«//g; s/»//g' \
  | awk '{ print $2 }' | LC_ALL=C sort | uniq -d | awk '{ printf "%s%s", (NR > 1 ? ", " : ""), $0 }')"
[ -z "$cl_shared" ] \
  || fail "two of the checkout's packages declare a lean_lib named $cl_shared: Lake takes them for one library, so it may build, load or link only one of them"

# Pure route proofs do not observe terminal IO or inspect `main`'s call sites, so these ties
# keep its dispatch on the proved route; Linger.App.Suites.Manager,
# Linger.Import.Suites.Recipes and Linger.Import.Suites.Interop exercise it in subprocesses.
# Every route gives an answer, which `main` binds as one `Linger.Os.Answer`, so each executor
# returns one, the selector reading a failed listing's status with the command line's reader
# (`Linger.App.cli.ofCode`) and running the listing and the attach the command line writes
# (`Linger.App.Commands.chooserList`, `chooserAttach`), and the process exits only with that answer's code
# (`code_documented`), but for an answer a signal stopped, which ends the process by that signal,
# once its executor has handed the terminal back, as a program that does not catch the signal
# ends (`Os.Shell.raiseSignal`), and exits with the code only if the signal does not end it.
# The chooser, `serve` and `serve-table` first refuse a variable they would read for a path whose
# bytes are not UTF-8, the namespace's and the latest tmux-resurrect save's (`Paths.dirs`,
# `Import.Shell.readable`), before they draw or write anything, and a refusal there, as one of the
# namespace before a request or the version, is said and answered as `Api.perform` says and
# answers one a request throws (`Shell.refusing`), so that one refusal answers alike wherever it
# is met. An error no command catches is said as a command says one (`Linger.App.cli.render`,
# which cli_one_meaning states) and answers the command line's `uncaught`, linger's own failure
# (signals_standard). The source the session commands read adopts a saved pane for the command
# its session runs (`Import.Shell.adopt`), which refuses first what that session's daemon would
# refuse, no home where the pane's directory is gone (`Env.resumeIn`), and a HOME or a SHELL it
# would read whose bytes are not UTF-8.
# Before anything else `main` opts out of transparent huge pages (`Os.Shell.disableThp`), which
# every process it starts inherits. Fold layout whitespace for `main`'s small dispatch. Reuse the backtick-aware
# matcher below, so quoted prose cannot stand in for these call sites.
entry_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Main.lean)"
for tie in \
  'def main [(]args : List String[)] : IO UInt32 := do Os[.]Shell[.]disableThp let answer : Linger[.]Os[.]Answer ← try match Linger[.]App[.]cli[.]route args with' \
  'adopt name cmd deadline := [(]· matches [.]recorded[)] <[$]> Linger[.]Import[.]Shell[.]adopt name cmd deadline' \
  '[|] [.]selector readOnly => Linger[.]App[.]Shell[.]refusing [(]do discard Linger[.]Session[.]Shell[.]Paths[.]dirs Linger[.]Session[.]Shell[.]Migrate[.]atStart Linger[.]Import[.]Shell[.]readable[)] fun _ => do Linger[.]Selector[.]Shell[.]run [(]← IO[.]appPath[)][.]toString Linger[.]Session[.]Shell[.]Names[.]nameOf Linger[.]App[.]cli[.]ofCode Linger[.]App[.]Commands[.]chooserList Linger[.]App[.]Commands[.]chooserAttach readOnly' \
  '[|] [.]session argv => Linger[.]App[.]Shell[.]main source [(]fun env => do Linger[.]Import[.]Shell[.]readable Linger[.]App[.]Serve[.]Shell[.]run env[)] [(]fun env target readOnly => do Linger[.]Import[.]Shell[.]readable Linger[.]App[.]Serve[.]Shell[.]table env target readOnly[)] argv' \
  'catch e => IO[.]eprint [(]Linger[.]App[.]cli[.]render [{] text := toString e [}][)] pure Linger[.]App[.]cli[.]uncaught if let [.]stopped signal := answer then try Os[.]Shell[.]raiseSignal signal catch _ => pure [(][)] return Linger[.]App[.]cli[.]code answer'; do
  flat_has "$entry_code" "$tie" \
    || fail "entry point bypassed its proved route or fixed IO boundary: $tie"
done
flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" \
    'def refusing [{]α : Type[}] [(]checks : IO α[)] [(]go : α → IO Answer[)] : IO Answer := do let read ← try checks catch err => IO[.]eprint [(]Linger[.]App[.]cli[.]render [{] text := err[.]toString [}][)] return Linger[.]App[.]cli[.]answer [(]if ← Os[.]Shell[.]isNoThread err then Linger[.]App[.]cli[.]noThread else [.]refused[)] go read' \
  || fail "a refusal before a request, the chooser or the version is said or answered other than as Api.perform says and answers one a request throws (Shell.refusing)"
# A refusal to start a thread, as none can start now (`Os.Shell.isNoThread`), is found as linger's
# own failure, `cli.noThread`, which signals_standard holds to `unknown`, 125 on the command line:
# by a request (`Api.perform`) and before one (`Shell.refusing`), by a daemon's start, which
# reports its status (`Api.failedStatus`), and by a call of `serve` (`Serve.Machine.unanswered`);
# every other error keeps its answer.
api_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Api.lean)"
flat_has "$api_code" 'catch err => say env err[.]toString return [{] found := if ← Os[.]Shell[.]isNoThread err then Linger[.]App[.]cli[.]noThread else [.]refused [}]' \
  && flat_has "$api_code" 'def failedStatus [(]err : IO[.]Error[)] : BaseIO UInt8 := do if ← Os[.]Shell[.]isNoThread err then return [(]Linger[.]App[.]cli[.]code [(]Linger[.]App[.]cli[.]answer Linger[.]App[.]cli[.]noThread[)][)][.]toUInt8 return [(]Linger[.]App[.]cli[.]code [.]failed[)][.]toUInt8' \
  && [ "$(code_count '[(]← failedStatus err[)]' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  && [ "$(code_count 'cli[.]noThread' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*')" -eq 4 ] \
  && [ "$(code_count 'isNoThread' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 3 ] \
  || fail "a refusal to start a thread is answered other than as linger's own failure (cli.noThread, signals_standard), or another error so"
[ "$(code_count '(^|[^[:alnum:]_.])return([^[:alnum:]_]|$)' Linger/App/WorldCode/Main.lean)" -eq 1 ] \
  || fail "Linger/App/WorldCode/Main.lean returns other than through its one exit, the code of its route's answer"

# Every exit is an answer: `main` exits with the code of the answer its route gives (above), and
# the executors it routes to answer in `Linger.Os.Answer`, the selector as the session commands
# do. So in the command shells a function that yields a process status,
# one declared to return an answer, or a `UInt32` or `UInt8` as `main` and `IO.Process.exit` take,
# returns no literal number; `IO.Process.exit` takes only an answer's code; and a daemon reports
# why a program did not start with an answer's code, which its command exits with. Other numbers
# in the shells, as durations, sizes and descriptors, are no status and pass.
# shellcheck disable=SC2016  # $0 below is awk's record; single quotes are the point
STATUS_AWK='
# The type after the last top-level colon of a declaration header, up to its top-level ":=",
# which sets `assigned`; brackets and braces nest as parentheses do.
function result(header,    n, i, c, depth, colon) {
  n = length(header); depth = 0; colon = 0; assigned = 0
  for (i = 1; i <= n; i++) {
    c = substr(header, i, 1)
    if (c == "(" || c == "[" || c == "{") depth++
    else if (c == ")" || c == "]" || c == "}") depth--
    else if (depth == 0 && c == ":") {
      if (substr(header, i + 1, 1) == "=") { assigned = 1; return substr(header, colon + 1, i - colon - 1) }
      colon = i } }
  return colon ? substr(header, colon + 1) : "" }
function settle(type) {
  gsub(/[[:space:]]+/, " ", type); sub(/^ /, "", type); sub(/ $/, "", type)
  yields = type ~ /^(IO|BaseIO) (Answer|Os[.]Answer|Linger[.]Os[.]Answer|UInt32|UInt8)$/; open = 0 }
FNR == 1 { open = 0; yields = 0; header = "" }
# A command in column 0 ends the declaration before it, and a definition begins one, whose header
# runs to its top-level ":=" or its first match alternative. Other lines in column 0, as those
# of a doc comment or a string literal, continue what they are in.
/^([/]-|@[[]|#|((private|protected|public|noncomputable|partial|unsafe|meta)[[:space:]]+)*(def|abbrev|instance|theorem|lemma|opaque|axiom|example|structure|inductive|class|section)([[:space:]]|$)|(namespace|end|mutual)([[:space:]]|$)|(open|variable)[[:space:]])/ {
  open = 0; yields = 0; header = ""
  if ($0 ~ /^(@[[][^]]*[]][[:space:]]*)*((private|protected|public|noncomputable|partial|unsafe)[[:space:]]+)*(def|abbrev|instance)([[:space:]]|$)/)
    open = 1 }
open && header != "" && /^[[:space:]]*[|]/ { settle(result(header)) }
open { header = header " " $0; type = result(header); if (assigned) settle(type) }
yields { print FILENAME ":" FNR }'
shell_paths="$(git ls-files -- 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')"
[ -n "$shell_paths" ] || fail "no command shells found"
# shellcheck disable=SC2086  # one tracked path per word
status_lines="$(awk "$STATUS_AWK" $shell_paths /dev/null)"
# The reader must find what `main` and the executor below the command line yield, at the line
# that ends each one's header.
for entry in 'Linger/App/WorldCode/Main.lean:^def main ' \
    'Linger/Selector/WorldCode.lean:^    [(]readOnly : Bool := false[)] : IO Linger[.]Os[.]Answer :=$'; do
  entry_line="$(grep -n "${entry#*:}" "${entry%%:*}" | cut -d: -f1)"
  printf '%s\n' "$status_lines" | grep -qx "${entry%%:*}:${entry_line:-none}" \
    || fail "the reader of the shell headers no longer finds the process status that ${entry%%:*} yields"
done
status_bad="$(
  { printf '%s\n' "$status_lines" '#literals'
    code_grep '(^|[^[:alnum:]_.])(return|pure)[[:space:]]+[(]*-?[0-9]' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' || true; } \
  | awk -F: '!literals { if ($0 == "#literals") literals = 1; else yields[$0] = 1; next }
      ($1 ":" $2) in yields { print "  " $0 }'
  code_grep '(^|[^[:alnum:]_.])IO[.]Process[.]exit([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  | awk '{ rest = substr($0, index($0, "IO.Process.exit") + 15)
      if (rest !~ /[.]code([^[:alnum:]_]|$)/ || rest ~ /^[[:space:](]*-?[0-9]/) print "  " $0 }'
  code_grep '[.]failed[[:space:]]+[(]*-?[0-9]' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' | sed 's/^/  /')"
[ -z "$status_bad" ] || {
  printf '%s\n' "$status_bad" >&2
  fail "a literal exit status in a command shell: answer with a Linger.Os.Answer and exit with its code"; }
