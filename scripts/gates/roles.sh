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
          && mod != "ExactJSON.RPC.Spec" && mod != "Leeway"))
      print "  " $0 }')"
[ -z "$spec_imports_bad" ] || {
  printf '%s\n' "$spec_imports_bad" >&2
  fail "a spec module imports code: it may import only CoreSpec and WorldSpec modules, ExactJSON.Value, ExactJSON.Rfc8259, ExactJSON.Canonical, ExactJSON.RPC.Spec and Leeway"; }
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
        || mod == "ExactJSON.RPC.Spec" || mod == "Leeway") r = "CoreSpec"
    else if (mod ~ /^(ExactJSON|Leeway)([.]|$)/) r = "CoreCode"
    if (own == "CoreSpec" && r != "CoreSpec" \
        || own == "WorldSpec" && r != "CoreSpec" && r != "WorldSpec" \
        || own == "CoreCode" && r != "CoreSpec" && r != "CoreCode")
      print "  " $1 ": " $3 }')"
[ -z "$role_imports_bad" ] || {
  printf '%s\n' "$role_imports_bad" >&2
  fail "a module imports outside its role: CoreSpec imports CoreSpec, WorldSpec also WorldSpec, CoreCode also CoreCode"; }
! code_grep '(^|[^[:alnum:]_."])(IO|BaseIO|EIO|dbg_trace|dbgTrace|dbgTraceIfShared)([^[:alnum:]_"]|$)|^[[:space:]]*(@[[][^]]*[]][[:space:]]*)*((private|public|protected|noncomputable|unsafe)[[:space:]]+)*(builtin_)?initialize([^[:alnum:]_"]|$)' \
    '*/CoreSpec*.lean' '*/CoreCode*.lean' \
  || fail "pure code names IO, an initializer or dbg tracing: effects are data there, executed in WorldCode"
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
cl_shared="$(code_grep '^[[:space:]]*(@[[][^]]*[]][[:space:]]*)?lean_lib[[:space:]]' lakefile.lean 'packages/*/lakefile.lean' \
  | sed 's/^[^:]*:[0-9]*:[[:space:]]*//; s/^@[[][^]]*[]][[:space:]]*//; s/«//g; s/»//g' \
  | awk '{ print $2 }' | LC_ALL=C sort | uniq -d | awk '{ printf "%s%s", (NR > 1 ? ", " : ""), $0 }')"
[ -z "$cl_shared" ] \
  || fail "two of the checkout's packages declare a lean_lib named $cl_shared: Lake takes them for one library, so it may build, load or link only one of them"


STATUS_AWK='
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
/^(@[[]|#|((private|protected|public|noncomputable|partial|unsafe|meta)[[:space:]]+)*(def|abbrev|instance|theorem|lemma|opaque|axiom|example|structure|inductive|class|section)([[:space:]]|$)|(namespace|end|mutual)([[:space:]]|$)|(open|variable)[[:space:]])/ {
  open = 0; yields = 0; header = ""
  if ($0 ~ /^(@[[][^]]*[]][[:space:]]*)*((private|protected|public|noncomputable|partial|unsafe)[[:space:]]+)*(def|abbrev|instance)([[:space:]]|$)/)
    open = 1 }
open && header != "" && /^[[:space:]]*[|]/ { settle(result(header)) }
open { header = header " " $0; type = result(header); if (assigned) settle(type) }
yields { print FILENAME ":" FNR }'
shell_paths="$(git ls-files -- 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')"
[ -n "$shell_paths" ] || fail "no command shells found"
status_lines="$(awk "$STATUS_AWK" $shell_paths /dev/null)"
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
