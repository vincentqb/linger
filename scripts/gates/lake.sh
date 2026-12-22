# The only external Lean dependencies are the Lean Software Challenge library, ExactJSON and
# ExactJSON's JSON-RPC, `exactjson_rpc`, from the `rpc` directory of ExactJSON's repository at
# ExactJSON's commit, whose own requirement of ExactJSON, by path, is the one linger requires, each
# pinned to a commit; the others are this checkout's own packages, each required by path from
# packages/<name>, and `first`, which linger requires first and whose build directory is linger's
# own: a workspace looks for a module in its dependencies' builds, the first required last, before
# its own, and each package's challenge is the module `Challenge`, as linger's and ExactJSON's are,
# whatever its library's name, so once a package was built on its own, its `Challenge` would
# otherwise stand in for linger's in linger's audit and comparator.
checkout_packages="$(git ls-files 'packages/*/lakefile.lean' | awk -F/ '{ print $2 }' | sort -u)"
[ -n "$checkout_packages" ] || fail "no package under packages/"
[ "$(code_grep '^[[:space:]]*require ' 'lakefile.lean' | sed 's/^[^:]*:[0-9]*:[[:space:]]*//' | sort)" \
    = "$( { printf 'require first from "first"\nrequire software_challenge from git\nrequire exactjson from git\nrequire exactjson_rpc from git\n'
            for p in $checkout_packages; do printf 'require %s from "packages/%s"\n' "$p" "$p"; done; } \
          | sort)" ] \
  || fail "lakefile.lean may require only first, the challenge library, ExactJSON and its JSON-RPC, from git, and each package under packages/, by path"
[ "$(code_grep '^[[:space:]]*require ' 'lakefile.lean' | sed -n '1s/^[^:]*:[0-9]*:[[:space:]]*//p')" \
    = 'require first from "first"' ] \
  || fail "lakefile.lean must require first before anything else, so that linger's build comes first on its search path"
[ "$(code_grep '^package ' first/lakefile.lean | sed 's/^[^:]*:[0-9]*://')" \
    = 'package first where buildDir := "../.lake/build"' ] \
  && [ -z "$(code_grep '^(@[[][^]]*[]][[:space:]]*)?(require|lean_lib|lean_exe|target|extern_lib|script)[[:space:]]' first/lakefile.lean)" ] \
  || fail "first/lakefile.lean must declare only a package whose build directory is linger's"
lake_packages="$(tr -d ' \n' < lake-manifest.json | grep -o '"packages":\[[^]]*\]')"
# ExactJSON and its JSON-RPC at one commit, the second from the `rpc` directory, the first from the
# repository's root
exactjson_rev="$(printf '%s' "$lake_packages" | grep -oE '[{][^{}]*"name":"exactjson"[^{}]*[}]' \
  | grep -oE '"rev":"[0-9a-f]{40}"')"
exactjson_pins="$(printf '%s' "$lake_packages" | grep -oE '[{][^{}]*"name":"exactjson(_rpc)?"[^{}]*[}]' \
  | grep -oE '"(rev|subDir)":("[0-9a-z]*"|null)' | LC_ALL=C sort | uniq -c | tr -s ' ' | tr '\n' ';')"
[ "$(printf '%s' "$lake_packages" | grep -o '"name":"[^"]*"' | sort | tr '\n' ' ')" \
    = "$( { printf '"name":"first"\n"name":"software_challenge"\n"name":"exactjson"\n"name":"exactjson_rpc"\n'
            for p in $checkout_packages; do printf '"name":"%s"\n' "$p"; done; } | sort | tr '\n' ' ')" ] \
  && printf '%s' "$lake_packages" | grep -q '"url":"https://github.com/vincentqb/lean-software-challenge"' \
  && printf '%s' "$lake_packages" | grep -q '"url":"https://github.com/vincentqb/exact-json"' \
  && [ "$(printf '%s' "$lake_packages" | grep -oE '"inputRev":"[0-9a-f]{40}"' | wc -l)" -eq 3 ] \
  && [ -n "$exactjson_rev" ] \
  && [ "$exactjson_pins" = " 2 $exactjson_rev; 1 \"subDir\":\"rpc\"; 1 \"subDir\":null;" ] \
  && printf '%s' "$lake_packages" \
    | grep -qF '"type":"path","scope":"","name":"first","manifestFile":"lake-manifest.json","inherited":false,"dir":"first"' \
  || fail "lake-manifest may list only first, by path, software_challenge, exactjson and exactjson_rpc, from its rpc directory at exactjson's commit, each pinned to a commit, and this checkout's packages"
for p in $checkout_packages; do
  printf '%s' "$lake_packages" \
    | grep -qF "\"type\":\"path\",\"scope\":\"\",\"name\":\"$p\",\"manifestFile\":\"lake-manifest.json\",\"inherited\":false,\"dir\":\"packages/$p\"" \
    || fail "lake-manifest.json must take package $p by path from packages/$p"
done
challenge_rev="$(printf '%s' "$lake_packages" | grep -oE '[{][^{}]*"name":"software_challenge"[^{}]*[}]' | grep -o '"rev":"[0-9a-f]*"')"
[ -n "$challenge_rev" ] || fail "lake-manifest.json pins no software_challenge"
for manifest in packages/*/lake-manifest.json; do
  pkg_packages="$(tr -d ' \n' < "$manifest" | grep -o '"packages":\[[^]]*\]')"
  [ "$(printf '%s' "$pkg_packages" | grep -o '"rev":"[0-9a-f]*"')" = "$challenge_rev" ] \
    && tr -d ' \n' < "$manifest" | grep -q '"packagesDir":"../../.lake/packages"' \
    || fail "$manifest must pin software_challenge to linger's commit, in linger's packages"
done
# The challenge library's statement step stays a default target, and the verifier builds every
# default target: CI starts from a fresh checkout, so a default target missing from that list is
# never built there.
default_targets="$(code_grep '^@[[]default_target[]]' lakefile.lean \
  | sed 's/^[^:]*:[0-9]*:@[[]default_target[]][[:space:]]*//' | awk '{ print $2 }')"
printf '%s\n' "$default_targets" | grep -qx statement \
  || fail "the Lean Software Challenge statement step is no longer a default target"
verify_build="$(awk '
  /^[.][/]lake --rehash --wfail build / { on = 1 }
  on { words = words " " $0; if ($0 !~ /[\\]$/) { print words; exit } }' scripts/verify.sh \
  | sed 's/>.*//; s/[\\]//g' | tr -s ' \t' '\n\n')"
[ -n "$verify_build" ] || fail "scripts/verify.sh lost its build command"
for default_target in $default_targets; do
  printf '%s\n' "$verify_build" | grep -qx "$default_target" \
    || fail "scripts/verify.sh does not build the default target $default_target"
done
