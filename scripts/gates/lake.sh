checkout_packages="$(git ls-files 'packages/*/lakefile.lean' | awk -F/ '{ print $2 }' | sort -u)"
[ -n "$checkout_packages" ] || fail "no package under packages/"
git_packages='software_challenge:lean-software-challenge exactjson:exact-json leeway:leeway'
[ "$(code_grep '^[[:space:]]*require ' 'lakefile.lean' | sed 's/^[^:]*:[0-9]*:[[:space:]]*//' | sort)" \
    = "$( { printf 'require first from "first"\n'
            for p in $git_packages; do printf 'require %s from git\n' "${p%%:*}"; done
            for p in $checkout_packages; do printf 'require %s from "packages/%s"\n' "$p" "$p"; done; } \
          | sort)" ] \
  || fail "lakefile.lean may require only first, the challenge library, ExactJSON and leeway, from git, and each package under packages/, by path"
[ "$(code_grep '^[[:space:]]*require ' 'lakefile.lean' | sed -n '1s/^[^:]*:[0-9]*:[[:space:]]*//p')" \
    = 'require first from "first"' ] \
  || fail "lakefile.lean must require first before anything else, so that linger's build comes first on its search path"
[ "$(code_grep '^package ' first/lakefile.lean | sed 's/^[^:]*:[0-9]*://')" \
    = 'package first where buildDir := "../.lake/build"' ] \
  && [ -z "$(code_grep '^(@[[][^]]*[]][[:space:]]*)?(require|lean_lib|lean_exe|target|extern_lib|script)[[:space:]]' first/lakefile.lean)" ] \
  || fail "first/lakefile.lean must declare only a package whose build directory is linger's"
lake_packages="$(tr -d ' \n' < lake-manifest.json | grep -o '"packages":\[[^]]*\]')"
[ "$(printf '%s' "$lake_packages" | grep -o '"name":"[^"]*"' | sort | tr '\n' ' ')" \
    = "$( { printf '"name":"first"\n'
            for p in $git_packages; do printf '"name":"%s"\n' "${p%%:*}"; done
            for p in $checkout_packages; do printf '"name":"%s"\n' "$p"; done; } | sort | tr '\n' ' ')" ] \
  && printf '%s' "$lake_packages" \
    | grep -qF '"type":"path","scope":"","name":"first","manifestFile":"lake-manifest.json","inherited":false,"dir":"first"' \
  || fail "lake-manifest.json may list only first, by path, what lakefile.lean takes from git, and this checkout's packages"
for p in $git_packages; do
  printf '%s' "$lake_packages" \
    | grep -q '[{]"url":"https://github.com/vincentqb/'"${p#*:}"'","type":"git","subDir":null,"scope":"","rev":"\([0-9a-f]\{40\}\)","name":"'"${p%%:*}"'","manifestFile":"lake-manifest.json","inputRev":"\1",' \
    || fail "lake-manifest.json must pin ${p%%:*} to a commit of its repository, taken from the repository's root"
done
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
