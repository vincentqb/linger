# A lock file is deleted only by its holder, through `Os.Shell.unlinkHeld`, as `withOwnership` lets
# the locks go (`locks_named`), and a daemon lock's only through `dropDaemonLock`, by a holder of
# its checkpoint lock or a takeover that gives up: deleted by another, two processes could hold one
# lock, which only a race would show.
[ "$(code_count 'removeFile|rename' Linger/Session/WorldCode/Paths.lean)" -eq 1 ] \
  && [ "$(code_count 'dropDaemonLock' Linger/Session/WorldCode/Paths.lean)" -eq 2 ] \
  && [ "$(code_count 'dropDaemonLock' 'Linger/*.lean' ':!Linger/Session/WorldCode/Paths.lean')" -eq 1 ] \
  && [ "$(code_count 'Os[.]Shell[.]unlinkHeld' Linger/Session/WorldCode/Paths.lean)" -eq 2 ] \
  || fail "a lock file is deleted other than by its holder (locks_named)"
# What linger keeps and listens on is its user's alone (`user_alone`), whatever the umask: each
# writer of the os package takes the mode it gives first, and the program passes it a mode of
# `Linger.Os.Env`, makes no file or directory and sets no mode another way, and spells no mode
# elsewhere; and it binds only the three sockets `Session.listens` lists. The api suite reads the
# modes of what one session leaves; these see every writer.
access_bad="$(code_grep '(^|[^[:alnum:]_])(replaceFile|placeFile|replaceFresh|createFile|writeFile|flock|spawnDetached|makeDirs?|fchmod)([^[:alnum:]_]|$)' \
    'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
  | awk '{ text = $0; sub(/^[^:]*:[0-9]*:/, "", text); code = ""
      while ((i = index(text, "`")) > 0) {
        j = index(substr(text, i + 1), "`")
        if (j == 0) break
        code = code substr(text, 1, i - 1) " "; text = substr(text, i + j + 1) }
      code = code text
      gsub(/(Os[.]Shell[.])?(replaceFile|placeFile|replaceFresh|createFile|writeFile|flock|spawnDetached) Linger[.]Os[.]Env[.]fileMode([^[:alnum:]_]|$)/, " ", code)
      gsub(/Os[.]Shell[.]makeDirs? Linger[.]Os[.]Env[.]dirMode([^[:alnum:]_]|$)/, " ", code)
      gsub(/Os[.]Shell[.]fchmod fd Linger[.]Os[.]Env[.]dirMode([^[:alnum:]_]|$)/, " ", code)
      if (code ~ /(^|[^[:alnum:]_])(replaceFile|placeFile|replaceFresh|createFile|writeFile|flock|spawnDetached|makeDirs?|fchmod)([^[:alnum:]_]|$)/)
        print "  " $0 }')"
[ -z "$access_bad" ] || {
  printf '%s\n' "$access_bad" >&2
  fail "a file or a directory linger makes takes a mode other than Linger.Os.Env.fileMode or Linger.Os.Env.dirMode (user_alone)"; }
# A tell that asks the person to run `chmod go-w` on a directory is no call of it.
! code_grep '(^|[^[:alnum:]_])((IO[.]FS[.](writeFile|writeBinFile|createDir|createDirAll|withFile|Handle[.]mk|createTempFile|withTempFile|createTempDir|withTempDir)|setAccessRights)([^[:alnum:]_]|$)|chmod([^[:alnum:]_ ]|$| [^g]| g[^o]| go[^-]))' \
    'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
  || fail "the program makes a file or a directory, or sets a mode, other than through the os package's writers, which take the mode Linger.Os.Env gives (user_alone)"
! code_grep '(^|[^[:alnum:]_])0o[0-7]' 'Linger/*.lean' ':!Linger/Os/CoreCode/Env.lean' \
    ':!Linger/Os/CoreSpec.lean' ':!Linger/Os/CoreSpec/Wrong.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
  || fail "a mode is spelled outside Linger.Os.Env, whose modes user_alone states"
[ "$(code_count '(^|[^[:alnum:]_])(listenThen|unixListen|dgramBind)([^[:alnum:]_]|$)' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 3 ] \
  || fail "the program binds a socket other than the three of a session's daemon, which Session.listens lists (user_alone)"
# What a crash of the host may not cost is flushed before anything rests on it: only a power cut
# would show a flush that went, which no suite makes. A change of a names entry reaches the device
# as `Names.flushes` says (`entries_durable`): the file it places before it places it, the names
# directory after it changed, and the state directory once it made the names directory.
names_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Names.lean)"
for tie in \
  'private def flushesFile : Bool := match Linger[.]Session[.]names[.]flushes with [|] ⟨placed, _⟩ => placed' \
  'private def flushNames : IO Unit := do if Linger[.]Session[.]names[.]flushes[.]directory then discard <[|] Os[.]Shell[.]fsyncPath [(]← namesDir[)] [(]directory := true[)]' \
  'let placed ← try if flushesFile then discard <[|] Os[.]Shell[.]fsyncPath tmp place [.]create tmp path' \
  'if placed then flushNames return placed' \
  'if flushesFile then discard <[|] Os[.]Shell[.]fsyncPath src let moved ← place [.]move src dst if moved then flushNames' \
  'def remove [(]name : String[)] : IO Unit := do IO[.]FS[.]removeFile [(]← entryPath name[)] flushNames' \
  'if made && Linger[.]Session[.]names[.]flushes[.]directory then discard <[|] Os[.]Shell[.]fsyncPath [(]← Paths[.]stateDir[)] [(]directory := true[)]'; do
  flat_has "$names_code" "$tie" \
    || fail "a change of a names entry reaches the device other than as Linger.Session.names.flushes says (entries_durable): $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])place [.](create|move) ' Linger/Session/WorldCode/Names.lean)" -eq 3 ] \
  || fail "a name is placed other than by create and move, which flush it, and the claim of a fresh ID's lock, which no crash needs kept (entries_durable)"
# A session's checkpoint and end record are replaced whole and durably (`Os.Shell.replaceFile`): a
# temporary sibling written and flushed, renamed over the file, and the directory flushed, the
# protocol the world claims `Record.Kept` and `Disk.Durable` take the file system to honor. What a
# start waits for, its record and what a start that started nothing puts back, flushes nothing
# (`Os.Shell.placeFile`, `Process.fenceFlushes`, `flushes_follow`), and the daemon's loop writes the
# record durably after.
record_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Record.lean)"
for tie in \
  'def save [(]name : String[)] [(]flush : Bool[)] [(]record : Linger[.]Session[.]Record[)] : IO Unit := do let path ← Paths[.]recordPath name let bytes := ByteArray[.]mk [(]Linger[.]Session[.]store[.]writeRecord record[)][.]toArray if flush then Os[.]Shell[.]replaceFile Linger[.]Os[.]Env[.]fileMode path bytes else Os[.]Shell[.]placeFile Linger[.]Os[.]Env[.]fileMode path bytes +/--' \
  '[|] some bytes => Os[.]Shell[.]placeFile Linger[.]Os[.]Env[.]fileMode path [(]ByteArray[.]mk bytes[.]toArray[)]'; do
  flat_has "$record_code" "$tie" \
    || fail "an end record is written other than whole, durably through Os.Shell.replaceFile or, by a start, unflushed through Os.Shell.placeFile: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])[Rr]ecord[.]save([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 7 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])Record[.]save [^ ]+ [(]flush := true[)]' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 4 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])saveRecord := record[.]save true,' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])record[.]save flush [(][.]running none[)]$' Linger/Session/WorldCode/Daemon.lean)" -eq 1 ] \
  || fail "a record is written without its flush other than as a start's begin fence says (Process.fenceFlushes, flushes_follow)"
[ "$(code_count 'Os[.]Shell[.]placeFile' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 4 ] \
  && [ "$(code_count 'Os[.]Shell[.]placeFile' Linger/Session/WorldCode/Record.lean)" -eq 2 ] \
  && [ "$(code_count 'Os[.]Shell[.]placeFile' Linger/Session/WorldCode/Resume.lean)" -eq 2 ] \
  || fail "a file is replaced without a flush other than a start's record, what a start that started nothing puts back and a final screen whose fence flushes none"
os_shell_code="$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode.lean)"
flat_has "$os_shell_code" 'def replaceFile [(]mode : UInt32[)] [(]path : String[)] [(]bytes : ByteArray[)] : IO Unit := do let tmp := path [+][+] "[.]tmp" writeFile mode tmp bytes let _ ← fsyncPath tmp IO[.]FS[.]rename tmp path let dir := [(][(]System[.]FilePath[.]mk path[)][.]parent[.]map [(]·[.]toString[)][)][.]getD "" let _ ← fsyncPath [(]if dir[.]isEmpty then "[.]" else dir[)] [(]directory := true[)]' \
  || fail "Os.Shell.replaceFile no longer gives its temporary file its mode before a byte goes in and flushes it before its rename and the directory after it"
flat_has "$os_shell_code" 'def placeFile [(]mode : UInt32[)] [(]path : String[)] [(]bytes : ByteArray[)] : IO Unit := do let tmp := path [+][+] "[.]tmp" writeFile mode tmp bytes let written ← [(]System[.]FilePath[.]metadata tmp[)][.]toBaseIO unless written[.]toOption[.]any [(]·[.]type == [.]file[)] do discard <[|] [(]IO[.]FS[.]removeFile tmp[)][.]toBaseIO throw [(]IO[.]userError s!"[{]path[}] was not replaced: [{]tmp[}] is not a regular file"[)] IO[.]FS[.]rename tmp path +/--' \
  || fail "Os.Shell.placeFile no longer gives its temporary file its mode before a byte goes in, renames a sibling that is no regular file, or flushes, which a start waits for"
[ "$(code_count 'IO[.]FS[.]rename' 'Linger/Session/WorldCode/*')" -eq 0 ] \
  || fail "a session file is renamed into place outside Os.Shell.replaceFile, which flushes it, and Os.Shell.placeFile, a start's"
# Only ENOENT reads as nothing there: each of the os package's reads that says what it found
# (`Os.Found`) finds `missing` for it alone and a failure otherwise, and a session's file reads as
# gone only so (`Paths.thereAt`), so that nothing linger does for a file that is gone is done for
# one it could not read, look at or list (`unread_refused`, `records_named`).
for tie in \
  'match ← [(]IO[.]FS[.]readBinFile path[)][.]toBaseIO with [|] [.]ok bytes => return [.]found bytes [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return [.]missing [|] [.]error error => return [.]failed [(]failedWords error[)]' \
  'match ← [(]System[.]FilePath[.]metadata path[)][.]toBaseIO with [|] [.]ok _ => return [.]found [(][)] [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return [.]missing [|] [.]error error => return [.]failed [(]failedWords error[)]' \
  'match ← Boundary[.]listDir path with [|] [.]ok names => return [.]found names[.]toList [|] [.]error [(]0, _[)] => return [.]missing [|] [.]error [(]_, words[)] => return [.]failed words'; do
  flat_has "$os_shell_code" "$tie" \
    || fail "an os read finds nothing there other than where the system says ENOENT: $tie"
done
paths_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Paths.lean)"
flat_has "$paths_code" 'def thereAt [(]path : String[)] : IO Bool := do return ![(][(]← Os[.]Shell[.]lookFound path[)] matches [.]missing[)]' \
  || fail "a session's file reads as gone other than where a look says ENOENT (Paths.thereAt)"
# `rename` decides on what it reads holding the names lock: only a race would show a decision on
# what it read before.
api_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Api.lean)"
flat_has "$api_code" 'outcome ← Names[.]withLock do let table ← Names[.]loadHeld let read ← Names[.]readAll let oldNow ← Names[.]lookupRead read old let newNow ← if valid then Names[.]lookupRead read new else pure [(][.]leads none[)] let unread := [[][(]old, oldNow[)], [(]new, newNow[)][]][.]findSome[?] fun [(]name, found[)] => match found with [|] [.]unread why => some [(]name, why[)] [|] [.]leads _ => none if let some named := unread then unresolved[.]set [(]some named[)] return some [(][.]refuse [.]missing[)] unless oldNow == [.]leads oldId && newNow == [.]leads newId do return none' \
  || fail "rename decides on names other than those it read again holding the names lock, each as a command reads it (unread_refused)"
# The elapsed-time theorems use Nat. A clock narrowed here would wrap past any suite's end, and the
# proofs would not see it.
code_grep '^def monotonicMs : IO Nat := IO[.]monoMsNow$' 'packages/os/Os/WorldCode.lean' > /dev/null \
  || fail "the monotonic clock no longer forwards Lean's Nat clock directly"
# The checkpoint decoder does not grow its forge back. `Linger/Session/CoreCode/Checkpoint.lean`
# alone keeps an `import all Terminal.Vt`, since `wVt` reads 18 sealed fields and a public
# `Vt.ofDecoded` would admit any `Good` state for every module, so that one file could write a `Vt`
# structure literal: it goes through `Vt.ofDecoded`, which validates, and assigns no `Vt` field.
# `cols`, `rows`, `grid`, `bot` and `tabs` have no defaults, so a fresh literal names all five;
# `pstate`, `u8need` and `u8acc` catch a `{ v with … }`.
code_grep '(^|[^`[:alnum:]_.])Vt[.]ofDecoded ' 'Linger/Session/CoreCode/Checkpoint.lean' > /dev/null \
  || fail "Linger/Session/CoreCode/Checkpoint.lean no longer decodes through Vt.ofDecoded (a corrupt checkpoint could carry a zero column count)"
FORGE='(^|[^`[:alnum:]_])(cols|rows|grid|bot|tabs|pstate|u8need|u8acc) *:='
! code_grep "$FORGE" 'Linger/Session/CoreCode/Checkpoint.lean' \
  || fail "a Vt field is assigned in Linger/Session/CoreCode/Checkpoint.lean — the decoder forge is back; go through Vt.ofDecoded, which validates"
# A reader refuses a damaged length before it allocates for it. The reader theorems are extensional
# and cannot tell that from allocating first, which passed every test once: pin the short guarded
# bodies, `rVtB`'s prefix through its first row, and the six bounds the readers forward. Ignore
# layout, but inventory every region, so that a missing declaration or terminator cannot pass.
awk '
  BEGIN {
    want["rListB"] = "let(n,j)←rNatBbiifmaxCount.all(funlimit=>n≤limit)thenrListAuxBrnbjelsenone"
    want["rRLEB"] = "let(groups,j)←rListB(rPairBrNatBr)bilettotal:=groups.foldl(funng=>n+g.1)0ifmaxLength.all(funlimit=>total≤limit)thensome(expandB(Array.emptyWithCapacitytotal)groups,j)elsenone"
    want["rVtB"] = "let(cols,i)←rNatBbilet(rows,i)←rNatBbiifcols!=clampDimcols||rows!=clampDimrowsthennoneelsedolet(grid,i)←rListB(funbytesj=>rRowBbytesj(somecols))bi(somerows)"
  }
  /^def (rListB|rRLEB|rVtB) / {
    split($0, fields, " "); name = fields[2]
    seen[name]++; body = ""; collecting = 0
  }
  name != "" {
    line = $0
    if (!collecting) {
      if (!sub(/^.*(:= do|:= fun l => do|:= fun b i => do)/, "", line)) next
      collecting = 1
    }
    gsub(/[[:space:]]/, "", line)
    body = body line
    if ((name ~ /^rVt/ && index(line, "let(grid,") > 0) ||
        (name !~ /^rVt/ && line == "none")) {
      if (body != want[name]) {
        print "  " name ": checkpoint rejection must precede counted decoding or expansion"
        bad = 1
      }
      checked[name]++; name = ""
    }
  }
  END {
    for (region in want)
      if (seen[region] != 1 || checked[region] != 1) {
        print "  missing or repeated checkpoint guard region: " region
        bad = 1
      }
    exit bad
  }' Linger/Session/CoreCode/Checkpoint.lean >&2 || fail "checkpoint allocation guard changed"
for bound in \
  'rRLEB rCellB b i maxLength' \
  'let [(]rows, j[)] ← rListB [(]fun bytes j => rRowB bytes j maxLength[)] b j maxRows' \
  'let [(]rows, j[)] ← rListB [(]fun bytes j => rRowB bytes j maxCols[)] bytes j maxRows' \
  'let [(]tabs, i[)] ← rListB rBoolB b i [(]some cols[)]' \
  'let [(]sb, i[)] ← rRingB b i [(]some sbCap[)] [(]some 1000[)]' \
  'let [(]altGrid, i[)] ← rAltB [(]version < 11[)] b i [(]some cols[)] [(]some rows[)] [(]version == 1[)]'; do
  code_grep "^[[:space:]]+$bound\$" 'Linger/Session/CoreCode/Checkpoint.lean' > /dev/null \
    || fail "a byte-array checkpoint reader stopped forwarding its bound: $bound"
done
