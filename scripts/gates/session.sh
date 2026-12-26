# Lifetime ownership covers two resources: the socket namespace and the saved
# state namespace. The model takes the operating system's lock contract as the world claim
# `Claim.Exclusive`, which its check and Linger.Session.Suites.Robust test, and linger's decision to act as
# an owner as its names directory's `enters` (`Linger.Session.names`), which every two-lock
# acquisition asks before it acts; these IO ties
# and Linger.Session.Suites.Identity check acquisition before use and release after cleanup. A
# connected daemon's failure must never fall back to older saved data.
paths_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Paths.lean)"
for tie in \
  'if Linger[.]Session[.]Names[.]validKey key then return key throw' \
  'if listed then return s!"[{]dir[}]/[{]name[}][{]suffix[}]" let name ← checkName name ensureDir dir let path := s!"[{]dir[}]/[{]name[}][{]suffix[}]" checkSpelling path return path' \  'def namedPath [(]dir name suffix : String[)] : IO String := pathIn dir name suffix false' \
  'private def socketIn [(]name : String[)] [(]socket : Linger[.]Session[.]Socket[)] [(]listed : Bool[)] : IO String := do let dir ← socketDir if listed then return Linger[.]Session[.]listenPath [(]Linger[.]Session[.]process[.]listens dir name[)] socket let name ← checkName name ensureDir dir let path := Linger[.]Session[.]listenPath [(]Linger[.]Session[.]process[.]listens dir name[)] socket checkSpelling path return path' \
  'def socketPath [(]name : String[)] : IO String := socketIn name [.]clients false' \
  'def keysPath [(]name : String[)] : IO String := socketIn name [.]keys false' \
  'def Listed[.]socketPath [(]n : Listed[)] : IO String := socketIn n[.]name [.]clients true' \
  'def Listed[.]keysPath [(]n : Listed[)] : IO String := socketIn n[.]name [.]keys true' \
  'def ckptPath [(]name : String[)] : IO String := do namedPath [(]← stateDir[)] name "[.]ckpt"' \
  'def lockPath [(]name : String[)] : IO String := do namedPath [(]← socketDir[)] name "[.]lock"' \
  'def stateLockPath [(]name : String[)] : IO String := do namedPath [(][(]← stateDir[)] [+][+] "/[.]locks"[)] name "[.]lock"' \
  'def logPath [(]name : String[)] : IO String := do namedPath [(][(]← stateDir[)] [+][+] "/logs"[)] name "[.]log"' \
  'def acquire [(]path : String[)] [(]retry : IO Bool[)] [(]listed : Bool[)] : IO [(]Option UInt32[)] := do let mut fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode path while fd < 0 do unless ← retry do break fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode path if fd < 0 then return none let held := fd[.]toUInt64[.]toUInt32 unless listed do try checkSpelling path catch err => Os[.]Shell[.]close held throw err return some held' \
  'def withLockRetrying [{]α : Type[}] [(]path : String[)] [(]retry : IO Bool[)] [(]action : IO α[)] [(]listed : Bool := false[)] : IO α := do let some fd ← acquire path retry listed [|] throw [(]IO[.]userError s!"session is owned by another process [(][{]path[}][)]"[)] try action finally Os[.]Shell[.]close fd' \
  'def withOwnership [{]α : Type[}] [(]socket : String[)] [(]checkpoint daemon : IO String[)] [(]retry : IO Bool[)] [(]listed : Bool[)] [(]release : IO Bool[)] [(]action : List UInt32 → IO α[)] : IO α := do let held ← acquire socket retry listed try let [(]state, refused[)] ← match held with [|] none => pure [(]none, socket[)] [|] some _ => do let path ← checkpoint pure [(]← acquire path retry listed, path[)] try unless Linger[.]Session[.]names[.]enters held[.]isSome state[.]isSome do throw [(]IO[.]userError s!"session is owned by another process [(][{]refused[}][)]"[)] action [(]held[.]toList [+][+] state[.]toList[)] finally if let some fd := state then try if ← release then dropDaemonLock [(]← daemon[)] Os[.]Shell[.]unlinkHeld fd refused finally Os[.]Shell[.]close fd finally if let some fd := held then try if ← release then Os[.]Shell[.]unlinkHeld fd socket finally Os[.]Shell[.]close fd' \
  'def dropDaemonLock [(]path : String[)] : IO Unit := do try IO[.]FS[.]removeFile path catch _ => pure [(][)]' \
  'def daemonLockPath [(]name : String[)] : IO String := do namedPath [(][(]← stateDir[)] [+][+] "/[.]locks"[)] name "[.]daemon"' \
  'def Listed[.]daemonLockPath [(]n : Listed[)] : IO String := do pathIn [(][(]← stateDir[)] [+][+] "/[.]locks"[)] n[.]name "[.]daemon" true' \
  'def holderAt [(]sockPath daemonPath : String[)] : IO Linger[.]Session[.]Claim[.]Holder := do if ← Os[.]Shell[.]lockHeld daemonPath then return [.]daemon match ← Os[.]Shell[.]unixConnect sockPath true with [|] [.]ok live => Os[.]Shell[.]close live return [.]daemon [|] [.]error failure => return if Linger[.]Session[.]process[.]unreached failure == [.]absent then [.]transient else [.]daemon' \
  'def unheardAt [(]name : String[)] : IO Bool := do try if ← Os[.]Shell[.]lockHeld [(]← daemonLockPath name[)] then return false match ← Os[.]Shell[.]unixConnect [(]← socketPath name[)] true with [|] [.]ok live => Os[.]Shell[.]close live return false [|] [.]error [.]refused [|] [.]error [.]missing => return true [|] [.]error _ => return false catch _ => return false' \
  'def heldMove [(]sockPath daemonPath : String[)] [(]deadline : Nat[)] : IO Linger[.]Session[.]Claim[.]Move := do let holder ← holderAt sockPath daemonPath return Linger[.]Session[.]names[.]onLock [(]some holder[)] [(][(]← Os[.]Shell[.]monotonicMs[)] ≥ deadline[)]' \
  'private def takeDaemonLockAt [(]path : String[)] [(]listed : Bool[)] : IO [(]Option UInt32[)] := do let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] Os[.]hangMs acquire path [(]Os[.]Shell[.]nap deadline 10[)] listed' \
  'def takeDaemonLock [(]name : String[)] : IO [(]Option UInt32[)] := do takeDaemonLockAt [(]← daemonLockPath name[)] false' \
  'def Listed[.]takeDaemonLock [(]n : Listed[)] : IO [(]Option UInt32[)] := do takeDaemonLockAt [(]← n[.]daemonLockPath[)] true' \
  'def Listed[.]withLock [{]α : Type[}] [(]n : Listed[)] [(]action : IO α[)] : IO α := do withLockRetrying [(]← pathIn [(]← socketDir[)] n[.]name "[.]lock" true[)] [(]pure false[)] action [(]listed := true[)]' \
  'def Listed[.]withSessionLockRetrying [{]α : Type[}] [(]n : Listed[)] [(]retry : IO Bool[)] [(]action : IO α[)] : IO α := do withOwnership [(]← pathIn [(]← socketDir[)] n[.]name "[.]lock" true[)] [(]do let locks := [(]← stateDir[)] [+][+] "/[.]locks" ensureDir locks pathIn locks n[.]name "[.]lock" true[)] n[.]daemonLockPath retry true [(]do lockFilesGo n[.]name [(]← n[.]socketPath[)] [(]← n[.]notifyPath[)] [(]← pathIn [(]← stateDir[)] n[.]name "[.]ckpt" true[)] [(]← pathIn [(]← stateDir[)] n[.]name "[.]end" true[)][)] fun _ => action' \
  'def Listed[.]withSessionLock [{]α : Type[}] [(]n : Listed[)] [(]action : IO α[)] : IO α := n[.]withSessionLockRetrying [(]pure false[)] action' \
  'def Listed[.]withSessionLockBy [{]α : Type[}] [(]n : Listed[)] [(]deadline : Nat[)] [(]action : IO α[)] : IO α := do n[.]withSessionLockRetrying [(]heldRetry [(]← n[.]socketPath[)] [(]← n[.]daemonLockPath[)] deadline[)] action' \
  'private def heldRetry [(]sockPath daemonPath : String[)] [(]deadline : Nat[)] : IO Bool := do match ← heldMove sockPath daemonPath deadline with [|] [.]wait => Os[.]Shell[.]nap deadline 10 [|] _ => return false' \
  'def withSessionLockBy [{]α : Type[}] [(]name : String[)] [(]deadline : Nat[)] [(]action : IO α[)] : IO α := do withSessionLockRetrying name [(]heldRetry [(]← socketPath name[)] [(]← daemonLockPath name[)] deadline[)] action' \
  'def Listed[.]withLockBy [{]α : Type[}] [(]n : Listed[)] [(]deadline : Nat[)] [(]action : IO α[)] : IO α := do let path ← pathIn [(]← socketDir[)] n[.]name "[.]lock" true withLockRetrying path [(]heldRetry [(]← n[.]socketPath[)] [(]← n[.]daemonLockPath[)] deadline[)] action [(]listed := true[)]' \
  'def notifyPath [(]name : String[)] : IO String := socketIn name [.]notify false' \
  'def Listed[.]notifyPath [(]n : Listed[)] : IO String := socketIn n[.]name [.]notify true' \
  'def lockFilesGo [(]name socket notify checkpoint ending : String[)] : IO Bool := do let only := fun [(]present : Bool[)] => if present then [[]name[]] else [[][]] let records : Linger[.]Session[.]Records := [{] sockets := only [(]← thereAt socket[)], notifies := only [(]← thereAt notify[)], checkpoints := only [(]← thereAt checkpoint[)], endings := only [(]← thereAt ending[)], entries := only [(]← entryLeadsTo name[)], locks := [[]name[]] [}] return ![(]Linger[.]Session[.]names[.]release records name[)][.]locks[.]contains name' \
  'def withLock [{]α : Type[}] [(]path : String[)] [(]action : IO α[)] : IO α := withLockRetrying path [(]pure false[)] action' \
  'def withSessionLockRetrying [{]α : Type[}] [(]name : String[)] [(]retry : IO Bool[)] [(]action : IO α[)] : IO α := do withOwnership [(]← lockPath name[)] [(]stateLockPath name[)] [(]daemonLockPath name[)] retry false [(]release name[)] fun _ => action' \
  'def withSessionLockHeld [{]α : Type[}] [(]name : String[)] [(]retry : IO Bool[)] [(]action : List UInt32 → IO α[)] : IO α := do withOwnership [(]← lockPath name[)] [(]stateLockPath name[)] [(]daemonLockPath name[)] retry false [(]release name[)] action' \
  'def withSessionLock [{]α : Type[}] [(]name : String[)] [(]action : IO α[)] : IO α := withSessionLockRetrying name [(]pure false[)] action'; do
  flat_has "$paths_code" "$tie" \
    || fail "session paths or lifetime locking bypassed their contract: $tie"
done
# A listing row takes its name from the names table for the socket filename's ID (`listing_exact`,
# `Names.nameOf`), so both listings pass every directory entry through the exact ID check, as an
# upgraded image does the ID it was handed (`handed`), whose paths it then derives as spelled.
for tie in \
  'def handed [(]id : String[)] : IO Listed := do return ⟨← checkName id⟩' \
  'private def listNames [(]dir suffix : String[)] : IO [(]List Listed[)] := do ensureDir dir match ← Os[.]Shell[.]listFound dir with [|] [.]found names => return names[.]filterMap fun name => [(][(]name[.]dropSuffix[?] suffix[)][.]map [(]·[.]toString[)][)][.]bind fun key => if Linger[.]Session[.]Names[.]validKey key then some ⟨key⟩ else none [|] [.]missing => return [[][]] [|] [.]failed why => throw [(]IO[.]userError s!"the directory [{]dir[}] could not be listed: [{]why[}]"[)]' \
  'def listSocketNames : IO [(]List Listed[)] := do listNames [(]← socketDir[)] Linger[.]Session[.]socketSuffix' \
  'def listCkptNames : IO [(]List Listed[)] := do listNames [(]← stateDir[)] "[.]ckpt"'; do
  flat_has "$paths_code" "$tie" \
    || fail "session listing must check every directory entry with Names.validKey, as an upgraded image its handed ID: $tie"
done
# A lock file is deleted only by its holder, through `Os.Shell.unlinkHeld`, which deletes it only
# while the path names the held file, as `withOwnership` lets the locks go (`locks_named`), and a
# daemon lock's only by a holder of its checkpoint lock, just before that lock's own
# (`dropDaemonLock`), or by a takeover that gives up, which lets the daemon lock it took go and
# then deletes its file while it still holds its copy of the checkpoint lock (`giveUp`), as no
# process holds it then: a daemon takes it only while it holds the checkpoint lock and lets it go
# first (`takeDaemonLock`), and a probe never holds it but for its one shared attempt
# (`Os.Shell.lockHeld`), whose descriptor the deletion leaves on a file no path names, free, as a
# probe that came after it finds none. Linger.Session.Suites.Takeover gives up a takeover that took
# the daemon lock and finds neither a holder nor its file.
[ "$(code_count 'removeFile|rename' Linger/Session/WorldCode/Paths.lean)" -eq 1 ] \
  && [ "$(code_count 'dropDaemonLock' Linger/Session/WorldCode/Paths.lean)" -eq 2 ] \
  && [ "$(code_count 'dropDaemonLock' 'Linger/*.lean' ':!Linger/Session/WorldCode/Paths.lean')" -eq 1 ] \
  && flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Takeover.lean)" \
    'private def giveUp [(]d : Pidfd[)] [(]h : Held[)] : IO Unit := do if let some [(]fd, path[)] := h[.]daemonLock then close fd Paths[.]dropDaemonLock path for fd in h[.]ptyFd[.]toList [+][+] h[.]listenFd[.]toList [+][+] h[.]locks do close fd' \
  || fail "lock path construction and acquisition must delete a lock file only through Os.Shell.unlinkHeld, and a daemon lock's only through dropDaemonLock, by a holder of its checkpoint lock once it let the daemon lock go"
[ "$(code_count 'Os[.]Shell[.]unlinkHeld' Linger/Session/WorldCode/Paths.lean)" -eq 2 ] \
  || fail "a lock file is deleted other than by its holder as withOwnership lets each lock go"
flat_has "$client_code" 'let connected ← unixConnect path true if let [.]ok fd := connected then try Paths[.]checkSpelling path catch err => close fd throw err return connected' \
  || fail "successful connects must reject case-folded aliases and close on failure"
# A daemon started fresh first closes what the command that started it left open across exec
# (`Os.Shell.closeInherited`), and then runs its recovery and lifetime inside both ownership locks.
flat_has "$daemon_code" 'IO Unit := do closeInherited let entries := handed[.]getD [(][(]← environ[)][.]toList[.]map [(]·[.]data[.]toList[)][)] let pathVar [(]name : String[)] := [(]Linger[.]Session[.]process[.]varOf entries name[)][.]value name let deadline := [(]← monotonicMs[)] [+] Linger[.]Session[.]process[.]claimWaitMs let reported ← IO[.]mkRef false let last ← IO[.]mkRef [(]none : Option Start[.]Heard[)] let retry := claimRetry id name [(]← Paths[.]socketPath id[)] [(]← Paths[.]daemonLockPath id[)] deadline reported last [(]start[.]getD asks[)][.]heard Paths[.]withSessionLockHeld id retry fun locks => do ignoreSighup let tell [(]r : Start[.]Report[)] : IO Unit := [(]start[.]getD asks[)][.]tell r let didNot [(]resumes : Bool[)] [(]why : String[)] : String := s!"session .[{]name[}]. did not [{]if resumes then "resume" else "start"[}]: [{]why[}]" unless ← Names[.]reclaim name id do' \
  || fail "daemon recovery and lifetime must execute inside both ownership locks, once the name still leads to the ID"
# A variable that names a path, LINGER_DIR, HOME, SHELL or an XDG base directory, is read as
# linger's environment policy reads its bytes (`Env.pathOf`, `Env.xdgOf`, the policies `Standard`
# pins): of the entries this process's exec gave it (`Os.Shell.environ`), the first that sets it,
# as `getenv` finds it (`Start.valueOf`). One whose bytes are not UTF-8 is refused, naming it, and
# a relative XDG base directory is ignored, as the XDG Base Directory Specification says; none is
# read through `IO.getEnv`, which reads such bytes as other text, with U+FFFD, but where
# `olderDirs` stands for the builds that read them so. Linger.Session.Suites.Paths runs them
# relative and not UTF-8, and the suites of the commands that read one run it not UTF-8.
for tie in \
  'def readPath [(]policy : Option [(]List UInt8[)] → Linger[.]Os[.]Env[.]PathRead[)] [(]name : String[)] : IO Linger[.]Os[.]Env[.]PathRead := do return policy [(]Linger[.]Session[.]Start[.]valueOf [(][(]← Os[.]Shell[.]environ[)][.]toList[.]map [(]·[.]data[.]toList[)][)] name[)]' \
  'private def valueAs [(]policy : Option [(]List UInt8[)] → Linger[.]Os[.]Env[.]PathRead[)] [(]name : String[)] : IO [(]Option String[)] := do match [(]← readPath policy name[)][.]value name with [|] [.]ok value => return value [|] [.]error why => throw [(]IO[.]userError why[)]' \
  'def pathVar [(]name : String[)] : IO [(]Option String[)] := valueAs Linger[.]Os[.]Env[.]pathOf name' \
  'def xdgVar [(]name : String[)] : IO [(]Option String[)] := valueAs Linger[.]Os[.]Env[.]xdgOf name' \
  'def Place[.]ofSockets [(]dir runtime : Option String[)] [(]uid : UInt32[)] : Place := match dir, runtime with [|] some dir, _ => [.]ofNamed dir [|] none, some runtime => [{] base := runtime, named := false, chosen := [[]"linger"[]] [}] [|] none, none => [{] base := "[/]tmp", named := false, chosen := [[]s!"linger-[{]uid[}]"[]] [}]' \
  'private def socketPlace : IO Place := do let dir ← pathVar "LINGER_DIR" let runtime ← if dir[.]isSome then pure none else xdgVar "XDG_RUNTIME_DIR" return Place[.]ofSockets dir runtime [(]← Os[.]Shell[.]getuid[)]' \
  'def home : IO [(]Option String[)] := do return Linger[.]Os[.]Env[.]homeDir [(]← pathVar "HOME"[)] [(]some [(]← entryHome[)][)]' \
  'private def statePlace : IO Place := do let dir ← pathVar "LINGER_DIR" let stateHome ← if dir[.]isSome then pure none else xdgVar "XDG_STATE_HOME" let reached ← if dir[.]isSome [|][|] stateHome[.]isSome then pure none else home let host := sanitize [(]← Os[.]Shell[.]gethostname[)] IO[.]ofExcept [(]Place[.]ofState [(]Linger[.]Os[.]Env[.]stateDir dir stateHome reached host[)][)]' \
  'private def olderDirs [(]early : Bool[)] : IO Dirs := do if let some d← IO[.]getEnv "LINGER_DIR" then return [{] sockets := d, state := d [}] let uid ← Os[.]Shell[.]getuid let host := sanitize [(]← Os[.]Shell[.]gethostname[)] let runtime := [(]← IO[.]getEnv "XDG_RUNTIME_DIR"[)][.]filter fun d => early [|][|] !d[.]isEmpty let stateHome := [(]← IO[.]getEnv "XDG_STATE_HOME"[)][.]filter [(]!·[.]isEmpty[)] let home := [(]← IO[.]getEnv "HOME"[)][.]filter [(]!·[.]isEmpty[)]' \
  'def misreadByOlder : IO Bool := do let now ← dirs return [(]← olderDirs true[)] != now [|][|] [(]← olderDirs false[)] != now'; do
  flat_has "$paths_code" "$tie" \
    || fail "a variable that names a path is read other than as Env.pathOf or Env.xdgOf reads its bytes: $tie"
done
path_vars='getEnv "(LINGER_DIR|HOME|SHELL|XDG_[A-Z_]+)"'
[ "$(code_count "$path_vars" 'Linger/*.lean' ':!Linger/*/Suites/*' 'packages/*.lean')" -eq 4 ] \
  && [ "$(code_count "$path_vars" Linger/Session/WorldCode/Paths.lean)" -eq 4 ] \
  && [ "$(code_count 'olderDirs' Linger/Session/WorldCode/Paths.lean)" -eq 2 ] \
  || fail "a variable that names a path is read through IO.getEnv, which reads bytes that are not UTF-8 as other text, outside olderDirs"
# What linger keeps and listens on is its user's alone (`user_alone`): the directories it keeps
# its sessions in are `Linger.Os.Env.dirMode` and every file it writes there
# `Linger.Os.Env.fileMode`, whatever the umask, it keeps nothing in a directory it has not judged
# as `Linger.Os.Env.dirUse` does, and a session's daemon listens on the three Unix sockets
# `Session.listens` lists, its clients', its keyboard and its notifications'. The api suite runs linger under a umask that takes nothing away and
# finds no other mode in its directories, the smoke tests run each writer under one that takes
# everything away, and Linger.Session.Suites.Paths plants each kind of directory the judgement
# tells apart. These tie what runs to the parts: each writer of the os package takes the mode it
# gives first, and the program passes `fileMode` to each writer of a file and `dirMode` to the one
# of directories and to `Os.Shell.fchmod`, in `Paths.makeAbove` and `Paths.settle` alone, which
# `Paths.ensureDir` alone reaches, and in the move of an older linger's sessions, which makes only
# the `names` and `.locks` of the state directory that linger kept them in, once it judged it and
# each directory above it and found a file of a session there (`Shell.Migrate.run`), makes no file
# or directory and sets no mode another way, and spells no mode outside `Linger.Os.Env`, the
# policy's code and the wrong policies
# `Linger.Os.CoreSpec.Wrong` gives `user_alone`'s kills; and its daemon binds only the three
# sockets `Paths` names by `Session.listenPath` of the process bundle's `listens`, which
# `user_alone` states is `Session.listensOf`, whose names no other program module spells but the
# reference itself.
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
migrate_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Migrate.lean)"
[ "$(code_count '(^|[^[:alnum:]_])(makeDirs?|fchmod)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 4 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])(makeDirs?|fchmod)([^[:alnum:]_]|$)' Linger/Session/WorldCode/Paths.lean)" -eq 3 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])(makeDirs?|fchmod)([^[:alnum:]_]|$)' Linger/Session/WorldCode/Migrate.lean)" -eq 1 ] \
  && flat_has "$paths_code" 'def ensureDir [(]d : String[)] : IO Unit := do ensurePlace [(]← placeOf d[)]' \
  && flat_has "$migrate_code" 'let first ← contents old if first[.]files[.]all [(]·[.]id[.]isNone[)] && first[.]entries[.]isEmpty then removeEmpty levels old return [[][]] for sub in [[]"names", "[.]locks"[]] do discard <[|] Os[.]Shell[.]makeDir Linger[.]Os[.]Env[.]dirMode s!"[{]old[}]/[{]sub[}]"' \
  || fail "a directory linger keeps its sessions in is made, or given a mode, other than by Paths.ensureDir, with Linger.Os.Env.dirMode, or than the names and .locks of the judged state directory an older linger kept sessions in (user_alone)"
# A directory linger keeps sockets or state in is judged as `user_alone` states
# (`Linger.Os.Env.dirUse`, `Env.dirPolicy`): `Paths.settle` opens it with `Os.Shell.openDir`,
# through a link only where the policy says so, judges what the descriptor holds by the policy, as
# `Paths.entryOf` tells it, makes it where the policy says so and judges it again, and closes it
# through the descriptor; `Paths.ensurePlace` judges a place's base where the person named it and
# then each name linger chose below it, and `Paths.placeOf` keeps a directory of the environment's
# chosen where a named namespace is the environment's, as the command line's is. No other program
# module opens a directory so or judges one, and the names table judges the state directory and
# then its own, if there is one, before it reads it. The move of an older linger's sessions opens each directory of the place
# that linger kept them in through no link (`Shell.Migrate.entryAt`) and judges it before it reads
# it or makes anything there, outermost first (`Migrate.judge`, `Shell.Migrate.run`): it reads none
# that is not a directory of the user's own that no one else may write in, and makes none there.
for tie in \
  'private def entryOf [(]follow : Bool[)] : Os[.]Shell[.]DirFound → Linger[.]Os[.]Env[.]Entry [|] [.]missing => if follow then [.]other else [.]missing [|] [.]link => [.]link [|] [.]other => [.]other [|] [.]directory _ owner mode => [.]directory owner mode' \
  'let first ← Os[.]Shell[.]openDir path false let decided := Linger[.]Os[.]Env[.]dirUse uid named [(]entryOf false first[)] if decided == [.]make then makeAbove path discard <[|] Os[.]Shell[.]makeDir Linger[.]Os[.]Env[.]dirMode path let follow := decided == [.]follow let found ← if decided == [.]make [|][|] follow then Os[.]Shell[.]openDir path follow else pure first try match Linger[.]Os[.]Env[.]dirUse uid named [(]entryOf follow found[)], found with [|] [.]use, _ => pure [(][)] [|] [.]close, [.]directory fd _ _ => Os[.]Shell[.]fchmod fd Linger[.]Os[.]Env[.]dirMode [|] [.]refuse why, _ => throw [(]IO[.]userError s!"refusing the directory [{]path[}]: [{]why[.]words[}]"[)] [|] _, _ => throw [(]IO[.]userError s!"refusing the directory [{]path[}]: it changed as linger made it"[)] finally if let [.]directory fd _ _ := found then Os[.]Shell[.]close fd' \
  'def ensurePlace [(]p : Place[)] : IO Unit := do let uid ← Os[.]Shell[.]getuid if p[.]named then settle uid true p[.]base let mut dir := p[.]base for name in p[.]chosen do dir := s!"[{]dir[}]/[{]name[}]" settle uid false dir' \
  'if let some p := environment[.]bind fun [(]sockets, state[)] => within sockets state then return p if let some n := given then if let some p := within [(][.]ofNamed n[.]sockets[)] [(][.]ofNamed n[.]state[)] then return p throw' \
  'def namesRead : IO Linger[.]Session[.]Names[.]Read := do let state ← stateDir ensureDir state let dir := state [+][+] "/names" match ← Os[.]Shell[.]lookFound dir with [|] [.]missing => return [.]missing [|] [.]failed why => return [.]failed why [|] [.]found [(][)] => ensureDir dir match ← Os[.]Shell[.]listFound dir with'; do
  flat_has "$paths_code" "$tie" \
    || fail "a directory linger keeps sockets or state in is used other than as Linger.Os.Env.dirUse judges it (user_alone): $tie"
done
for tie in \
  'private def entryAt [(]path : String[)] : IO Linger[.]Os[.]Env[.]Entry := do match ← Os[.]Shell[.]openDir path false with [|] [.]missing => return [.]missing [|] [.]link => return [.]link [|] [.]other => return [.]other [|] [.]directory fd owner mode => Os[.]Shell[.]close fd return [.]directory owner mode' \
  'def run [(]levels : List String[)] [(]target : Paths[.]Dirs[)] [(]look : String → IO Contents := contents[)] [(]link : String → String → IO Bool := Os[.]Shell[.]linkNew[)] : IO [(]List String[)] := do let uid ← Os[.]Shell[.]getuid let some old := levels[.]getLast[?] [|] return [[][]] for dir in levels do match Linger[.]Session[.]Migrate[.]judge uid dir [(]← entryAt dir[)] with [|] [.]read => pure [(][)] [|] [.]absent => return [[][]] [|] [.]skip why => return [[]Linger[.]Session[.]Migrate[.]skipTell dir why[]] for sub in [[]"[.]locks", "logs", "names"[]] do let dir := s!"[{]old[}]/[{]sub[}]" if let [.]skip why := Linger[.]Session[.]Migrate[.]judge uid dir [(]← entryAt dir[)] then return [[]Linger[.]Session[.]Migrate[.]skipTell dir why[]] let first ← contents old'; do
  flat_has "$migrate_code" "$tie" \
    || fail "the place an older linger kept its sessions in is read before each of its directories is judged (user_alone): $tie"
done
[ "$(code_count 'Os[.]Shell[.]openDir' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' \
    ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 3 ] \
  && [ "$(code_count 'Os[.]Shell[.]openDir' Linger/Session/WorldCode/Migrate.lean)" -eq 1 ] \
  && [ "$(code_count 'entryAt' Linger/Session/WorldCode/Migrate.lean)" -eq 3 ] \
  && [ "$(code_count 'Linger[.]Os[.]Env[.]dirUse' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 2 ] \
  || fail "a directory linger keeps sockets or state in is opened or judged outside Paths.settle and the move of an older linger's sessions (user_alone)"
# A tell that asks the person to run `chmod go-w` on a directory is no call of it.
! code_grep '(^|[^[:alnum:]_])((IO[.]FS[.](writeFile|writeBinFile|createDir|createDirAll|withFile|Handle[.]mk|createTempFile|withTempFile|createTempDir|withTempDir)|setAccessRights)([^[:alnum:]_]|$)|chmod([^[:alnum:]_ ]|$| [^g]| g[^o]| go[^-]))' \
    'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
  || fail "the program makes a file or a directory, or sets a mode, other than through the os package's writers, which take the mode Linger.Os.Env gives (user_alone)"
! code_grep '(^|[^[:alnum:]_])0o[0-7]' 'Linger/*.lean' ':!Linger/Os/CoreCode/Env.lean' \
    ':!Linger/Os/CoreSpec.lean' ':!Linger/Os/CoreSpec/Wrong.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
  || fail "a mode is spelled outside Linger.Os.Env, whose modes user_alone states"
# The spec spells the bits alone by which `Env.dirPolicy` judges a directory the person named and
# `Env.ownerLacks` says what its owner may not do in it: three lines.
[ "$(code_count '(^|[^[:alnum:]_])0o[0-7]' Linger/Os/CoreSpec.lean)" -eq 3 ] \
  || fail "Linger/Os/CoreSpec.lean spells a mode other than the bits Env.dirPolicy and Env.ownerLacks judge a named directory by (user_alone)"
[ "$(code_count '(^|[^[:alnum:]_])(listenThen|dgramBind)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 3 ] \
  || fail "the program binds a socket other than the three of a session's daemon, which Session.listens lists (user_alone)"
[ "$(code_count '(^|[^[:alnum:]_])bindNotify([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 3 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])bindKeys([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 4 ] \
  || fail "a session's daemon binds its keyboard or its notifications' socket other than at the paths Paths gives it (user_alone)"
for tie in \
  'let sockPath ← Paths[.]socketPath id let some heard := Linger[.]Session[.]process[.]heard [(]← Inventory[.]lookFor id deadline[)] [|] do' \
  'let [(]listenFd, daemonLock, keysPath, keysFd, notifyPath, notifyFd[)] ← listenThen sockPath fun _ => do' \
  'let daemonLock ← Paths[.]takeDaemonLock id if daemonLock[.]isNone then report [(]daemonLockLine name[)] let keysPath ← Paths[.]keysPath id let notifyPath ← Paths[.]notifyPath id return [(]daemonLock, keysPath, ← bindKeys keysPath, notifyPath, ← bindNotify notifyPath[)] try setNonblock listenFd' \
  'let n ← Paths[.]handed id let sockPath ← n[.]socketPath let keysPath ← n[.]keysPath let notifyPath ← n[.]notifyPath' \
  'let listenFd := UInt32[.]ofNat w[.]listenFd let [(]keysFd, notifyFd, signals, locks, daemonLock[)] ← holdThen listenFd do' \
  'let [(]locks, daemonLock[)] ← handedLocks n [(]w[.]locks[.]map UInt32[.]ofNat[)] return [(]← bindKeys keysPath, ← bindNotify notifyPath, signals, locks, daemonLock[)]' \
  'keysFd ← bindKeys taken[.]keysPath' \
  'private def bindAt [(]path lack : String[)] [(]make : IO UInt32[)] : IO [(]Option UInt32[)] := do discard <[|] [(]IO[.]FS[.]removeFile path[)][.]toBaseIO try return some [(]← make[)] catch err => report s!"[^"]*" return none' \
  'private def bindKeys [(]path : String[)] : IO [(]Option UInt32[)] := bindAt path "what is typed goes through the session'\''s worker" do return [(]← listenThen path setNonblock[)][.]1' \
  'private def bindNotify [(]path : String[)] : IO [(]Option UInt32[)] := bindAt path "the program'\''s notifications go unread" [(]dgramBind path[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a session's daemon listens on a socket other than the three Session.listens lists (user_alone): $tie"
done
# A listener is held only through the os package's bracket, `Os.Shell.holdThen`, which closes it
# when what runs between taking it and serving it throws: left open, a daemon's listener would take
# the connection by which the command that began the daemon asks whether a live daemon holds the
# name, so that `start` would say the session runs and answer 1 where it did not start. Only
# `Os.Shell.listenThen` listens, holding what it made through `holdThen`, and a listener a daemon
# was handed (`w.listenFd`) goes into `holdThen` before anything else is done with it; the `try`
# that follows each setup closes it once the daemon serves. A listener a daemon took over
# (`taken.listenFd`) stays in its takeover's hold, which `giveUp` closes on any failure, until the
# daemon serves it: the takeover reads all it serves the session with before it ends the daemon it
# took the listener from (`Session.Takeover.Step.ready`), so `serveTaken` begins with the `try`
# that closes it. A session's worker holds the listener its holder starts it with, which stays the
# holder's as well: one that fails before it serves leaves the connections that wait there to the
# next. The shim's smoke tests check that a throwing setup leaves no listener.
os_shell_code="$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode.lean)"
for tie in \
  'def holdThen [{]α : Type[}] [(]fd : UInt32[)] [(]setup : IO α[)] : IO α := do try setup catch err => close fd throw err' \
  'def listenThen [{]α : Type[}] [(]path : String[)] [(]setup : UInt32 → IO α[)] : IO [(]UInt32 × α[)] := do let fd ← unixListen path return [(]fd, ← holdThen fd [(]setup fd[)][)]'; do
  flat_has "$os_shell_code" "$tie" \
    || fail "Os.Shell.holdThen no longer closes the listener it holds when its setup throws, or listenThen holds its listener other than through it: $tie"
done
# The shell that starts a daemon ignores SIGHUP, SIGINT and SIGQUIT itself before it starts it: a
# shell without job control has an `&` job ignore the last two, but bash's `exec` gives a job back
# the actions the shell began with, so a daemon the job execs would ignore them only where its
# shell's `exec` keeps them, and lingertest's check of what a detached start leaves its program
# fails where `/bin/sh` is bash.
flat_has "$os_shell_code" '"esac [|][|] exit 127; trap .. HUP INT QUIT; exec 3>&- 4>&- 5>&- 6>&- 7>&- 8>&- 9>&-; " [+][+]' \
  || fail "the shell that starts a detached program does not itself ignore SIGHUP, SIGINT and SIGQUIT, which bash's exec gives an & job back"
listen_got="$(code_grep '(^|[^[:alnum:]_])unixListen([^[:alnum:]_]|$)' 'Linger/*.lean' 'packages/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
    ':!packages/*/WorldCode/Checks.lean' | sed 's/^\([^:]*\):[0-9]*:[[:space:]]*/\1: /')"
listen_want="$(printf '%s\n' \
  'packages/os/Os/WorldCode.lean: def unixListen (path : String) : IO UInt32 := do' \
  'packages/os/Os/WorldCode.lean: checkCString "unixListen path" path' \
  'packages/os/Os/WorldCode.lean: Boundary.unixListen path' \
  'packages/os/Os/WorldCode.lean: let fd ← unixListen path' \
  'packages/os/Os/WorldSpec.lean: private opaque unixListen (path : @& String) : IO UInt32')"
[ "$listen_got" = "$listen_want" ] || {
  printf '  lines that name unixListen:\n%s\n' "$(printf '%s\n' "$listen_got" | sed 's/^/    /')" >&2
  fail "the program listens other than through Os.Shell.listenThen, which closes the listener when what runs before the daemon serves it throws"; }
for tie in \
  'return [(]← bindKeys keysPath, ← bindNotify notifyPath, signals, locks, daemonLock[)] try let pid := UInt32[.]ofNat w[.]childPid holdSession M id true st' \
  '[(]record : RecordFile M[)] : IO Unit := do let mut keysFd := none try setNonblock taken[.]listenFd'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a listener a daemon was handed is held other than through Os.Shell.holdThen until the try that closes it once it serves, or one it took over is read before that try: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])holdThen([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])holdThen([^[:alnum:]_]|$)' 'packages/*.lean' \
    ':!packages/*/WorldCode/Checks.lean')" -eq 2 ] \
  && [ "$(code_count 'w[.]listenFd' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
    ':!Linger/*/WorldCode/Checks.lean')" -eq 3 ] \
  && flat_has "$daemon_code" 'let handed := [(][[]w[.]listenFd, w[.]ptyFd[]] [+][+] w[.]locks[)][.]map UInt32[.]ofNat' \
  && flat_has "$daemon_code" 'let w := r[.]world let listenFd := UInt32[.]ofNat w[.]listenFd let ptyFd := UInt32[.]ofNat w[.]ptyFd' \
  || fail "Os.Shell.holdThen holds a listener other than listenThen's and the one an upgraded image was handed (adopt), or a handed listener is read other than there, as a holder hands it to its worker and as the worker takes it"
! code_grep '"[^"]*[.](sock|keys|notify)"' 'Linger/*.lean' ':!Linger/Session/CoreCode/Sockets.lean' \
    ':!Linger/Session/CoreSpec.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean' \
  || fail "a program module spells a session's socket itself: Paths names each by Session.listenPath of the process bundle's listens (user_alone)"
# A session's name is placed only where none is (`one_name`, `Os.Place.NoReplace`): every entry and
# every fresh ID's lock is placed through the names directory's `call` (`Linger.Session.names`),
# which never replaces a name, and nothing else in the session library links or renames without
# replacing but the move of an older linger's sessions, which places each file of one where no file
# is, a link, `Os.Shell.linkNew` as `Shell.Migrate.run` passes it but where a check fails it as across
# file systems, or else a copy that `Os.Shell.createFile` places so (`Shell.Migrate.place`), and each
# of its names through the names directory's own write (`Shell.Names.create`). `rename` decides by
# its `renamePlan` (`rename_plan`) from what the daemons said of the IDs its names led to, asked
# before it took the names lock, once it read again holding the lock that the names lead there.
names_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Names.lean)"
flat_has "$names_code" 'private def place [(]op : Linger[.]Session[.]Names[.]Op[)] [(]src dst : String[)] : IO Bool := do match Linger[.]Session[.]names[.]call op with [|] [.]link => Os[.]Shell[.]linkNew src dst [|] [.]renameNew => Os[.]Shell[.]renameNew src dst [|] [.]replace => throw' \
  || fail "a session's name is placed other than through Linger.Session.names.call, which never replaces one"
flat_has "$migrate_code" 'private def place [(]src dst : String[)] [(]lock : Option UInt32[)] [(]link : String → String → IO Bool[)] : IO [(]Option Placed[)] := do match ← [(]link src dst[)][.]toBaseIO with [|] [.]ok true => return some [{] path := dst, holder := lock, own := false [}] [|] [.]ok false => return none [|] [.]error _ => let bytes ← if lock[.]isSome then pure ByteArray[.]empty else IO[.]FS[.]readBinFile src unless ← Os[.]Shell[.]createFile Linger[.]Os[.]Env[.]fileMode dst bytes do return none' \
  || fail "a file of an older linger's session is placed other than where no file is (state_moves_whole)"
[ "$(code_count 'Os[.]Shell[.](linkNew|renameNew)' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 3 ] \
  && [ "$(code_count 'Os[.]Shell[.](linkNew|renameNew)' Linger/Session/WorldCode/Migrate.lean)" -eq 1 ] \
  || fail "a link or a rename that may not replace is made outside Names.place and Migrate.place"
# An older linger's sessions move as the names directory plans it (`state_moves_whole`,
# `Linger.Session.names.relocate`), of the groups of what the old place holds, read again once this
# process took the locks of each ID there, and of what the target holds: each ID the plan moves
# moves the files the plan names and takes the names it gives, and each that has nothing else loses
# the lock files and the entries the plan removes. The move holds the old place's names lock from
# before it takes the first lock of an ID to after it lets the last go (`run`), as an older linger's
# rename holds it, and takes the target's names lock only within that, as it places an ID's files
# and entries (`Shell.Names.withLock`), so that no sweep of the files no name leads to finds them
# before their names; no process takes them in the other order, since the move begins only as a
# command starts (`atStart`), holding no lock, from `main` and the chooser's route. It moves only
# into a state directory that is the account's home's, `<home>/.local/state/linger/<host>` of the
# account database's home, where no caller named the namespace, and only what an older linger run
# with HOME unset or empty kept in `/tmp/linger-$UID/state/<host>`. Linger.Session.Suites.Migrate
# moves each case of the plan between scratch places.
for tie in \
  'let now ← contents old let groups := groupsOf now [(][(]← locks[.]get[)][.]map [(]·[.]id[)][)] let theirs ← look target[.]state let plan := Linger[.]Session[.]names[.]relocate groups [(]targetOf theirs[)]' \
  'let files := plan[.]moves[.]filter g[.]files[.]contains let names := plan[.]names[.]filter [(]g[.]names[.]contains ·[.]1[)] if g[.]held then' \
  'for name in plan[.]unnames[.]filter g[.]names[.]contains do' \
  'if plan[.]removes[.]contains l[.]file then Os[.]Shell[.]unlinkHeld l[.]fd l[.]path' \
  'let lock := s!"[{]old[}]/names/[.]lock" let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] Linger[.]Session[.]names[.]lockWaitMs let mut fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode lock while fd < 0 do unless ← Os[.]Shell[.]nap deadline 10 do break fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode lock if fd < 0 then removeEmpty levels old return [[]Linger[.]Session[.]Migrate[.]busyTell old[]] let held := fd[.]toUInt64[.]toUInt32 let told ← try moveHeld old target look link finally try Os[.]Shell[.]unlinkHeld held lock finally Os[.]Shell[.]close held' \
  'Paths[.]withDirs target <[|] Shell[.]Names[.]withLock do' \
  'def atStart : IO Unit := do try if ← Paths[.]isNamed then return let home ← Paths[.]entryHome unless home[.]startsWith "/" do return let [.]ok state ← Paths[.]stateDir[.]toBaseIO [|] return let host := Linger[.]Target[.]Name[.]sanitize [(]← Os[.]Shell[.]gethostname[)] unless state == s!"[{]home[}]/[.]local/state/linger/[{]host[}]" do return let sockets ← Paths[.]socketDir let top := s!"[/]tmp/linger-[{]← Os[.]Shell[.]getuid[}]" for line in ← run [[]top, s!"[{]top[}]/state", s!"[{]top[}]/state/[{]host[}]"[]] [{] sockets, state [}] do IO[.]eprintln line'; do
  flat_has "$migrate_code" "$tie" \
    || fail "an older linger's sessions move other than as the names directory plans it, holding the old place's names lock and then the target's, from where that linger kept them into the account's home's state (state_moves_whole): $tie"
done
[ "$(code_count 'relocate' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && [ "$(code_count 'names/[.]lock' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' \
    ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 1 ] \
  && [ "$(code_count 'withLock' Linger/Session/WorldCode/Migrate.lean)" -eq 1 ] \
  && [ "$(code_count 'Os[.]Shell[.]flock' Linger/Session/WorldCode/Migrate.lean)" -eq 4 ] \
  && [ "$(code_count 'Migrate[.]atStart' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/WorldCode/Checks.lean')" -eq 2 ] \
  && [ "$(code_count 'Migrate[.](run|moveHeld)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' \
    ':!Linger/*/WorldCode/Checks.lean')" -eq 0 ] \
  && flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" '[|] [.]request request, _ => refusing Paths[.]dirs fun dirs => do Linger[.]Session[.]Shell[.]Migrate[.]atStart let env : Linger[.]App[.]Api[.]Env :=' \
  || fail "an older linger's sessions are planned elsewhere than as the move holds the old place's locks, its names locks are taken another way, or the move begins elsewhere than as a command starts (state_moves_whole)"
# The names directory reads as `names_one_to_one` states it (`NamesReadAsWritten`): each file whose
# name holds a name (`entryName`), with what a read of its bytes found (`Os.Shell.readFound`), its
# table as `Session.Names.readable` reads the files through the names directory
# `Linger.Session.names`, each ID by its `idOf`, where `load` reads it, a listing that failed
# throwing, and as `Session.Names.wholeOf` reads them where a release asks whether an entry leads to
# an ID, an entry it could not read leading to every ID; and an entry is written with its
# `entryBytes`.
for tie in \
  'if [(]Linger[.]Session[.]names[.]entryName name[)][.]isSome then let found : Os[.]Found [(]List UInt8[)] := match ← Os[.]Shell[.]readFound s!"[{]dir[}]/[{]name[}]" with [|] [.]found bytes => [.]found bytes[.]data[.]toList [|] [.]missing => [.]missing [|] [.]failed why => [.]failed why files := files[.]push [(]name, found[)] return [.]found files[.]toList' \
  'def namesTable : IO Linger[.]Session[.]Names[.]Table := do match ← namesRead with [|] [.]failed why => throw [(]IO[.]userError s!"the names directory could not be listed: [{]why[}]"[)] [|] read => return Linger[.]Session[.]Names[.]readable Linger[.]Session[.]names read' \
  'private def entryLeadsTo [(]id : String[)] : IO Bool := do match Linger[.]Session[.]Names[.]wholeOf Linger[.]Session[.]names[.]entryName Linger[.]Session[.]names[.]idOf [(]← namesRead[)] with [|] [.]ok table => return table[.]any [(]·[.]2 == id[)] [|] [.]error _ => return true'; do
  flat_has "$paths_code" "$tie" \
    || fail "the names directory is read other than as Session.Names.readable and wholeOf read it through Linger.Session.names (names_one_to_one): $tie"
done
flat_has "$names_code" 'def read : IO Table := Paths[.]namesTable' \
  || fail "the names table is read other than by Paths.namesTable, which reads it as Session.Names.readable does (names_one_to_one)"
# A command's load moves the entries whose names hold a bidirectional control as the names
# directory's `migrate` says (`names_one_to_one`), over the IDs of the files the listings of the
# state directory find, as a sweep's migration reads them (`Names.sessionIds`), and none where they
# are not whole, one by one with `move`, holding the names lock it takes at one attempt, and
# rename's load, which holds it, moves them first.
for tie in \
  'private def migrateHeld [(]table : Table[)] : IO Unit := do let some files ← filesNow [|] return let after := Linger[.]Session[.]names[.]migrate [(]Linger[.]Session[.]names[.]sessionIds files[)] table for [(]entry, moved[)] in table[.]zip after do if entry[.]1 != moved[.]1 then unless ← migrateOne table entry[.]1 moved[.]1 do return' \
  'def load : IO Table := do let table ← read unless table[.]any [(]Linger[.]Session[.]Names[.]holdsBidi ·[.]1[)] do return table match ← withLockBy [(]← Os[.]Shell[.]monotonicMs[)] [(]do migrateHeld [(]← read[)][)] with' \
  'def loadHeld : IO Table := do let table ← read unless table[.]any [(]Linger[.]Session[.]Names[.]holdsBidi ·[.]1[)] do return table migrateHeld table read'; do
  flat_has "$names_code" "$tie" \
    || fail "a load moves the names other than as Linger.Session.names.migrate says (names_one_to_one): $tie"
done
flat_has "$names_code" 'Os[.]Shell[.]writeFile Linger[.]Os[.]Env[.]fileMode tmp [(]ByteArray[.]mk [(]Linger[.]Session[.]names[.]entryBytes id[)][.]toArray[)]' \
  || fail "a names entry is written other than with Linger.Session.names.entryBytes (names_one_to_one)"
# Each change of a names entry reaches the device as `Names.flushes` says (`entries_durable`): the
# file it places flushed before it places it, the names directory after the change returned, and
# the state directory once it made the names directory, so that a crash leaves no entry or the
# whole one, never one that holds no ID. The one other placement claims a fresh ID's lock file.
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
flat_has "$cli_code" 'outcome ← Names[.]withLock do let table ← Names[.]loadHeld let read ← Names[.]readAll let oldNow ← Names[.]lookupRead read old let newNow ← if valid then Names[.]lookupRead read new else pure [(][.]leads none[)] let unread := [[][(]old, oldNow[)], [(]new, newNow[)][]][.]findSome[?] fun [(]name, found[)] => match found with [|] [.]unread why => some [(]name, why[)] [|] [.]leads _ => none if let some named := unread then unresolved[.]set [(]some named[)] return some [(][.]refuse [.]missing[)] unless oldNow == [.]leads oldId && newNow == [.]leads newId do return none' \
  || fail "rename decides on names other than those it read again holding the names lock, each as a command reads it (unread_refused)"
flat_has "$cli_code" 'match Linger[.]Session[.]names[.]renamePlan valid oldHeld [(]older[.]getD false[)] newHeld, oldId with' \
  || fail "rename decides other than by Linger.Session.names.renamePlan"
# A rename that placed its name checks it against `Names.rename` and then writes the session's
# name record carrying the new name, which a sweep writes again where the write fails
# (`records_named`).
for tie in \
  'let after := Linger[.]Session[.]names[.]rename table old new id unless Linger[.]Session[.]names[.]resolve [(]← Names[.]read[)] new == Linger[.]Session[.]names[.]resolve after new do throw [(]IO[.]userError s!"the names changed while .[{]old[}]. was renamed .[{]new[}]."[)]' \
  'discard <[|] [(]Names[.]writeRecord id new[)][.]toBaseIO return some Linger[.]Session[.]Names[.]Rename[.]Plan[.]move'; do
  flat_has "$cli_code" "$tie" \
    || fail "a rename writes its session's name record other than once it placed the name it checked (records_named): $tie"
done
# A command reads where a name leads as the names directory's `lookup` says (`unread_refused`): of
# what its read of the names directory found and of the name record of the session whose ID is
# the name, which it reads only where the entries it could read lead the name to that ID by its
# key; a listing shows each session by the name `shows` gives, its record read only where no entry
# leads to it; and a name record is read as the system finds it and written whole, through a
# temporary sibling of the writer's own (`Os.Shell.replaceFresh`), as `recordCall` says
# (`entries_durable`).
for tie in \
  'def recordOf [(]id : String[)] : IO [(]Os[.]Found [(]List UInt8[)][)] := do return bytesOf [(]← Os[.]Shell[.]readFound [(]← Paths[.]namePath id[)][)]' \
  'def writeRecord [(]id name : String[)] : IO Unit := do match Linger[.]Session[.]names[.]recordCall with [|] [.]replace => Os[.]Shell[.]replaceFresh Linger[.]Os[.]Env[.]fileMode [(]← Paths[.]namePath id[)] [(]ByteArray[.]mk [(]Linger[.]Session[.]names[.]recordBytes name[)][.]toArray[)]' \
  'def lookupRead [(]read : Linger[.]Session[.]Names[.]Read[)] [(]name : String[)] : IO Linger[.]Session[.]Names[.]Lookup := do let record ← if Linger[.]Session[.]names[.]resolve [(]Linger[.]Session[.]Names[.]readable Linger[.]Session[.]names read[)] name == some name then recordOf name else pure [.]missing return Linger[.]Session[.]names[.]lookup read record name' \
  'def lookup [(]name : String[)] : IO Linger[.]Session[.]Names[.]Lookup := do discard load lookupRead [(]← readAll[)] name' \
  'def shownOf [(]t : Table[)] [(]id : String[)] [(]record : IO [(]Os[.]Found [(]List UInt8[)][)][)] : IO [(]Option String[)] := do let found ← if t[.]any [(]·[.]2 == id[)] [|][|] [(]Linger[.]Session[.]names[.]nameOf t id[)][.]isNone then pure [.]missing else record return Linger[.]Session[.]names[.]shows t found id'; do
  flat_has "$names_code" "$tie" \
    || fail "a name is looked up, shown, or its record read or written other than as Linger.Session.names says (unread_refused, entries_durable): $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])replaceFresh([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  || fail "a file is placed through a temporary sibling of its writer's own other than as writeRecord places a name record (entries_durable)"
# The runtime calls the names directory's parts through the bundle `names_one_to_one`,
# `one_owner` and `records_named` state, `Linger.Session.names`, as the ties above and below pin,
# and none by the name the bundle is built of: the `Names.resolve`, `Names.nameOf` and
# `Names.claim` it calls bare are its own IO (`Linger.Session.Shell.Names`), which reads the
# directory on disk, and `Names.swept`, `Names.pruned` and `Names.there` are the specification's,
# which it calls as the bundle's `sweep` and `prune`.
! code_grep '(^|[^[:alnum:]_.])((Linger[.])?Session[.]Names[.](resolve|nameOf|claim|rename|call|entryFile|entryName|entryBytes|idOf|Rename[.]plan)|((Linger[.])?Session[.])?(Claim[.]enters|Locks[.]release|Names[.]lockWaitMs|Names[.]swept|Names[.]pruned|Names[.]there))([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a part of the names directory by its name: call it through Linger.Session.names, the directory the headlines state"
# A rename waits for the names lock another rename holds for the directory's `lockWaitMs`, which
# `patient` holds to the hang bound, and then refuses.
flat_has "$names_code" 'let mut fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode path while fd < 0 do unless ← Os[.]Shell[.]nap deadline 10 do break' \
  && flat_has "$names_code" 'def withLock [{]α : Type[}] [(]action : IO α[)] : IO α := do match ← withLockBy [(][(]← Os[.]Shell[.]monotonicMs[)] [+] Linger[.]Session[.]names[.]lockWaitMs[)] action with' \
  || fail "a rename waits for the names lock other than for Linger.Session.names.lockWaitMs"
# A sweep makes the writes the names directory plans (`Names.writes`, `records_named`) of what it
# read: the listings of the state directory, then the names directory, then the bytes of the name
# records and end records the listings found, in that order (`readsNow`), holding the names lock,
# which it takes at one attempt, once a first look without it found a write to make; each one after
# another as `Names.nextWrite` starts it, none once `Names.sweepMs` passed since it took the lock;
# and it tells what `Names.told` says of what it read and did (`Names.Told`). A re-link places its
# entry only holding the key's locks, taken at one attempt, where a look holding them finds the key
# free (`Names.taken`), of what that look read, its table as a load migrates it, the IDs of the
# files its listings found but the key's lock file this process holds, and what each session's name
# record says, so that no key a start is giving its session goes to another; a name record of a
# re-link that gave way gives way with it. A removal holds the ID's locks, taken at one attempt, and
# yields to a command that waits for one of the ID's reports; it removes each of the ID's files but
# its lock files, which go only as the locks are let go (`Locks.release`), and its sockets once it
# removed any, only where the look proves that nothing listens on them (`Paths.unheardAt`): a
# daemon of another state directory that shares the runtime directory listens there though this
# process holds the ID's locks, once a cleaner took the socket's lock file. A rename and a load's
# move sweep the ID they replaced under its name (`Names.sweepReplaced`), and a listing of every
# session sweeps every ID no name leads to (`Names.sweep`) once its rows are shown, before it lets
# go of the locks of every ID nothing names. The identity suite re-links sessions whose entries
# went, the overview suite sweeps such files, held and not, the attach suite renames sessions over
# ended ones' names, and the robust suite keeps the socket of such a daemon, its queue of
# connections full and with room.
for tie in \
  'let waits := gone[.]filter [(]·[.]name[.]endsWith "[.]wait"[)] if ← waits[.]anyM fun f => probedHeld [(]pathOf state f[)] then return [.]yielded let mut failed : Option String := none for f in gone[.]filter [(]·[.]dir != "[.]locks"[)] do' \
  'unless gone[.]isEmpty do if ← Paths[.]unheardAt id then for path in [[]← Paths[.]keysPath id, ← Paths[.]notifyPath id, ← Paths[.]socketPath id[]] do' \
  'def sweepReplaced [(]id : String[)] : IO Unit := do try let listing ← stateListing let read ← readAll discard <[|] removeHeld id [(]Linger[.]Session[.]names[.]sweep read [[][]] [[]id[]] [(]listingFor listing id[)] [[][]][)] catch _ => pure [(][)]' \
  'private def readsNow : IO Linger[.]Session[.]Names[.]Reads := do let listing ← stateListing let read ← readAll return [{] read, listing, contents := ← contentsOf listing [}]' \
  'def sweep [(]between : IO Unit := pure [(][)][)] : IO Told := do try let first ← readsNow if [(]Linger[.]Session[.]names[.]writes first [(]some first[)][)][.]isEmpty then return toldBy [(]Linger[.]Session[.]names[.]told first none [[][]][)] first[.]read let made ← withLockBy [(]← Os[.]Shell[.]monotonicMs[)] do let since ← Os[.]Shell[.]monotonicMs let held ← readsNow between return [(]held, ← makeAll held since [(]Linger[.]Session[.]names[.]writes first [(]some held[)][)][)] match made with [|] some [(]held, outcomes[)] => return toldBy [(]Linger[.]Session[.]names[.]told first [(]some held[)] outcomes[)] held[.]read [|] none => return toldBy [(]Linger[.]Session[.]names[.]told first none [[][]][)] first[.]read catch _ => return [{][}]' \
  'for _ in planned do match Linger[.]Session[.]names[.]nextWrite since [(]← Os[.]Shell[.]monotonicMs[)] left with [|] none => break [|] some [(]write, rest[)] => left := rest let outcome ← match write with [|] [.]relink name id => relinkOne name id [|] [.]record id name => if gaveWay[.]contains id then pure [.]yielded else recordOne id name [|] [.]remove id => removeOne id [(][(]Linger[.]Session[.]names[.]sweep held[.]read [[][]] [[][]] held[.]listing held[.]contents[)][.]filter [(]·[.]id == some id[)][)]' \
  'if [(]Linger[.]Target[.]Name[.]check name[)][.]isSome && name != id then match ← Paths[.]withSessionLockIfFree name [(]relinkFree name id[)] with [|] some outcome => return outcome [|] none => return [.]yielded return if ← create name id then [.]made else [.]yielded' \
  'private def relinkFree [(]name id : String[)] : IO Linger[.]Session[.]Names[.]Outcome := do let reads ← readsNow match Linger[.]Session[.]Names[.]wholeOf Linger[.]Session[.]names[.]entryName Linger[.]Session[.]names[.]idOf reads[.]read, Linger[.]Session[.]Names[.]filesOf reads[.]listing with [|] [.]ok t, [.]ok files => let files := besides name files let ids := Linger[.]Session[.]names[.]sessionIds files if Linger[.]Session[.]Names[.]taken ids [(]Linger[.]Session[.]Names[.]carriedIn files reads[.]contents[)] [(]Linger[.]Session[.]names[.]migrate ids t[)] name then return [.]yielded return if ← create name id then [.]made else [.]yielded' \
  'match ← Paths[.]withSessionLockIfFree id [(]removeHeld id gone[)] with [|] some outcome => return outcome [|] none => return [.]yielded' \
  'for step in Linger[.]Session[.]names[.]replaces do match step with [|] [.]forget => match ← [(]IO[.]FS[.]removeFile [(]← Paths[.]recordPath gone[)][)][.]toBaseIO with [|] [.]ok [(][)] [|] [.]error [(][.]noFileOrDirectory [.][.][)] => pure [(][)] [|] [.]error err => throw err [|] [.]unname => if named then remove new [|] [.]place => placed ← placeNew [|] [.]sweep => sweepReplaced gone return placed' \
  'let moved ← move old new if moved then sweepReplaced new return moved'; do
  flat_has "$names_code" "$tie" \
    || fail "a sweep writes the state directory or the names directory other than as Linger.Session.names.writes says, holding the names lock and each key's and ID's locks, or a rename replaces a session other than as Linger.Session.names.replaces says (records_named, replaced_gone): $tie"
done
# A listing of every session also prunes, holding the names lock, which it takes at one attempt,
# once a first look without it found an entry whose ID has neither a checkpoint nor an end record,
# each entry whose session is not there, as the names directory's `prune` says
# (`entries_recorded`), none unless the read of the names directory and the listings of the state
# directory are whole, holding the ID's locks, taken at one attempt, a command that waits for one
# of the ID's reports counting as a holder, and then the ID's files; a request that started nothing
# drops its own ID so once who told how it ended is decided (`Names.dropOwn`, `Process.keeps`). A
# fresh ID's claim, its checkpoint lock, is held from before its entry is placed until the command
# holds its request's wait lock, which keeps any prune from the ID from then on, and the command
# and the daemon look at the name again then, placing the entry again where a prune took it
# (`Names.recheck`, `Names.reclaim`). The overview suite prunes such entries, held and not, and the
# agent suite starts a session of a fresh ID that leaves nothing once it answers.
for tie in \
  'let listing ← stateListing let read ← readAll let held := if ← waitedFor listing id then [[]id[]] else [[][]] let gone := [(]Linger[.]Session[.]names[.]prune read held listing[)][.]filter [(]·[.]2 == id[)] for e in gone do remove e[.]1 if [(]own [|][|] !gone[.]isEmpty[)] && !thereOf held listing id then sweepReplaced id' \
  'def prune : IO Unit := do try let unrecorded [(]read : Linger[.]Session[.]Names[.]Read[)] [(]listing : Linger[.]Session[.]Names[.]Listing[)] : List String := [(][(]Linger[.]Session[.]names[.]prune read [[][]] listing[)][.]map [(]·[.]2[)][)][.]eraseDups if [(]unrecorded [(]← readAll[)] [(]← stateListing[)][)][.]isEmpty then return discard <[|] withLockBy [(]← Os[.]Shell[.]monotonicMs[)] do let read ← readAll for id in unrecorded read [(]← stateListing[)] do discard <[|] [(]Paths[.]withSessionLock id [(]pruneId id false[)][)][.]toBaseIO catch _ => pure [(][)]' \
  'withLockBy [(][(]← Os[.]Shell[.]monotonicMs[)] [+] Linger[.]Session[.]names[.]lockWaitMs[)] do discard <[|] [(]Paths[.]withSessionLock id [(]pruneId id true[)][)][.]toBaseIO' \
  'let fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode tmp if fd < 0 then throw' \
  'return [{] name, id, claim := some [(]← IO[.]mkRef [(]some held[)][)] [}]' \
  'def recheck [(]s : Ref[)] : IO Unit := do try discard <[|] [(]withLock [(]reclaim s[.]name s[.]id[)][)][.]toBaseIO finally discard <[|] s[.]letGo'; do
  flat_has "$names_code" "$tie" \
    || fail "a prune removes an entry other than as Linger.Session.names.prune says, holding the names lock and the ID's locks, or a fresh ID's claim goes before its request's wait lock holds the ID (entries_recorded): $tie"
done
flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Inventory.lean)" 'def tidy [(]named : List String[)] [(]told : Names[.]Told → IO Unit := fun _ => pure [(][)][)] : IO Unit := do try Names[.]prune told [(]← Names[.]sweep[)] let kept := [(]← Paths[.]listSocketNames[)] [+][+] [(]← Paths[.]listCkptNames[)] [+][+] [(]← Paths[.]listRecordNames[)] sweepLocks [(]kept[.]map [(]·[.]name[)] [+][+] named[)]' \
  && [ "$(code_count '(^|[^[:alnum:]_.])Names[.](prune|sweep)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])tidy([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  || fail "a listing of every session prunes the entries of the sessions that are not there and sweeps the files no name leads to other than once its rows are shown (Inventory.tidy), before it lets go of the locks of every ID nothing names (records_named, entries_recorded)"
# A start takes a name only by the process's `result` (`start_one_owner`), a held name kept by
# the session `Start.planOf` names, decided before the program's start, by the command, once the
# daemon that holds the name answered (`heardOf`), and again by the daemon holding the name, which reads a saved session's checkpoint and end record only to
# say its line (`savedLine`), and never resumes a checkpoint; a resume runs only a saved session's
# program, by the process's `resumes` (`one_owner`, as `Start.resumeOf` says), or nothing, and the
# command begins no daemon for a name the same finds no session holding (`noneHolds`). Every other
# daemon starts from what the name's checkpoint holds as `Recovery.decide` says
# (`resume_restores`), holding the name: a refusal starts nothing over a checkpoint that does not
# decode, and the command's daemon, the offline readers and an attach whose daemon refused all ask
# it of the file's bytes. Linger.Session.Suites.Resume writes damaged checkpoints at a saved
# session's path.
for tie in \
  'if let some req := start then let saved := [(]Linger[.]Session[.]process[.]saved [(]← Os[.]Shell[.]lookFound [(]← Paths[.]ckptPath id[)][)][)][.]getD true if resume then match Linger[.]Session[.]process[.]resumes heard saved with' \
  '[|] [.]resume => pure [(][)] else if let [.]held plan := Linger[.]Session[.]process[.]result heard saved none then match plan with [|] [.]saved =>' \
  'match ← recover false with [|] [.]error [(]status, why[)] => req[.]tell [(][.]failed status why[.]toUTF8[.]toList[)] [|] [.]ok _ => let line := savedLine name [(]← record[.]load[.]toBaseIO[)][.]toOption[.]join req[.]tell [(][.]saved line[.]toUTF8[.]toList[)] [|] [.]ending => req[.]tell [(][.]failed Linger[.]Os[.]Answer[.]notDone[.]code[.]toUInt8 [(]endingLine name[)][.]toUTF8[.]toList[)] [|] _ => req[.]tell [.]running return' \
  'if heard != [.]nobody then discard <[|] asks[.]take return' \
  'let recovered ← if start[.]isSome && !resume then pure [(][.]ok none[)] else recover !resume if let [.]error [(]status, why[)] := recovered then let missing := status == Linger[.]Os[.]Answer[.]notFound[.]code[.]toUInt8 tell [(]if missing then [.]missing why[.]toUTF8[.]toList else [.]failed status why[.]toUTF8[.]toList[)] if start[.]isNone [|][|] missing then report s!"linger: [{]why[}]" return let saved := recovered[.]toOption[.]join'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a start took a name outside Session.process.result, or a resume started anything but a saved session: $tie"
done
flat_has "$cli_code" 'if let some heard[[:space:]]*← heardOf s[.]id [(]← env[.]waits s[.]name[)] then if let [.]held plan := Linger[.]Session[.]process[.]result heard false none then unless plan == [.]ending do return ← startRefused env s let report ← Paths[.]startReportPath s[.]id' \
  || fail "start began a daemon for a name other than as Session.process.result decides"
[ "$(code_count '(process|Start)[.](plan|result)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/Suites/*' ':!Linger/*/CoreSpec.lean' ':!Linger/Session/CoreCode/Start.lean' ':!Linger/Session/CoreCode/Process.lean')" -eq 2 ] \
  || fail "a start is decided outside the command's and the daemon's Session.process.result"
flat_has "$cli_code" 'return [(]Linger[.]Session[.]process[.]heard look[)][.]map [(]Linger[.]Session[.]process[.]resumes · saved[)] == some [.]missing' \
  || fail "resume began no daemon for a name other than as Session.process.resumes decides"
[ "$(code_count '(process|Start)[.](resumes|resumePlan)([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/Suites/*' ':!Linger/*/CoreSpec.lean' ':!Linger/Session/CoreCode/Start.lean' ':!Linger/Session/CoreCode/Process.lean')" -eq 2 ] \
  || fail "a resume is decided outside the command's and the daemon's Session.process.resumes"
for tie in \
  'private def recoverFor [(]s : Names[.]Ref[)] [(]create : Bool[)] : IO Daemon[.]Recovered := do let read ← Resume[.]lookCkpt s[.]id match Linger[.]App[.]client[.]recover create read with [|] [.]fresh => return [.]ok none [|] [.]resume ck => return [.]ok [(]some [(]ck[.]vt, ck[.]cwd, ck[.]fields[)][)] [|] [.]refuse answer => return [.]error [(][(]Linger[.]App[.]cli[.]code answer[)][.]toUInt8, ← refusalText s read[)]' \
  'let read ← Resume[.]lookCkpt name match Linger[.]App[.]client[.]recover true read with [|] [.]refuse answer => return some [(]answer, read[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command started from a checkpoint other than as Linger.App.client.recover says: $tie"
done
[ "$(code_count 'recoverFor [{] name, id [}]' Linger/App/WorldCode/Api.lean)" -eq 3 ] \
  || fail "every daemon a command begins, for attach, start and resume, recovers through recoverFor"
! code_grep '(^|[^[:alnum:]_])(loadBytes|store[.]load)([^[:alnum:]_]|$)' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/Session/WorldCode/Resume.lean \
  || fail "a command decodes a checkpoint itself: ask Linger.App.client.recover, which never takes bytes that do not decode for no checkpoint"
# An upgraded image resumes only from a session a daemon hands over (`Handoff.load`, the session
# machine's `load`, `load_valid`), which the `ending_protocol` headline reaches every handed origin
# through: `adopt` takes the handoff through its machine's `load`, `Linger.Session.impl`'s, which
# the Lean API hands it, and no program module decodes a handoff itself by the codec's name; the
# session machine has no field that decodes one, so its `load` is the only way in.
# Linger.Session.Tests.Handoff refuses what no daemon hands over.
code_grep '^[[:space:]]+let some [(]st, w[)] := bytes[.]bind [(]M[.]load ·[.]toList[)] [|]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "an upgraded image takes its handoff other than through the session machine's load, Handoff.load"
! code_grep '(^|[^[:alnum:]_])Handoff[.]decode([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/Suites/*' \
  || fail "a program module decodes a handoff itself: take it through the session machine's load, Handoff.load, which refuses a session no daemon hands over"
# A daemon writes only the handoff `Handoff.save`, the session machine's `save`, gives
# (`upgrade_continues`, `formats_round_trip`): no program module encodes one itself.
! code_grep '(^|[^[:alnum:]_])Handoff[.]encode([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/*/Suites/*' \
  || fail "a program module encodes a handoff itself: write the one the session machine's save, Handoff.save, gives, which refuses a session the handoff would lose part of"
# A worker replaces its image only with a binary that takes the format it packs its session in
# (`upgrade_continues`): `upgradeTo` reads the formats the binary prints as the process's
# `readFormats` does and refuses as the process's `proceeds` does on them alone, before it says
# anything to its holder. It then packs the session as its last round left it, through the machine's
# `pack`, each connection with all it is owed, says it as the new base, and pauses, so that the
# holder keeps what it reads from then on for the new image; hears what the holder told before the
# pause, which no round took and the holder tells again; and execs the binary once, keeping the
# process's `kept` and its channel. It writes no file, and the round that begins it waited for each
# write in flight (`Rt.replacing`, daemon.sh). One whose exec fails says that it is here and goes on
# from what its holder then tells it, the start first. The new image takes the session up as any
# worker does (`work`), and one that ends before its first round leaves the holder to start another,
# of the binary that ran before (`worker_follows`, `workers_cost_nothing`). No program module but
# these packs a session or takes one up from a packed one. The routes an older daemon asks print the
# process's `formatsText` and answer by the binary's own load (the process's `takes`) in the
# process's `takesLine`. Linger.Session.Suites.Upgrade refuses a target that names no format or
# another, upgrades while linger refuses the logs directory and while a save is late, and goes on
# with the image before it after a target that ends as it starts.
for tie in \
  '[|] [.]ok answer => match Linger[.]Session[.]process[.]readFormats answer with [|] some formats => pure formats' \
  'unless Linger[.]Session[.]process[.]proceeds [(]some formats[)] do' \
  'let world : Linger[.]Session[.]Handoff[.]World := [{] rt[.]world with signals, conns, asker [}] let some packed := M[.]pack rt[.]st world [|] return [(]rt, "[^"]*"[)] let mut rt ← [(]← rt[.]say [(][.]base 0 packed[)][)][.]say [.]pause rt := [{] rt with marked := false, packing := none, noted := [(]0, packed[.]size[)] [}] while !rt[.]marked [&][&] !rt[.]lost do rt ← rt[.]listen if rt[.]lost then return [(]rt, "[^"]*"[)] -- the exec keeps every descriptor the packed session names [(] [)] let keep := [(][(]Linger[.]Session[.]process[.]kept world[)][.]map UInt32[.]ofNat[)][.]toArray[.]push rt[.]chan let why ← try execImage exe [(]rt[.]childArgs [+][+] Session[.]talk[.]begins id rt[.]chan[.]toNat true[)][.]toArray keep pure "[^"]*" catch err => pure s!"[^"]*" rt ← rt[.]say [(][.]here rt[.]exe[)] -- what no round took is told again, [^{]* return [(][{] rt with items := [.]none, said := false [}], s!"[^"]*"[)]' \
  'let some packed := task[.]get [|] return rt return [{] [(]← rt[.]say [(][.]base rounds packed[)][)] with noted := [(]bytes, packed[.]size[)] [}]' \
  'let some base := M[.]pack st [{] w with ptyIn := [[][]] [}] [|] throw [(]IO[.]userError "[^"]*"[)]' \
  'let some r := Session[.]worker[.]resume M start [|] throw [(]IO[.]userError "[^"]*"[)]'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a worker execs a new image before that binary names the format of its packed session, or hands over other than the session its last round left, or a worker takes a session up other than from its holder: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])M[.](pack|unpack)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 3 ] \
  && [ "$(code_count 'Session[.](worker[.]resume|holder[.](begin|step)|talk[.](tell|say|told|said|begins|begun)|eventNotes[.](note|events))([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 15 ] \
  && ! code_grep '(^|[^[:alnum:]_])Hold[.](note|eventsOf|eventOf|eventParts|begins|begun|tell|say|words|toldOf|saidOf|roundOf|startOf|State|step|resume|takes|passesOver)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a session is packed, or its holder and its worker keep what they hold or talk, elsewhere than in a daemon's few places, or by a part's own name: call it through Linger.Session.holder, worker, talk and eventNotes, which the headlines state"
# The loop's module names `execImage` once more, in its list of the os package's calls
# (`loop_off_disk`), which the count skips.
[ "$(code_grep '(^|[^[:alnum:]_])execImage([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    | grep -vc '^Linger/Session/WorldCode/Daemon/Loop[.]lean:[0-9]*:  signalRead .* execImage[)]$')" -eq 1 ] \
  || fail "a program module execs an image other than where an upgrade asks the binary first"
for tie in \
  '[|] [[]"__handoff-takes", path[]] => let bytes := [(]← IO[.]FS[.]readBinFile path[)][.]toList IO[.]print [(]Linger[.]Session[.]process[.]takesLine [(]Linger[.]Session[.]process[.]takes bytes[)][)] return [.]done' \
  '[|] [[]"__handoff-formats"[]] => IO[.]println Linger[.]Session[.]process[.]formatsText return [.]done'; do
  flat_has "$cli_code" "$tie" \
    || fail "a binary answers whether it takes a handoff other than by its own load: $tie"
done
# A request's answer is true (`start_answer_true`), `start`'s, `resume`'s and an attach's alike.
# The command makes the request's ticket before it begins the daemon. The daemon takes it once, at
# its commit point, once its session's first writes landed and before its socket's listen, or
# before its first report, and starts nothing when the command took it, or went while it waited
# (the process's `runs`); it reports only holding it. The command takes it once its bounded wait
# has run out, and then answers that nothing starts; otherwise it waits for the daemon's report,
# and says the program runs only by the process's `answer`. Linger.Session.Suites.Resume checks
# both sides, of a resume and an attach.
[ "$(code_count '[.]take[)]|process[.]runs|listenThen sockPath' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  || fail "a daemon takes its request's ticket and listens only at its one commit point"
# A start waits for no flush and for no save (`one_owner`). The daemon's first writes, the previous
# final screen's removal and the record that says its program runs, which flush nothing, as the
# process says of a save the begin fence waits for (`Process.fenceFlushes`, `flushes_follow`,
# `Os.Shell.placeFile`), run on the disk's writer, one after the other, and the daemon waits for the
# last of them, however long the disk takes, since no clock decides that fence
# (`Process.fenceDecides`, `last_write_decides`): it says once, a second later, that it still waits,
# for whoever reads its log. Once they landed it takes its request's ticket, so that a command whose
# own wait ran out while the disk was slow took it first and answered for certain that nothing
# starts; and once one failed it tells why, linger's own failure (`Process.unsaved`). The process's
# `begins` then decides from whether a save holds the session, a resumed session's loaded checkpoint
# and, for a new session, none yet, before the socket listens, the daemon lock is taken and the
# program starts, and linger's begins either (`start_runs`). The daemon tells `start` that its
# program runs only once it started, and a session that does not start, whatever kept it from
# starting, puts back each of its first writes that landed, as the process says (`putBack`,
# `Process.putsBack`, `refused_leaves_nothing`), flushing nothing, once its daemon stops listening,
# as the cleanup ties below pin. A new session's first save is its loop's, at its first tick: until
# one landed, by a link that never replaces a checkpoint, the daemon replaces and removes no
# checkpoint, since none is its own, and a resumed session's is the one it loaded. Its holder keeps
# whether it is, and tells each worker as it starts: one that follows a worker that said a round, or
# ended, takes what is there as the session's own. Linger.Session.Suites.Agent checks a start and an
# attach whose first save fails, which start, Linger.Session.Suites.Robust a start whose saves the
# disk holds up, which answers at once, Linger.Session.Suites.Resume a start, a resume and an attach
# whose first writes are late, those whose command goes meanwhile, and that a started session's
# first save follows its start, and Linger.App.Suites.Manager that a session the chooser creates is
# saved once its shell runs.
for tie in \
  'let flush := Linger[.]Session[.]process[.]fenceFlushes [.]begin [.]record let removed ← Writers[.]call [(][.]write [.]final[)] [(]record[.]restoreFinal none[)] let placed ← Writers[.]call [(][.]write [.]record[)] do IO[.]ofExcept [(]← IO[.]wait removed[)] record[.]save flush [(][.]running none[)]' \
  'let stands : IO [(]Linger[.]Session[.]Disk[.]Kind → Linger[.]Session[.]Disk[.]Stands[)] := do let first ← standsOf removed let second ← standsOf placed return fun [|] [.]final => first [|] [.]record => second [|] [.]checkpoint [|] [.]log => [.]landed' \
  'let decided : IO [(]Option Bool[)] := do return Linger[.]Session[.]process[.]fenceDecides [.]begin [(]← stands[)]' \
  'unless ← within 1000 1 [(]return [(]← decided[)][.]isSome[)] do report firstWritesLine discard <[|] IO[.]wait placed' \
  'let putBack : IO Unit := do let stood ← stands for k in Linger[.]Session[.]Disk[.]kinds do if stood k == [.]landed && Linger[.]Session[.]process[.]putsBack [.]begin false k then try match k with [|] [.]final => record[.]restoreFinal previousFinal [|] [.]record => record[.]restore previous' \
  'unless [(]← decided[)] == some true do let why := match ← IO[.]wait placed with [|] [.]error err => toString err [|] [.]ok [(][)] => "[^"]*" tell [(][.]failed Linger[.]Session[.]process[.]unsaved[.]code[.]toUInt8 [(]didNot resumes why[)][.]toUTF8[.]toList[)] if start[.]isNone then report s!"linger: [{]didNot resumes why[}]" return' \
  'let started ← IO[.]mkRef false .* try unless [(]← decided[)] == some true do .* unless Linger[.]Session[.]process[.]runs [(]← [(]start[.]getD asks[)][.]take[)] do return .* unless Linger[.]Session[.]process[.]begins restore[.]isSome do .* let [(]listenFd, daemonLock, keysPath, keysFd, notifyPath, notifyFd[)] ← listenThen sockPath fun _ => do .* trySpawnPty .* started[.]set true tell [.]started' \
  'unless Linger[.]Session[.]process[.]begins restore[.]isSome do let why := "no save holds it" tell [(][.]failed Linger[.]Session[.]process[.]unsaved[.]code[.]toUInt8 [(]didNot resumes why[)][.]toUTF8[.]toList[)] if start[.]isNone then report s!"linger: [{]didNot resumes why[}]" return let [(]listenFd, daemonLock, keysPath, keysFd, notifyPath, notifyFd[)] ← listenThen sockPath fun _ => do' \
  'let [.]ok [(]pid, ptyFd[)] := spawned [|] return started[.]set true tell [.]started let w : Linger[.]Session[.]Handoff[.]World := [{] listenFd := listenFd[.]toNat, ptyFd := ptyFd[.]toNat, childPid := pid[.]toNat, signals := [(]0, 0[)], locks := [(]locks [+][+] daemonLock[.]toList[)][.]map [(]·[.]toNat[)], conns := [[][]], ptyIn := [[][]], login := argv[.]isEmpty, asker := 0 [}] holdSession M id restore[.]isSome [(]M[.]boot vt0 fields [(]metadata [(]toString pid[)][)][)] w [{] pid [}] signals keysFd notifyFd finally' \
  'let isOwn ← IO[.]mkRef start[.]own let save [(]st : M[.]State[)] [(]wall : Nat[)] : IO Unit := do saver [(]![(]← isOwn[.]get[)][)] st wall isOwn[.]set true let drop : IO Unit := do if ← isOwn[.]get then dropCkpt isOwn[.]set false' \
  'signalWrite := signals[.]map [(]·[.]2[)], saveCkpt := save, dropCkpt := drop, saveRecord := record[.]save true,'; do
  flat_has "$daemon_code" "$tie" \
    || fail "a start waits for a flush or a save, begins before its first writes landed or by a clock, takes its request's ticket before they did, replaces or removes a checkpoint that is not its session's, or its daemon says it runs before it does: $tie"
done
# A new session's first checkpoint is placed by a link, which the file system refuses where a file
# is there (`start_keeps_saved`): `Resume.saver`'s first save creates it through
# `Os.Shell.createFile`, which links a flushed temporary sibling at the path, the one every save of
# the checkpoint writes, finds `false` where a file is and leaves it as it was, and a daemon saves a
# new session through it alone until one such save landed (`isOwn`), its worker, whichever way the
# session began, given that saver whole, which it tells whether a save is its session's first.
flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Resume.lean)" 'let bytes := Linger[.]Session[.]store[.]save ck unless first do Os[.]Shell[.]replaceFile Linger[.]Os[.]Env[.]fileMode path bytes return match Linger[.]Session[.]process[.]firstSave with [|] [.]link => unless ← Os[.]Shell[.]createFile Linger[.]Os[.]Env[.]fileMode path bytes [(]sibling := some [(]path [+][+] "[.]tmp"[)][)] do throw' \
  && flat_has "$os_shell_code" 'match ← [(]IO[.]FS[.]hardLink tmp path[)][.]toBaseIO with [|] [.]ok [(][)] => pure true [|] [.]error [(][.]alreadyExists [.][.][)] => pure false [|] [.]error error => throw error' \
  && [ "$(code_count '(^|[^[:alnum:]_.])saver([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 2 ] \
  && [ "$(code_count 'Daemon[.]work Session[.]impl id chan held [(]← Resume[.]saver Session[.]impl id[)] [(]Resume[.]dropCkpt id[)]$' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count 'Resume[.]saver' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  || fail "a new session's first checkpoint is placed other than by a link that never replaces a file there (start_keeps_saved)"
[ "$(code_count 'process[.]begins' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  && [ "$(code_count 'tell [.]started' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  || fail "a session's program starts other than as the process's begins decides, or a daemon says it runs elsewhere"
# The daemon writes its report whole, to a temporary sibling it renames onto the report
# (`writeReport`), and before it ends; the command looks for it as soon as it is there
# (`awaitReport`), so it never reads half of one, and an attach looks first for a daemon that
# listens on the name's socket (`listens`), which it then meets. Each look asks first whether the daemon lives, so that the look
# after its end sees all that came before it, and then the command takes the ticket, which a daemon
# that ended before its commit point left; an attach that reaches another daemon once its own has
# ended takes its own's ticket and removes its report, and one that reads its own's report once that
# daemon has ended takes another daemon that listens, as its next look would. A command whose daemon
# took the ticket waits on while it lives at most `takenWaitMs` more, and then says that it cannot
# tell whether the program started (`said` is `none`). An attach waits so for the daemon it began,
# within `socketWaitCapMs` (`connectUpsert`), and takes that daemon's ticket however it ends
# (`cmdAttach`). The command holds the request's wait lock from before it makes the ticket
# (`holdWait`) until its wait ends, when it lets it go and removes a report that the program
# started, which nothing reads then (`endWait`); a daemon that reported that, and one that ends,
# removes its report and the lock's file while no command holds the lock (`settle`), so that a
# report its command no longer waits for, as one written once the command gave up or died, does
# not outlive it. One unlink of a report that the daemon started nothing decides who tells how the
# request ended: the command takes it as it reads it, a report it finds gone at its look, its read
# or its unlink being none, so that it tells none it read and did not remove, and any other failure
# throwing (`takeReport`), and the daemon, once the lock went, for at most as long as the command
# waits, takes it back, unless the command took it first (`reportTaken`); the process then says what
# the daemon keeps (`told_once`, `Process.keeps`): of a request the command told, nothing, its ID
# dropped, which the command waits for once its wait ended (`awaitDaemonEnd`), as the command drops
# the ID of a daemon that ended first or without a word, once it put back what that daemon left of a
# session that never ran (`putBackUnsaved`), and of one nothing told, its ending, as its end record,
# its log and its name tell it (`keepEnding`). At its commit point the daemon takes the ticket for
# the command when no command holds the wait lock, which the kernel let go as the command went,
# stopped or killed, so that nothing starts for nobody; a look that fails reads as a command that
# waits (`daemonRequest`). Of a daemon that ended,
# or did not answer, without saying why, the command says the last line of its log, read while it
# holds the wait lock, at most `logLineCap` bytes (`Os.Tail`), each control a visible mark, since
# nothing keeps that log (`endingOf`). A takeover's command holds the wait lock of its report so,
# from before it begins the daemon that takes the session over until it reads no more of the
# report, and then removes the report, which only it reads (`takeOver`), and that daemon settles
# the report after each mark it tells and as it ends (`serveTakeover`, `tellAt`).
for tie in \
  'private def writeReport [(]path : String[)] [(]report : Linger[.]Session[.]Start[.]Report[)] : IO Unit := do Os[.]Shell[.]writeFile Linger[.]Os[.]Env[.]fileMode s!"[{]path[}][.]tmp" [(]ByteArray[.]mk report[.]encode[.]toArray[)] IO[.]FS[.]rename s!"[{]path[}][.]tmp" path' \
  'private def takeTicket [(]report : String[)] : IO Bool := do try IO[.]FS[.]removeFile [(]ticketPath report[)] return true catch _ => return false' \
  'let takeOnce : IO Bool := do if let some held← took[.]get then return held let held ← takeTicket report took[.]set [(]some held[)] return held' \
  'let take : IO Bool := do if [(]← took[.]get[)][.]isNone && [(]← takeOnce[)] then let waits ← try Os[.]Shell[.]lockHeld [(]waitPath report[)] catch _ => pure true if waits then committed[.]set true else took[.]set [(]some false[)] takeOnce let tell [(]r : Linger[.]Session[.]Start[.]Report[)] : IO Unit := do if ← takeOnce then writeReport report r if r matches [.]started then settle report else wrote[.]set [(]some r[)]' \
  'let finish [(]logged : Bool[)] : IO Unit := do let taken ← match ← took[.]get, ← wrote[.]get with [|] some false, _ => pure [(]some true[)] [|] some true, some _ => some <[$]> reportTaken report capMs [|] _, _ => pure none if let some taken := taken then if Linger[.]Session[.]process[.]keeps taken then if let some r← wrote[.]get then keepEnding id r [(]← committed[.]get[)] logged else Names[.]dropOwn id settle report return [{] req := [{] take, tell [}], finish [}]' \
  'private def reportTaken [(]report : String[)] [(]capMs : Nat[)] : IO Bool := do let deadline := [(]← monotonicMs[)] [+] capMs [+] takenWaitMs let waits : IO Bool := do try Os[.]Shell[.]lockHeld [(]waitPath report[)] catch _ => pure false while ← waits do unless ← nap deadline 10 do break match ← [(]IO[.]FS[.]removeFile report[)][.]toBaseIO with [|] [.]ok [(][)] => return false [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return true [|] [.]error _ => return false' \
  'private def takeReport [(]path : String[)] : IO [(]Option [(]Option Linger[.]Session[.]Start[.]Report[)][)] := do match ← [(]System[.]FilePath[.]metadata path[)][.]toBaseIO with [|] [.]ok _ => pure [(][)] [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return none [|] [.]error err => throw err match ← [(]IO[.]FS[.]readBinFile path[)][.]toBaseIO with [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return none [|] [.]error err => throw err [|] [.]ok bytes => match ← [(]IO[.]FS[.]removeFile path[)][.]toBaseIO with [|] [.]ok [(][)] => return some [(]Linger[.]Session[.]Start[.]Report[.]decode bytes[.]toList[)] [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return none [|] [.]error err => throw err' \
  'IO [(]UInt32 × UInt32[)] := do let wait ← holdWait report try Names[.]recheck s Os[.]Shell[.]writeFile Linger[.]Os[.]Env[.]fileMode [(]ticketPath report[)] ByteArray[.]empty [(]fresh := true[)] catch err => endWait report wait throw err try return [(]← beginDaemon env log args, wait[)] catch err => discard <[|] takeTicket report endWait report wait Names[.]dropOwn s[.]id throw err' \
  'private def holdWait [(]report : String[)] : IO UInt32 := do let fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode [(]waitPath report[)] if fd < 0 then throw' \
  'private def endWait [(]report : String[)] [(]fd : UInt32[)] : IO Unit := do try Os[.]Shell[.]unlinkHeld fd [(]waitPath report[)] catch _ => pure [(][)] close fd try if Linger[.]Session[.]Start[.]Report[.]decode [(]← IO[.]FS[.]readBinFile report[)][.]toList matches some [.]started then IO[.]FS[.]removeFile report catch _ => pure [(][)]' \
  'private def settle [(]report : String[)] : IO Unit := do try unless ← Os[.]Shell[.]lockHeld [(]waitPath report[)] do try IO[.]FS[.]removeFile report catch _ => pure [(][)] if ← System[.]FilePath[.]pathExists [(]waitPath report[)] then let fd ← Os[.]Shell[.]flock Linger[.]Os[.]Env[.]fileMode [(]waitPath report[)] if fd ≥ 0 then let held := fd[.]toUInt64[.]toUInt32 try Os[.]Shell[.]unlinkHeld held [(]waitPath report[)] finally close held catch _ => pure [(][)]' \
  'repeat let ended := ![(]← alive pid[)] if ← answers then unless ← alive pid do discard <[|] takeTicket report try IO[.]FS[.]removeFile report catch _ => pure [(][)] return [.]answered if let some told← takeReport report then unless ← alive pid do if ← answers then return [.]answered return [.]told told if ended then return if ← takeTicket report then [.]took false else [.]silent if bounded then unless ← nap deadline 10 do if ← takeTicket report then return [.]took true bounded := false else unless ← nap [(]deadline [+] takenWaitMs[)] 10 do return [.]untold return [.]silent' \
  'match ← awaitReport pid report socketWaitCapMs [(]listens s[)] with [|] [.]answered => return [.]ok [(][)]' \
  'let said := if waited matches [.]untold then none else some [(]waited matches [.]told [(]some [.]started[)][)] match Linger[.]Session[.]process[.]answer [(]waited matches [.]took _[)] said, waited with [|] [.]started, _ => return [.]done [|] [.]notStarted,' \
  'let runs := waited matches [.]told [(]some [.]started[)] [|][|] waited matches [.]told [(]some [.]running[)] let said := if waited matches [.]untold then none else some runs match Linger[.]Session[.]process[.]answer [(]waited matches [.]took _[)] said, waited with [|] [.]started, [.]told [(]some [.]started[)] => do if let [.]answered fd info← meet s[.]id [(]← env[.]waits s[.]name[)] then close fd sayMoved env s info return [.]done [|] [.]started, _ => return [.]done [|] [.]notStarted,' \
  'let [(]pid, wait[)] ← beginRequest env s report log [(][[]"__start", report, s[.]id, s[.]name, cwd, env[.]client[]] [+][+] argv[)] let [(]waited, ending[)] ← try let waited ← awaitReport pid report pure [(]waited, ← endingOf log waited[)] finally endWait report wait awaitDaemonEnd pid waited if waited matches [.]took false [|] [.]silent then putBackUnsaved s[.]id Names[.]dropOwn s[.]id startStatus env s log waited ending' \
  'let [(]pid, wait[)] ← beginRequest env s report log [[]"__resume", report, s[.]id, s[.]name, cwd, env[.]client[]] let [(]waited, ending[)] ← try let waited ← awaitReport pid report pure [(]waited, ← endingOf log waited[)] finally endWait report wait awaitDaemonEnd pid waited if waited matches [.]took false [|] [.]silent then putBackUnsaved s[.]id Names[.]dropOwn s[.]id resumeStatus env s log waited ending' \
  'let ends := match waited with [|] [.]told [(]some [.]started[)] => false [|] [.]told _ => true [|] _ => false if ends then let deadline := [(]← monotonicMs[)] [+] takenWaitMs while ← alive pid do unless ← nap deadline 10 do return' \
  'private def endingOf [(]log : String[)] [(]waited : Waited[)] : IO String := do unless waited matches [.]took _ [|] [.]silent do return "" match ← lastLogLine log with [|] some line => return s!"its log ends: [{]line[}]" [|] none => return "its log says nothing"' \
  'unless [(]← System[.]FilePath[.]metadata log[)][.]type == [.]file do return none let tail := [(][{][}] : Os[.]Tail[)][.]add logLineCap [(]← IO[.]FS[.]readBinFile log[)] let lines := [(]String[.]fromUTF8Lossy [(]tail[.]lines logLineCap[)][)][.]splitOn'; do
  flat_has "$cli_code" "$tie" \
    || fail "start, resume or an attach answered without its request's ticket, or read half a report: $tie"
done
# A daemon killed once its first writes landed, before it said that its program runs, ends without a
# word, whether or not it took its request's ticket, and leaves the end record those writes placed,
# which says that a session runs that, as far as its command heard, never ran. The command that
# began it, start's, resume's or an attach's, puts it back as the daemon would have, once that
# daemon ended so (`Waited.took`, `Waited.silent`), and before it looks at the name again or drops
# the ID: holding the ID's locks, taken at one attempt, whose failure leaves every file as it is, a
# record that decodes as running goes where no checkpoint holds the session (`putBackUnsaved`).
# Linger.Session.Suites.Resume kills a start's and an attach's daemon so.
flat_has "$cli_code" 'private def putBackUnsaved [(]id : String[)] : IO Unit := do try Paths[.]withSessionLock id do if [(]← [(]System[.]FilePath[.]metadata [(]← Paths[.]ckptPath id[)][)][.]toBaseIO[)] matches [.]error [(][.]noFileOrDirectory [.][.][)] then if [(]← Record[.]load id[)][.]bind Linger[.]Session[.]Record[.]decode matches some [(][.]running _[)] then Record[.]restore id none catch _ => pure [(][)]' \
  && [ "$(code_count 'putBackUnsaved s[.]id' Linger/App/WorldCode/Api.lean)" -eq 3 ] \
  && [ "$(code_count 'putBackUnsaved' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 4 ] \
  || fail "a command puts back what a daemon that ended without a word left other than holding the ID's locks, of a running record where no checkpoint holds the session, or other than once start's, resume's or an attach's daemon so ended"
[ "$(code_count 'takeTicket report' Linger/App/WorldCode/Api.lean)" -eq 6 ] \
  || fail "only the daemon's take-once, a failed begin, the command's wait and an attach's end take a request's ticket"
[ "$(code_count 'Linger[.]Session[.]process[.]keeps' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  || fail "a daemon keeps or drops what a request that started nothing left other than as the process's keeps decides once who told how it ended is decided (told_once)"
[ "$(code_count 'endWait report wait' Linger/App/WorldCode/Api.lean)" -eq 7 ] \
  && [ "$(code_count 'holdWait report' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  && [ "$(code_count 'settle report' Linger/App/WorldCode/Api.lean)" -eq 4 ] \
  || fail "a request's or a takeover's wait lock is taken other than as the request's ticket is made or the takeover's daemon begins, or let go other than as a failed begin and the waits of start, resume, an attach and a takeover end, or a daemon settles its report other than once it reported that its program started, once its request's end is decided, and as a takeover's tells a mark and ends"
takeover_told="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Takeover.lean)"
flat_has "$cli_code" 'let wait ← try holdWait report catch err => unable s!"its daemon could not begin: [{]err[}]" return ← stranded env s fields [.]older false pin let taker ← try beginDaemon env log [[]"__take-over", report, s[.]id, toString d[.]pid[]] catch err => endWait report wait unable' \
  && flat_has "$cli_code" 'finally if let some t := takerFd then t[.]close endWait report wait' \
  && flat_has "$cli_code" 'discard <[|] [(]IO[.]FS[.]removeFile report[)][.]toBaseIO discard <[|] [(]IO[.]FS[.]removeFile s!"[{]report[}][.]tmp"[)][.]toBaseIO' \
  && flat_has "$cli_code" '[(]settle report[)] [(]recordFile id[)] finally settle report' \
  && flat_has "$takeover_told" 'pure false settle return wrote' \
  && flat_has "$takeover_told" 'let tell := tellAt report told settle' \
  || fail "a takeover's command holds its report's wait lock other than from before it begins the takeover's daemon until its wait ends, or that daemon tells a mark, or ends, without settling its report"
# The daemon an attach begins reports why it started nothing where the attach named, once `serve`
# has returned or thrown, having let go of the name, its socket, its notify socket and its locks,
# holding the request's ticket (`daemonRequest`), and reports no session it started, which the
# attach finds listening, nor one whose daemon its claim gave up on, live or ended
# (`Daemon.Request.heard`), whose ticket it takes so that none is left (`serveDaemon`). A failure
# before a report is told as what that claim heard and nothing else, so that no daemon whose
# connection was lost or silent is taken for a live one: `start`'s and `resume`'s daemon tells
# `running` for a live one and `Daemon.endingLine` for an ended one, and else linger's own failure.
# The daemons of `start`, `resume` and an attach write a failure they throw to their log, once,
# before they report it, so that the log says why when the command answers, and then answer
# `notDone` (`serveRequest`);
# Linger.Session.Suites.Agent reads an attach's log once it answered.
for tie in \
  'let tells [(]r : Linger[.]Session[.]Start[.]Report[)] : IO Unit := do told[.]set true unless r matches [.]started do held[.]set [(]some r[)]' \
  'unless ← told[.]get do match ← heard[.]get with [|] some [.]live [|] some [.]ended => discard <[|] req[.]take [|] _ => let verb := if ← resumes[.]get then "resume" else "start" tells [(][.]failed [(]Linger[.]App[.]cli[.]code [.]failed[)][.]toUInt8 s!"session .[{]name[}]. did not [{]verb[}]: [{]err[}]"[.]toUTF8[.]toList[)] Daemon[.]report s!"linger: [{]err[}]" return [.]notDone finally if let some r[[:space:]]*← held[.]get then req[.]tell r asked[.]finish true' \
  'unless ← told[.]get do match ← heard[.]get with [|] some [.]live => tell [.]running [|] some [.]ended => tell [(][.]failed [(]Linger[.]App[.]cli[.]code [.]notDone[)][.]toUInt8 [(]Daemon[.]endingLine name[)][.]toUTF8[.]toList[)] [|] _ => tell [(][.]failed [(]Linger[.]App[.]cli[.]code [.]failed[)][.]toUInt8 s!"session .[{]name[}]. did not [{]verb[}]: [{]err[}]"[.]toUTF8[.]toList[)] Daemon[.]report s!"linger: [{]err[}]" logged[.]set true return [.]notDone finally if let some r[[:space:]]*← held[.]get then req[.]tell r asked[.]finish [(]← logged[.]get[)]' \
  'serve [{] req with tell, heard := [(]heard[.]set <[|] some ·[)] [}]' \
  '[(]asks := [{] req with tell := tells, heard := [(]heard[.]set <[|] some ·[)] [}][)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "a daemon reports other than once it let go of the name and logged why, or an attach's reports a session it started or one another daemon answers for, or leaves its ticket: $tie"
done
[ "$(code_count 'Daemon[.]report s!"linger: [{]err[}]"' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  || fail "a daemon of a command's request logs a failure it throws other than once, before it reports"
# A command hands the daemon it begins its environment, `start`'s, `resume`'s and an attach's alike,
# each entry as its exec gave it (`Os.Shell.environ`), as the first word, `__handed`, says to it,
# and the daemon then reads that environment as its command's (`Daemon.handedEnvironment`), wait
# by wait as the process steps, within `handedCap` bytes and `handedWaitMs` a wait (`bounded`,
# `patient`), and its own only when begun otherwise, as the suites begin some: what its program
# reads rests on it (`environment_exact`, `handed_fits`), and the agent suite checks it and a
# command stopped mid-handoff. Each of the three routes answers as its daemon does.
for tie in \
  'spawnDetached Linger[.]Os[.]Env[.]fileMode env[.]exe [(]"__handed" :: [(]← Paths[.]childArgs[)] [+][+] args[)][.]toArray log [(]some [(]Linger[.]Session[.]process[.]handEnvironment [(][(]← environ[)][.]toList[.]map [(]·[.]data[.]toList[)][)][)][)]' \
  'beginRequest env s report [(]← Paths[.]logPath s[.]id[)] [(][[]"__daemon", report, s[.]id, s[.]name, cwd, env[.]client[]] [+][+] cmd[)]' \
  '[|] "__handed" :: rest => main source server peer rest [(]some [(]← Linger[.]Session[.]Shell[.]Daemon[.]handedEnvironment[)][)]' \
  '[|] "__dirs" :: sockets :: state :: rest => Paths[.]withDirs [{] sockets, state [}] [(]main source server peer rest handed[)]' \
  '[|] "__daemon" :: report :: id :: name :: cwd :: client :: cmd => daemonEntry [(]Linger[.]App[.]Api[.]serveDaemon report id name cwd client cmd handed[)] [|] "__start" :: report :: id :: name :: cwd :: client :: argv => daemonEntry [(]Linger[.]App[.]Api[.]serveStart report id name cwd client argv handed[)] [|] [[]"__resume", report, id, name, cwd, client[]] => daemonEntry [(]Linger[.]App[.]Api[.]serveResume report id name cwd client handed[)] [|] [[]"__upgraded", id, path, _[]] =>'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command begins a daemon without handing it its environment, or a daemon reads it unasked or drops it: $tie"
done
flat_has "$daemon_code" 'def handedEnvironment : IO [(]List [(]List UInt8[)][)] := do let mut held := ByteArray[.]empty let mut whole := none repeat match Linger[.]Session[.]process[.]handedStep held [(]← awaitHanded Linger[.]Session[.]process[.]handedWaitMs[)] with [|] [.]holds bytes => held := bytes [|] [.]ends bytes => whole := some bytes break [|] [.]refuses => break close 3 match whole[.]bind Linger[.]Session[.]process[.]takeEnvironment with' \
  && [ "$(code_count '(^|[^[:alnum:]_.])awaitHanded([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  || fail "a daemon reads the environment handed to it other than wait by wait as the process's handedStep steps, each wait its handedWaitMs, and as its takeEnvironment reads (bounded, patient)"
[ "$(code_count 'spawnDetached' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count 'handedEnvironment' 'Linger/*.lean')" -eq 2 ] \
  && [ "$(code_count '[(]handed := handed[)]' Linger/App/WorldCode/Api.lean)" -eq 3 ] \
  || fail "a daemon begins other than through beginDaemon, reads descriptor 3 other than as __handed says, or serves without what it was handed"
# The runtime calls each part of the session's process through the bundle the headlines state,
# `Linger.Session.process`, as the ties above pin, and none by the name the bundle is built of: the
# `Offloop.ask` the daemon defines is its own, which runs on a thread the write the process's `ask`
# lets start.
! code_grep '(^|[^[:alnum:]_.])((Linger[.])?Session[.](ending|listens|Offloop[.](ask|done))|((Linger[.])?Session[.])?(drainTimeoutMs|claimWaitMs|probeMs|replyMs|handedWaitMs|pollTimeout|refreshMs|refreshDue|Start[.](plan|result|programOf|proceeds|begins|answer|programEnv|handedStep|reset|failureStatus|metadata|started)|Handoff[.]kept|Upgrade[.](takes|proceeds)|Disk[.](lateMs|stillMs|decides|bars|putsBack|flushes|waitsFor|undoes)))([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a part of the session's process by its name: call it through Linger.Session.process, the process the headlines state"
# The program names the spec's handoff of an environment, what a binary's probes print and how a
# daemon reads it, and the bounds of both reads, only in the bundle, which `runs_what_was_asked`,
# `upgrade_continues` and `bounded` hold to the spec's: a command hands its environment, a daemon
# reads it and a probe's answer, and a binary prints its answers, only as the process does.
[ -z "$(code_grep '(^|[^[:alnum:]_.])(handEnvironment|takeEnvironment|handedCap|handedHeader|formatsText|answerText|readFormats|takesLine|readTakes|answerCap)([^[:alnum:]_]|$)|(Start|Upgrade)[.](handEnvironment|takeEnvironment|handedCap|handedHeader|formatsText|answerText|readFormats|takesLine|readTakes|answerCap|room|gather)([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/Session/CoreCode/Process.lean')" ] \
  || fail "the program hands or reads an environment, prints or reads a probe's answer, or bounds either read outside Linger.Session.process, whose parts runs_what_was_asked, upgrade_continues and bounded state"
# The runtime calls each part of the session machine through the bundle the headlines state,
# `Linger.Session.impl`, which the Lean API hands the daemon and its checkpoint hooks, as the ties
# above and below pin, and none by the name the bundle is built of: not by its qualified name, not
# bare in the session's shells, whose namespace reaches the free ones, and not on a state, `st`, as
# a field or method of `State`, the metadata's own field among them.
{ ! code_grep '(^|[^[:alnum:]_])((Linger[.])?Session[.](step|snapshot|infoText|infoFields|outcomeFields|endingFields|bootVt)|State[.](boot|client[?]|terminal|roster|peers|fieldList|metadata|scanner|seen|owned|nextTick)|Handoff[.](load|save|encode|decode))([^[:alnum:]_?]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  && ! code_grep '(^|[(,[]|:=|::|[+][+]|<[|]|[|]>|←|=>|(^|[[:space:]])(then|else|do|return|pure))[[:space:]]*(step|snapshot|infoText|infoFields|outcomeFields|endingFields|bootVt)[[:space:]]+[[:alnum:]_(.]' 'Linger/Session/WorldCode/*' \
  && ! code_grep '(^|[^[:alnum:]_])st[.](client[?]|terminal|roster|peers|fieldList|metadata|metaKv|scanner|seen|owned|nextTick)([^[:alnum:]_?]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*'; } \
  || fail "a runtime shell calls a part of the session machine by its name: call it through Linger.Session.impl, the machine the headlines state"
# An offline reader holds both locks briefly, while it loads and renders, so the daemon's
# startup claim retries a held lock for the process's `claimWaitMs`, which `patient` holds to the
# hang bound, as the tie above pins, and stops at once when a daemon holds the name and says what
# it is, as one does for its life: one holds its daemon lock, which a daemon of any runtime
# directory that shares the state directory holds while it listens, and no socket here answers
# for one of another, as a second look at the lock tells, since a daemon lets it go before it stops
# listening, or one answers on the socket and one ask of its `info` tells that it is live or ended,
# read as the process reads a look (`Paths.holderAt`, `Inventory.lookFor`, `Process.heard`, and
# `onLock`, which `patient` holds to `Claim.moveOf`), which the daemon's request hears, so that its
# command says what holds the name; one that says that its session ended holds it until its program
# has ended and its last writes are over, and the claim waits for that, as it waits out one whose
# connection is lost or silent, as a hung one's is, and a reader, and once its wait passed the
# request hears what the daemon that holds the name said last. An offline read whose answer
# rests on the name's files waits for such a reader in the same way (`withSessionLockBy`, and
# `Listed.withLockBy` for a listing's stale socket and a summary's look at whether a daemon holds
# the name, whose `heldRetry` the ties above pin), until the deadline its caller gives:
# `Wait.heldNameMs` from its start, which `patient` holds to the hang bound, or the deadline its
# listing shares with the daemons it asks; and so do an attach's and a capture's looks at a held
# name (`heldWaits`). A retry is asked only after a failed attempt. Every other acquisition is
# withLock or withSessionLock, one attempt each, a look that its caller repeats or one whose
# failure leaves the name as it is, and only the claim names a retrying acquisition, so no reader
# can pass a retry by position. The Claim model reads each
# failed attempt as an unchanged step. Linger.Session.Suites.Robust holds both of a name's locks
# while resume starts the session, as an offline reader does, and checks that a claim finding
# both free logs no wait; it, the rename suite and the interop suite hold them while a listing,
# an attach, a kill, a rename, an export, a pane's resume and a pane's kill read the name, and
# Linger.Session.Suites.Identity checks that another runtime directory's commands tell a daemon of
# the first at once and wait out the first's offline reader, and that a start whose looks fall as a
# daemon lets its name go is told what is saved under the name.
flat_has "$daemon_code" 'is busy; waiting up to [{]Linger[.]Session[.]process[.]claimWaitMs[}] ms for' \
  || fail "the startup claim must say that it waits the process's claimWaitMs, the time it waits"
flat_has "$daemon_code" 'let holder : Linger[.]Session[.]Claim[.]Holder ← match ← Paths[.]holderAt sockPath daemonPath with [|] [.]daemon => match Linger[.]Session[.]process[.]heard [(]← Inventory[.]lookFor id deadline[)] with [|] none => pure [.]transient [|] some [.]nobody => last[.]set none if ← Os[.]Shell[.]lockHeld daemonPath then pure [.]daemon else pure [.]transient [|] some [.]ended => last[.]set [(]some [.]ended[)] pure [.]transient [|] some [.]live => last[.]set [(]some [.]live[)] pure [.]daemon [|] [.]transient => last[.]set none pure [.]transient match Linger[.]Session[.]names[.]onLock [(]some holder[)] [(][(]← monotonicMs[)] ≥ deadline[)] with [|] [.]wait => unless ← reported[.]get do reported[.]set true report [(]claimWaitLine name[)] nap deadline 10 [|] _ => if let some told[[:space:]]*← last[.]get then heard told return false' \
  || fail "the startup claim must stop at its deadline and when a daemon whose session is live, as one ask of its info tells, holds the name, wait for one whose session ended, and tell what the last to answer said"
retrying="$(code_grep '(^|[^[:alnum:]_])with(Session)?Lock(Retrying|Held)([^[:alnum:]_]|$)' 'Linger/*' \
  | awk -F: '$1 != "Linger/Session/WorldCode/Paths.lean" { print $1 }')"
[ "$retrying" = 'Linger/Session/WorldCode/Daemon.lean' ] \
  || fail "only the daemon's startup claim may pass its own retry to a held lock: ${retrying:-no retrying claim}"
for tie in \
  'finally if let some fd := daemonLock then close fd unbind keysPath keysFd unbind notifyPath notifyFd unbind sockPath [(]some listenFd[)] finally unless ← started[.]get do putBack[[:space:]]+/-- Take the session' \
  'finally if let some fd := daemonLock then close fd unbind keysPath keysFd unbind notifyPath notifyFd unbind sockPath [(]some listenFd[)] for fd in locks do close fd' \
  'private def unbind [(]path : String[)] [(]fd : Option UInt32[)] : IO Unit := do if let some fd := fd then close fd discard <[|] [(]IO[.]FS[.]removeFile path[)][.]toBaseIO' \
  'locks := [(]locks [+][+] daemonLock[.]toList[)][.]map [(]·[.]toNat[)]' \
  'finally close h[.]ptyFd if h[.]program[.]taken[.]isNone then discard <[|] reapNohang h[.]program[.]pid' \
  'unless rt[.]lost do rt ← release id rt for fd in ← rt[.]owned[.]modifyGet fun fds => [(]fds, [[][]][)] do close fd if rt[.]lost [&][&] !rt[.]recorded then report "[^"]*" rt ← rt[.]saveNow' \
  'rt ← finishSaves rt for ended in ← rt[.]records[.]finish "the session.s record" do' \
  'run id rt for fd in listenFd :: ptyFd :: w[.]locks[.]map UInt32[.]ofNat do close fd discard <[|] rt[.]say [.]over' \
  'let previous ← record[.]load let previousFinal ← try record[.]loadFinal catch err => report' \
  '[(]resetOf Linger[.]Session[.]process[.]reset[)] [(]some [(][(]Linger[.]Session[.]process[.]programEnv id notifyPath entries[)][.]toArray[.]map List[.]toByteArray[)][)] if let [.]error reported := spawned then let failure := failureOf reported'; do
  flat_has "$daemon_code" "$tie" \
    || fail "daemon resource cleanup escaped its ownership lifetime: $tie"
done
# Nobody is told of an end nobody asked for (`ending_protocol`): the program writes an end record
# that says how a session ended only as the session asks (`Effect.record`), so that a daemon whose
# loop ends before its session did leaves the record saying that the session runs, with a last
# checkpoint to resume, and a handoff the new image does not load leaves it as the replaced image
# wrote it; Linger.Session.Suites.Upgrade reads a session whose handoff did not load as resumable.
[ -z "$(code_grep '[.]save [(][.]ended' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' \
    ':!Linger/*/Tests/*' ':!Linger/*/WorldCode/Checks.lean')" ] \
  || fail "the program writes an end record that says how a session ended other than as its session asks"
# A program that ends by itself leaves the name its final screen (`step_final_screen`): the daemon
# performs `.finalScreen` by keeping the state the step left, which the driver passes it, not
# `rt.st`, which the driver sets only once every effect of the step is performed, and asks its save
# as the release begins, once (`Rt.askDue`), after the ending was told and its connections drained,
# so that a telling waits for no write whichever thread makes the call, the loop itself where the
# disk's writer could not start (`loop_off_disk`); a kill that discards the screen leaves none due,
# in a worker that follows as well, which its round's `discards` tells (`Hold.Round`), and a loop
# whose holder ended before its release asks it as it ends. That save is flushed as the session's
# process says of one the release waits for (`flushes_follow`), which, with the begin fence's
# record, are the program's two readings of `Process.fenceFlushes`. The robust suite checks that an
# ending is told while the disk holds up its final screen and while a save holds the disk's writer,
# the table suite that a table ends as soon with that screen as its last frame, and the delivery
# suite that the round of an ending asks no save of it before it notifies, in a daemon that makes
# each call itself, and that the release asks one, flushed. Every session's worker, however its
# daemon began, keeps the command's final screen, and can remove it (`dropFinal`). The attach suite
# captures sessions as their programs end and after a kill. A daemon gives its name up only once its
# program has ended and its last writes are over, however long either takes, and drained the
# connections of those it told: its release (`release`) serves the ended session in rounds of the
# loop's own (`endedRound`) until then, and the session's process alone says when the fence decided
# (`Process.fenceDecides`, `last_write_decides`). It ends sooner only when its holder does, which
# keeps the name no more. A program outlives its session only when a signal to the daemon ended it:
# the resume suite checks that it keeps its name until it ended.
flat_has "$daemon_code" '[|] [.]finalScreen => do return [(][{] rt with finalDue := some st [}], [(][)][)]' \
  && flat_has "$daemon_code" 'def Rt[.]askDue [(]rt : Rt M[)] : IO [(]Rt M[)] := do let some st := rt[.]finalDue [|] return rt let finals ← rt[.]finals[.]ask [(][.]write [.]final[)] [(]rt[.]finalWrite [(]Linger[.]Session[.]process[.]fenceFlushes [.]release [.]final[)] st[)] return [{] rt with finals, finalDue := none [}]' \
  && flat_has "$daemon_code" 'let written [(]rt : Rt M[)] : Bool := [(]Linger[.]Session[.]process[.]fenceDecides [.]release rt[.]stands[)][.]isSome let over [(]rt : Rt M[)] : Bool := rt[.]lost [|][|] rt[.]ended [&][&] written rt let mut rt ← [(]← drain rt[)][.]askDue let lateAt := [(]← monotonicMs[)] [+] Linger[.]Session[.]process[.]lateMs let mut told := false while !over rt do while !over rt do let now ← monotonicMs if !told [&][&] now ≥ lateAt then reportNamed id "[^"]*" [(]heldLine !rt[.]ended[)] told := true let limit := if written rt then if told then none else some [(]lateAt - now[)] else some [(]if told then saveCheckMs else releaseCheckMs[)] rt ← endedRound limit rt rt ← drain rt return rt' \
  && flat_has "$daemon_code" 'rt ← rt[.]askDue for ended in ← rt[.]finals[.]finish "the session.s final screen" do' \
  && flat_has "$daemon_code" '[|] [.]dropFinalScreen => do let finals ← rt[.]finals[.]ask [(][.]write [.]final[)] rt[.]dropFinalWrite return [(][{] rt with finals, finalDue := none, round := [{] rt[.]round with discards := true [}] [}], [(][)][)]' \
  && [ "$(code_count '(^|[^[:alnum:]_])askDue([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 3 ] \
  && [ "$(code_count '(^|[^[:alnum:]_])finalDue([^[:alnum:]_]|$)' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 5 ] \
  && flat_has "$daemon_code" 'private def Rt[.]finalWrite [(]rt : Rt M[)] [(]flush : Bool[)] [(]st : M[.]State[)] : IO Unit := do try rt[.]saveFinal flush st catch err =>' \
  && [ "$(code_count '(^|[^[:alnum:]_])fenceFlushes([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])rt[.]finals[.]ask([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 2 ] \
  || fail "the daemon no longer keeps the stepped state as the final screen when the step asks, and saves it, flushed, as the release begins, after the ending was told (loop_off_disk, flushes_follow)"
[ "$(code_count 'saveFinal := record[.]saveFinal' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count 'dropFinal := record[.]restoreFinal none' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  || fail "a daemon serves without the final screen of its record file"
flat_has "$daemon_code" 'unless rt[.]lost do rt ← release id rt' \
  && [ "$(code_count '(^|[^[:alnum:]_.])release id ' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  || fail "the daemon gives its name up other than once its last writes are over, as its release does (last_write_decides)"
# A live session has left no final screen, so a daemon that takes over an upgraded session removes
# one under its ID, which an older linger that began the session left.
flat_has "$daemon_code" 'try record[.]restoreFinal none catch err => report s!"linger: removing an earlier session.s final screen failed: [{]err[}]" let listenFd := UInt32[.]ofNat w[.]listenFd' \
  || fail "a daemon that takes over an upgraded session keeps an earlier session's final screen"
tie='private def recordFile [(]name : String[)] : Daemon[.]RecordFile Session[.]impl := [{] load := Record[.]load name, save := Record[.]save name, restore := Record[.]restore name, loadFinal := Resume[.]readFinal name, saveFinal := Resume[.]saveFinal Session[.]impl name, restoreFinal := Resume[.]restoreFinal name [}]'
flat_has "$cli_code" "$tie" \
  || fail "a daemon's record file does not keep the name's final screen: $tie"
# The daemon and its checkpoint hooks run the session machine they are handed, through its fields
# alone, as the ties above pin, and the Lean API, the one program module that begins a daemon,
# adopts an upgraded image, takes a session over, runs a session's worker or makes the hooks and the
# record file, hands each linger's, `Linger.Session.impl`, the machine the headlines state; the
# daemon that takes a session over serves it with the machine and the record file it is handed
# (`Takeover.run`), the one other mention. Each part is `name:mentions:handed`.
takeover_flat="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Takeover.lean)"
for part in 'Daemon[.](serve|adopt|work|RecordFile):7:6' 'Resume[.](saver|saveFinal):2:2' \
    'Takeover[.]run:1:1'; do
  re="${part%%:*}" counts="${part#*:}"
  [ "$(code_count "(^|[^[:alnum:]_])$re([^[:alnum:]_]|\$)" 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq "${counts%%:*}" ] \
    && [ "$(code_count "(^|[^[:alnum:]_])$re Session[.]impl " 'Linger/App/WorldCode/Api.lean')" -eq "${counts#*:}" ] \
    || fail "a daemon or a checkpoint hook runs a session machine other than Linger.Session.impl, the machine the headlines state: $re"
done
for tie in \
  '[(]settle : IO Unit[)] [(]record : Daemon[.]RecordFile M[)] : IO Unit := do' \
  'Daemon[.]serveTaken M id [{] listenFd, ptyFd, program, locks := h[.]locks, daemonLock, sockPath, keysPath [}] vt0 saved metadata'; do
  flat_has "$takeover_flat" "$tie" \
    || fail "the daemon that takes a session over serves a machine or a record file other than the ones it is handed: $tie"
done
# A kill of a saved session discards its final screen with its checkpoint, so a capture then
# finds no session.
# What a program that ended by itself as a kill came left is discarded once the name is free, so
# what a kill leaves does not depend on which came first; and a rename that takes a name an ended
# session had replaces that session as the names directory says (`Names.replace`), removing every
# file of it, its final screen as a start does, whether or not it placed the name
# (`Names.sweepReplaced`). The attach suite kills a session whose daemon took the kill as its
# program ended, and renames sessions over ended ones' names.
for tie in \
  'private def dropSaved [(]name : String[)] : IO Bool := do let final ← Resume[.]dropFinal name if ← Paths[.]thereAt [(]← Paths[.]ckptPath name[)] then Resume[.]dropCkpt name return true return final' \
  'discard <[|] discardSaved s[.]id return found' \
  'Names[.]replace new free [(]table[.]lookup new[)][.]isSome place [|] none => place unless placed do'; do
  flat_has "$cli_code" "$tie" \
    || fail "a kill no longer discards the name's final screen, or a rename the session it replaced: $tie"
done
# A name's end record and a session's checkpoint, a daemon's or an imported one, are replaced
# whole and durably (`Os.Shell.replaceFile`): a temporary sibling made private, written and
# flushed, renamed over the file, and the directory flushed, the protocol the world claims
# `Record.Kept` (`formats_round_trip`, `answers_true`) and `Disk.Durable`
# (`crash_costs_last_save`) take the file system to honor. The agent suite reads records after their sessions end, the resume suite reads both
# after a daemon killed while it saves, and the interop suite reads an imported checkpoint. No
# answer waits for a flush (`flushes_follow`, `one_owner`): the record a start places before its
# program runs, and what a start that started nothing puts back, its record and the name's earlier
# final screen, are replaced whole and flush nothing (`Os.Shell.placeFile`), and the daemon's loop
# then writes the record durably, before its first round, as every writer of a record does that
# holds a name no start is beginning; and the final screen an ending leaves is flushed where its
# fence says so, as giving the name up does (`Resume.saveFinal`).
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
  && flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Resume.lean)" 'def restoreFinal [(]name : String[)] : Option ByteArray → IO Unit [|] some bytes => do Os[.]Shell[.]placeFile Linger[.]Os[.]Env[.]fileMode [(]← Paths[.]finalPath name[)] bytes [|] none => discard <[|] dropFinal name' \
  || fail "a file is replaced without a flush other than a start's record, what a start that started nothing puts back and a final screen whose fence flushes none"
# A command reads what a name no daemon answers for keeps as `kept_alike` states it, through the
# client's `kept`: its end record, read holding the name when the record needs it, and whether its
# checkpoint and its final screen are there, and the latest tmux-resurrect save only when it keeps
# none of them, as only then `kept` reads it (`Kept.of_pane`); `wait` and `ls NAME` hear what it
# keeps as `kept` answers it, and a kill discards what the client's `discard` says, holding the
# name, its files before its end record. The program names the parts only through the bundle.
for tie in \
  'private def keptOf [(]env : Env[)] [(]s : Names[.]Ref[)] [(]record : Option [(]List UInt8[)][)] : IO Linger[.]App[.]Kept := do let checkpoint ← Paths[.]thereAt [(]← Paths[.]ckptPath s[.]id[)] let final ← Paths[.]thereAt [(]← Paths[.]finalPath s[.]id[)] match Linger[.]App[.]client[.]kept record checkpoint final false with [|] [.]nothing false => return Linger[.]App[.]client[.]kept record checkpoint final [(]← env[.]source[.]row s[.]name[)][.]isSome [|] kept => return kept' \
  'let record ← Record[.]load s[.]id if [(]Linger[.]Session[.]Record[.]settled record[)][.]isSome then return [.]kept [(]← keptOf env s record[)]' \
  'let read : IO [(]Except IO[.]Error Linger[.]App[.]Kept[)] := [(]Record[.]load s[.]id >>= keptOf env s[)][.]toBaseIO' \
  'return [.]kept [(]← IO[.]ofExcept loaded[)]' \
  '[|] [.]kept kept => return [(][.]recorded kept[.]answer, [(]keptLine s[.]name kept[)][.]getD ""[)]' \
  '[|] some [(][.]kept kept[)] => return [.]ok [(][.]recorded kept[.]answer, ""[)]' \
  'private def dropKept [(]env : Env[)] [(]s : Names[.]Ref[)] : IO Kill[.]Discard := do let plan := Linger[.]App[.]client[.]discard [(]← keptOf env s [(]← Record[.]load s[.]id[)][)] match plan with [|] [.]save => discard <[|] dropSaved s[.]id Record[.]save s[.]id [(]flush := true[)] [.]dismissed [|] [.]screen => discard <[|] dropSaved s[.]id [|] [.]ending => Record[.]save s[.]id [(]flush := true[)] [.]dismissed [|] [.]pane [|] [.]nothing => pure [(][)] return plan' \
  'return ← [(]dropKept env s[)][.]toBaseIO' \
  '[|] none => match ← discardKept env s with [|] [.]ok [.]pane => if ← env[.]source[.]dismiss s[.]name [(][(]← monotonicMs[)] [+] Linger[.]App[.]client[.]heldNameMs[)] then return [.]done noSession env s[.]name [|] [.]ok [.]nothing => noSession env s[.]name [|] [.]ok plan => return plan[.]found'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command reads or discards what a name keeps otherwise than through the client's kept and discard (kept_alike): $tie"
done
! code_grep '(^|[^[:alnum:]_.])((Linger[.])?App[.])?(Kept[.]of|Kill[.]discard)([^[:alnum:]_]|$)' \
    'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' \
  || fail "the program reads or discards what a name keeps by the parts the bundle is built of: call them through Linger.App.client.kept and discard, which kept_alike states"
# A summary reads what a daemon published in its name's end record as `formats_round_trip` states
# it, through the store's `published`, and no runtime shell reads it by the decoder the store is
# built of.
inventory_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Inventory.lean)"
flat_has "$inventory_code" '[(]·[.]bind Linger[.]Session[.]store[.]published[)]' \
  || fail "a summary reads what a daemon published otherwise than through the store's published (formats_round_trip)"
# A look at a name's socket whose connect fails comes to what the process reads of the failure
# (`Process.unreached`, which `one_owner` pins to `Start.unreachedOf`): a socket whose queue of
# connections is full, as a stopped daemon's fills, is busy, which tells nothing of the session, and
# never absent.
flat_has "$inventory_code" 'def lookFor [(]id : String[)] [(]stopAt : Nat[)] : IO Linger[.]Session[.]Start[.]Look := do match ← Client[.]reach id with [|] [.]error failure => return Linger[.]Session[.]process[.]unreached failure [|] [.]ok fd => try match ← askInfo fd [(]← Client[.]Waiting[.]quietly [(]some stopAt[)][)] with [|] [.]ok fields => return [.]answered fields [|] [.]error [(]look, _[)] => return look finally close fd' \
  && flat_has "$inventory_code" '[|] [.]error failure => unless Linger[.]Session[.]process[.]again [(]Linger[.]Session[.]process[.]unreached failure[)] do return [.]gone' \
  || fail "a look at a name's socket reads a failed connect otherwise than as the process reads it (Process.unreached, one_owner)"
! code_grep '(^|[^[:alnum:]_.])((Linger[.])?Session[.])?Record[.]published([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell reads what a daemon published by Record.published: read it through Linger.Session.store, the store the headlines state"
flat_has "$os_shell_code" 'def replaceFile [(]mode : UInt32[)] [(]path : String[)] [(]bytes : ByteArray[)] : IO Unit := do let tmp := path [+][+] "[.]tmp" writeFile mode tmp bytes let _ ← fsyncPath tmp IO[.]FS[.]rename tmp path let dir := [(][(]System[.]FilePath[.]mk path[)][.]parent[.]map [(]·[.]toString[)][)][.]getD "" let _ ← fsyncPath [(]if dir[.]isEmpty then "[.]" else dir[)] [(]directory := true[)]' \
  || fail "Os.Shell.replaceFile no longer gives its temporary file its mode before a byte goes in and flushes it before its rename and the directory after it"
flat_has "$os_shell_code" 'def placeFile [(]mode : UInt32[)] [(]path : String[)] [(]bytes : ByteArray[)] : IO Unit := do let tmp := path [+][+] "[.]tmp" writeFile mode tmp bytes let written ← [(]System[.]FilePath[.]metadata tmp[)][.]toBaseIO unless written[.]toOption[.]any [(]·[.]type == [.]file[)] do discard <[|] [(]IO[.]FS[.]removeFile tmp[)][.]toBaseIO throw [(]IO[.]userError s!"[{]path[}] was not replaced: [{]tmp[}] is not a regular file"[)] IO[.]FS[.]rename tmp path +/--' \
  || fail "Os.Shell.placeFile no longer gives its temporary file its mode before a byte goes in, renames a sibling that is no regular file, or flushes, which a start waits for"
# Each writer of the os package gives what it makes exactly the mode it is passed (`user_alone`):
# a file is opened by `writeFile`'s binding, which makes it with the mode and then sets it before a
# byte goes in, and written through that one descriptor, a directory by `makeDir`'s, which makes it
# with the mode and then sets it, a lock file by a binding that does the same, and a daemon's log
# by `writeFile` where there is none and chmod(2) where there is one, before the shell that starts
# the daemon opens it under a umask that leaves no permission the mode does not give, should it
# have gone meanwhile, and takes back its own umask before the daemon's exec.
for tie in \
  'def writeFile [(]mode : UInt32[)] [(]path : String[)] [(]bytes : ByteArray[)] [(]fresh : Bool := false[)] : IO Unit := do checkCString "writeFile path" path let fd ← Boundary[.]openFile path mode fresh try writeAll fd bytes finally close fd' \
  'def makeDir [(]mode : UInt32[)] [(]path : String[)] : IO Bool := do checkCString "makeDir path" path Boundary[.]makeDir path mode' \
  'unless ← System[.]FilePath[.]isDir above do unless ← makeDir mode above do unless ← System[.]FilePath[.]isDir above do throw [(]IO[.]userError s!"makeDirs: [{]above[}] is not a directory"[)] IO[.]Prim[.]setAccessRights path mode' \
  'def createFile [(]mode : UInt32[)] [(]path : String[)] [(]bytes : ByteArray[)] [(]sibling : Option String := none[)] : IO Bool := do let unique := s!"[{]path[}][.][{]← IO[.]Process[.]getPID[}]-[{]← IO[.]rand 0 0xFFFFFFFF[}][.]new" let tmp := sibling[.]getD unique writeFile mode tmp bytes [(]fresh := sibling[.]isNone[)]' \
  'let fd ← Boundary[.]flock path mode' \
  'private def readyLog [(]mode : UInt32[)] [(]path : String[)] : IO Unit := do unless ← System[.]FilePath[.]pathExists path do try writeFile mode path ByteArray[.]empty [(]fresh := true[)] return catch err => unless ← System[.]FilePath[.]pathExists path do throw err if ← System[.]FilePath[.]isDir path then throw [(]IO[.]userError s!"spawnDetached: the log [{]path[}] is a directory"[)] IO[.]Prim[.]setAccessRights path mode' \
  'unless logPath[.]isEmpty do readyLog logMode logPath let log := if logPath[.]isEmpty then "/dev/null" else logPath let mask := String[.]ofList [(]Nat[.]toDigits 8 [(]0o777 - [(]logMode[.]toNat &&& 0o777[)][)][)]' \
  '"own=[$][(]umask[)]; umask ."[$]mask."; " [+][+] "[{] [{] umask ."[$]own."; exec ."[$]@."; [}] </dev/null >>."[$]log." 2>&1 & [}] 3<&."[$]hand."; " [+][+] "echo ."[$]!.""'; do
  flat_has "$os_shell_code" "$tie" \
    || fail "an os writer makes a file or a directory other than with exactly the mode it is passed: $tie"
done
# Only ENOENT reads as nothing there: each of the os package's reads that says what it found
# (`Os.Found`) finds `missing` only for `noFileOrDirectory`, which Lean's runtime reports for ENOENT
# alone, or, of a listing, for the shim's kind 0, which it gives ENOENT alone (`linger_list_dir`),
# and a failure in the system's words otherwise, and a session's file reads as gone only
# where a look finds it `missing` (`Paths.thereAt`), so that nothing linger does for a file that is
# gone is done for one it could not read, look at or list (`unread_refused`, `records_named`).
for tie in \
  'match ← [(]IO[.]FS[.]readBinFile path[)][.]toBaseIO with [|] [.]ok bytes => return [.]found bytes [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return [.]missing [|] [.]error error => return [.]failed [(]failedWords error[)]' \
  'match ← [(]System[.]FilePath[.]metadata path[)][.]toBaseIO with [|] [.]ok _ => return [.]found [(][)] [|] [.]error [(][.]noFileOrDirectory [.][.][)] => return [.]missing [|] [.]error error => return [.]failed [(]failedWords error[)]' \
  'match ← Boundary[.]listDir path with [|] [.]ok names => return [.]found names[.]toList [|] [.]error [(]0, _[)] => return [.]missing [|] [.]error [(]_, words[)] => return [.]failed words'; do
  flat_has "$os_shell_code" "$tie" \
    || fail "an os read finds nothing there other than where the system says ENOENT: $tie"
done
flat_has "$paths_code" 'def thereAt [(]path : String[)] : IO Bool := do return ![(][(]← Os[.]Shell[.]lookFound path[)] matches [.]missing[)]' \
  || fail "a session's file reads as gone other than where a look says ENOENT (Paths.thereAt)"
[ "$(code_count 'IO[.]FS[.]rename' 'Linger/Session/WorldCode/*')" -eq 0 ] \
  || fail "a session file is renamed into place outside Os.Shell.replaceFile, which flushes it, and Os.Shell.placeFile, a start's"
# `capture` of a saved session takes the steps of `Capture.plan` (`bounded`) in the phases
# `Capture.phases` cuts them into, each locked one inside one `withSessionLock`, which hold the
# locks where `Capture.work` reads them held: it loads and renders holding both locks and writes
# once it has let them go. It reads the checkpoint, or else the final screen a program that ended by
# itself left (`step_final_screen`), and renders what `Capture.shows` decides of what it read
# (`resume_restores`), deciding nothing itself; of a name it finds no screen of whose pane the
# latest tmux-resurrect save has, it says so, as `wait` does (`paneLine`), reading the save once it
# let the locks go. It asks a daemon that answers for the session, one whose session ended among them
# (`askLive`), before it reads the name's files. A daemon that went before it answered, or a name
# held, as an ending daemon holds it, is looked at again for `Wait.heldNameMs`, and then the capture
# could not find out, as `wait` could not; a daemon that lost the conversation is asked once more,
# if it answers `info` then, and a second loss is its answer, so no live daemon renders a reply it
# cuts for every look. The robust suite resumes a session while a capture of it waits on a pipe
# nobody reads, and the attach suite captures sessions as their programs end and a daemon that cuts
# every capture. An attach that finds no daemon reads the name's record and checkpoint holding both
# locks, or, of a fresh ID, the claim it holds, which is the ID's checkpoint lock (`Names.claim`)
# and which no other process takes while it stays.
for tie in \
  'private def runHolding [(]s : Names[.]Ref[)] [(]plan : List Linger[.]App[.]Capture[.]Step[)] [(]run : Linger[.]App[.]Capture[.]Step → IO Unit[)] : IO Unit := do for phase in Linger[.]App[.]client[.]phases plan do match phase with [|] [.]locked inside => Paths[.]withSessionLock s[.]id [(]inside[.]forM run[)] [|] [.]unlocked step => run step' \
  'try runHolding s Linger[.]App[.]client[.]capture fun step => do entered[.]set true match step with [|] [.]load => match ← Resume[.]lookCkpt s[.]id with [|] [.]missing => files[.]set [(][.]missing, ← Resume[.]lookFinal s[.]id[)] [|] saved => files[.]set [(]saved, [.]missing[)] [|] [.]render =>' \
  '[|] [.]write => match ← shown[.]get with [|] [.]session bytes => sink [(]ByteArray[.]mk bytes[.]toArray[)] found[.]set [.]done [|] [.]refusal [.]missing why => say env [(]if [(]← env[.]source[.]row s[.]name[)][.]isSome then paneLine s[.]name else why[)] found[.]set [.]missing [|] [.]refusal said why => say env why found[.]set said [|] [.]acquire [|] [.]release => pure [(][)] catch err => if ← entered[.]get then throw err return [.]held err[.]toString return [.]read [(]← found[.]get[)]' \
  'if let some answer← askLive env s m sink [(]again := out[.]set ByteArray[.]empty[)] [(]ended := true[)] then unless answer matches [.]exited _ do let found ← requestStatus env s[.]name answer if answer matches [.]lost _ then out[.]set ByteArray[.]empty return [{] found, shown := [.]bytes [(]← out[.]get[)] [}] out[.]set ByteArray[.]empty' \
  'match ← readOffline env s render sink with [|] [.]read found => return [{] found, shown := [.]bytes [(]← out[.]get[)] [}] [|] [.]held why => let now ← monotonicMs let first := heldSince[.]getD now heldSince := some first let deadline := first [+] Linger[.]App[.]client[.]heldNameMs let waits ← if deadline ≤ now then pure false else heldWaits s deadline unless waits do say env s!"[^"]*" return [{] found := [.]unknown, shown := [.]bytes ByteArray[.]empty [}]' \
  'private def heldWaits [(]s : Names[.]Ref[)] [(]deadline : Nat[)] : IO Bool := do match ← Paths[.]heldMove [(]← Paths[.]socketPath s[.]id[)] [(]← Paths[.]daemonLockPath s[.]id[)] deadline with [|] [.]wait => discard <[|] nap deadline 20 return true [|] _ => listens s' \
  'if mode == [.]readOnly then match ← visitOffline env s true with [|] [.]error why => pure [(][.]error why[)]' \
  'Os[.]Found ByteArray[)] ← try let visit := do entered[.]set true let record ← [(]Record[.]load s[.]id[)][.]toBaseIO let viewer : Linger[.]App[.]Visit[.]Viewer := if readOnly then [.]watcher else if env[.]tty[.]isNone then [.]typist else [.]agent let steps := Linger[.]App[.]client[.]visit viewer record[.]toOption[.]join if steps == [[][.]resume[]] then return [.]ok [(]steps, record, [.]missing[)] return [.]ok [(]steps, record, ← Resume[.]lookCkpt s[.]id[)]' \
  'if ← s[.]holdsClaim then visit else Paths[.]withSessionLock s[.]id visit catch err => if ← entered[.]get then throw err pure [(][.]error err[.]toString[)]' \
  'adoptPane env s[.]name cmd match ← [(]visitOffline env s false[)][.]toBaseIO with [|] [.]ok [(][.]error why[)] => pure [(][.]error why[)]' \
  'Paths[.]withSessionLockBy s[.]id [(][(]← monotonicMs[)] [+] Linger[.]App[.]client[.]heldNameMs[)] do if [(]← Resume[.]readCkpt s[.]id[)][.]map [(]·[.]data[)] == some shown[.]data then Resume[.]dropCkpt s[.]id'; do
  flat_has "$cli_code" "$tie" \
    || fail "offline reading or listing bypassed ownership: $tie"
done
# A listing reads a saved session's end record and its checkpoint's first bytes, at most
# `Checkpoint.askedSpan` of them, both holding its locks, and lists what the reads found as linger's
# store lists it (`saved_listed`); Linger.Session.Suites.Robust lists the date of a checkpoint
# whose first bytes alone can be read.
for tie in \
  'let found : IO [(]Os[.]Found [(]List UInt8[)][)] := do try Record[.]foundListed listed catch err => return [.]failed [(]toString err[)] -- the checkpoint'\''s first bytes, read under the same lock, say when its daemon asked for it let record ← try listed[.]withSessionLockBy deadline do let found ← found return some [(]found, ← ckptHead listed[)] catch _ => pure none' \
  'private def ckptHead [(]listed : Paths[.]Listed[)] : IO [(]List UInt8[)] := do try match ← Os[.]Shell[.]readHeadFound [(]← listed[.]ckptPath[)] Linger[.]Session[.]Checkpoint[.]askedSpan with [|] [.]found bytes => return bytes[.]data[.]toList [|] [.]missing [|] [.]failed _ => return [[][]] catch _ => return [[][]]' \
  '[|] some [(]loaded, head[)] => let [(]row, ending[)] := Linger[.]Session[.]store[.]savedRow loaded head savedFields row ending[]]'; do
  flat_has "$inventory_code" "$tie" \
    || fail "offline reading or listing bypassed ownership, or lists a saved session other than as Session.store.savedRow lists what its read found (saved_listed): $tie"
done
# What a capture of a saved session shows is `Capture.shows`'s to decide (`resume_restores`): the
# render step hands it what the load step's reads found, renders the terminal it names and says why
# there is none in `Recovery.says`'s words (`unloaded_told`), and the attach and agent suites
# capture ended sessions.
tie='[|] [.]render => let [(]saved, final[)] ← files[.]get let says [(]file : Linger[.]App[.]Capture[.]File[)] : IO String := do match file with [|] [.]checkpoint => refusalText s saved [|] [.]finalScreen => return Linger[.]App[.]client[.]unloaded [.]finalScreen s[.]name [(]← Paths[.]finalPath s[.]id[)] final match Linger[.]App[.]client[.]shows saved final with [|] [.]screen vt => shown[.]set [(][.]session [(]render vt[)][)] [|] [.]missing => shown[.]set [(][.]refusal [.]missing [(]← refusalText s [.]missing[)][)] [|] [.]damaged file => shown[.]set [(][.]refusal [.]refused [(]← says file[)][)] [|] [.]unread file _ => shown[.]set [(][.]refusal [.]unknown [(]← says file[)][)]'
flat_has "$cli_code" "$tie" \
  || fail "an offline capture shows other than what Linger.App.client.shows decides of what it read: $tie"
# Saved viewing consumes the bounded, faithful replay cursor. The original
# snapshot survives every resize, and the immutable load precedes terminal IO.
# Linger.Session.Suites.Watch observes input discard, lock release, exact replay and handback.
for tie in \
  'let mut lastSize : Option [(]UInt32 × UInt32[)] := none while true do let resized ← sizes[.]came let size ← winsizeGet stdinFd lastWidth[.]set size[.]1[.]toNat if lastSize[.]isNone [|][|] resized [|][|] !sizes[.]heard && lastSize != some size then let cols := if size[.]1 == 0 then snapshot[.]colCount else size[.]1[.]toNat let rows := if size[.]2 == 0 then snapshot[.]rowCount else size[.]2[.]toNat' \
  'let view := if snapshot[.]colCount == cols && snapshot[.]rowCount == rows then snapshot else snapshot[.]resize cols rows let mut repaint := Terminal[.]Replay[.]start view repeat match Terminal[.]Replay[.]next 65536 repaint with [|] none => break [|] some [(]bytes, next[)] => if !bytes[.]isEmpty then writeAll stdoutFd [(]ByteArray[.]mk bytes[.]toArray[)] repaint := next' \
  'let title := Linger[.]Display[.]listing[.]compose name view[.]windowTitle [(]String[.]singleton [(]Linger[.]Display[.]status[.]icon status[.]state[)][)] Terminal[.]Title[.]maxChars writeAll stdoutFd [(]ByteArray[.]mk [(]Terminal[.]Title[.]update [(][.]of view[)] title[)][.]toArray[)]' \
  'if [(]splitDetach bytes true[)][.]2 then return [.]detached return [.]detached finally sizes[.]stop try writeAll stdoutFd [(]ByteArray[.]mk [(]Terminal[.]Render[.]leaveFrom true [(]← lastWidth[.]get[)][)][.]toArray[)] finally termRestore stdinFd saved'; do
  flat_has "$client_code" "$tie" \
    || fail "saved viewer bypassed bounded replay, snapshot preservation or terminal ownership: $tie"
done
printf '%s\n' "$import_code" | CG_RE='(^|[[:space:]])if row[.]lookup "state" == some "resumable" then let some id[[:space:]]*← Names[.]resolve name [|] throw [(]IO[.]userError s!"could not read checkpoint for session: [{]name[}]"[)] Paths[.]withSessionLockBy id deadline do let some saved := [(]← Resume[.]readCkpt id[)][.]bind Linger[.]Session[.]store[.]load [|] throw' awk "$CODE_AWK" >/dev/null \
  || fail "exporter must establish offline ownership before reading saved state"

# `onMsg_resizePty_agrees` connects every emitted pty size to the resulting
# emulator's effective dimensions. IO is outside the theorem: keep the effect
# interpreter forwarding those exact dimensions, in order.
code_grep '^[[:space:]]+[|] [.]resizePty cols rows =>' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "review the pty effect interpreter against onMsg_resizePty_agrees"
code_grep '^[[:space:]]+winsizeSet rt[.]ptyFd cols rows$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "the pty interpreter no longer forwards the proved dimensions in order"

# The elapsed-time theorems use Nat. Keep the actual monotonic source and the
# daemon tick on that representation; narrowing here is invisible to the proofs.
code_grep '^def monotonicMs : IO Nat := IO[.]monoMsNow$' 'packages/os/Os/WorldCode.lean' > /dev/null \
  || fail "the monotonic clock no longer forwards Lean's Nat clock directly"
code_grep '^[[:space:]]+let now ← monotonicMs$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "the daemon tick no longer reads the monotonic clock"
code_grep "^[[:space:]]+rt ← pump rt [(]events [+][+] [[][.]tick now[]][)]$" 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "the daemon no longer forwards the monotonic value to the proved tick"

# The daemon boots from its session machine's `bootVt`, the term the resume theorems quantify
# over: `resume_restores` (Challenge.lean, part 9) states the resume over `Session.impl`'s `bootVt`,
# the machine the Lean API hands the daemon.
code_grep '^[[:space:]]+let vt0 := M[.]bootVt [(]restore[.]map [(]·[.]1[)][)]$' 'Linger/Session/WorldCode/Daemon*.lean' > /dev/null \
  || fail "Daemon.serve no longer boots from its machine's bootVt, which resume_restores covers"

# Read-only attachment's client-side guards. Read-only
# is enforced DAEMON-side: the attach carries the mode, `onMsg .attach` records it
# whatever the size, and `onMsg .input`/`onMsg .resize` then drop a watcher's
# keystrokes and never let it size the session (`onMsg_input_readonly`). So the
# resize guard is defence in depth and a pty test CANNOT see it — remove it and not
# one observable byte changes. That makes a grep the only honest oracle, the same
# species as SHIM_CAP above; faking it as a pty assertion would be decoration. What a
# writable client types goes past the daemon's worker, on a line to its keyboard, which
# a read-only one never opens (scripts/gates/client.sh): Linger.Session.Suites.Keyboard
# types at one. `Linger/Session/Suites/Watch.lean` covers the mode the attach carries.
code_grep 'if size != lastSize && !readOnly' 'Linger/Session/WorldCode/Client.lean' > /dev/null \
  || fail "Client.attach lost its read-only resize guard (a watcher would fight the user's size)"
code_grep 'if !out.isEmpty && !readOnly' 'Linger/Session/WorldCode/Client.lean' > /dev/null \
  || fail "Client.attach lost its read-only input guard (a watcher would forward keystrokes)"
code_grep '^[[:space:]]+let mode : Linger[.]Session[.]Mode := if readOnly then [.]readOnly else [.]writable$' 'Linger/Session/WorldCode/Client.lean' > /dev/null \
  && code_grep '^[[:space:]]+let mut outbox := Outbox[.]add [{][}] [(][.]attach mode cols rows[)]$' 'Linger/Session/WorldCode/Client.lean' > /dev/null \
  && code_grep '^[[:space:]]+outbox := Outbox[.]add [{][}] [(][.]attach mode lastSize[.]1 lastSize[.]2[)]$' 'Linger/Session/WorldCode/Client.lean' > /dev/null \
  || fail "Client.attach no longer sends the mode its caller asked for (the wire's only read-only bit)"
# The detach key follows Env.detachEnabled: always in a read-only view, whose saved
# form passes that value, true, directly (detachEnabled_readOnly), and for writable
# attach only while LINGER_NO_DETACH_KEY is unset. Linger.Session.Suites.Watch and Linger.Session.Suites.Attach observe both.
flat_has "$client_code" 'let detachEnabled := Linger[.]Os[.]Env[.]detachEnabled readOnly [(]← IO[.]getEnv "LINGER_NO_DETACH_KEY"[)]' \
  || fail "attach bypasses Env.detachEnabled, which keeps the detach key in read-only views"
code_grep '^[[:space:]]+let [(]out, detach[)] := splitDetach bs detachEnabled$' Linger/Session/WorldCode/Client.lean >/dev/null \
  || fail "attach no longer splits input with its detach policy"

# The checkpoint decoder must not grow its forge back.
# `Linger/Session/CoreCode/Checkpoint.lean` keeps a PERMANENT `import all Terminal.Vt`: `wVt` reads
# 18 sealed fields, and dropping the import would force `Vt.ofDecoded` to be public — a
# second public door admitting any `Good` state, for every module forever, which is a
# wider hole than the one it replaces. The trade is that this one file retains the raw
# constructor, so "the decoder validates instead of forging" is a source-tree property,
# and a source-tree property cannot be a theorem. Same species of oracle as SHIM_CAP
# above, with the same limitation: evadeable by deliberately writing something new (a
# 20-field anonymous constructor), not by reverting the fix.
# Positive: the decoder goes through the smart constructor. Negative: no `Vt` field is
# assigned anywhere in the file. `cols`/`rows`/`grid`/`bot`/`tabs` have no defaults, so a
# fresh literal must name all five; `pstate`/`u8need`/`u8acc` catch a `{ v with … }`.
# This pair is where the backtick rule was first learned: this file's docstrings have to
# be able to QUOTE the forge they describe, and a gate nobody can write about is a gate
# someone deletes. `code_grep` now owns that, for every gate — the leading-backtick class
# and the TRAILING SPACE below are what is left of the local fix, kept because they still
# bite on an UNPAIRED backtick, which `code_grep` deliberately treats as code.
# Break-verified both ways: a real forge at the decoder's old position, and the call
# deleted with the docstrings left in place.
code_grep '(^|[^`[:alnum:]_.])Vt[.]ofDecoded ' 'Linger/Session/CoreCode/Checkpoint.lean' > /dev/null \
  || fail "Linger/Session/CoreCode/Checkpoint.lean no longer decodes through Vt.ofDecoded (a corrupt checkpoint could carry a zero column count)"
FORGE='(^|[^`[:alnum:]_])(cols|rows|grid|bot|tabs|pstate|u8need|u8acc) *:='
! code_grep "$FORGE" 'Linger/Session/CoreCode/Checkpoint.lean' \
  || fail "a Vt field is assigned in Linger/Session/CoreCode/Checkpoint.lean — the decoder forge is back; go through Vt.ofDecoded, which validates"

# Extensional reader theorems cannot distinguish reject-before-expansion from
# expand-then-reject. The latter passed every semantic check, and
# generated C confirmed that it allocated first. Pin these short guarded bodies
# and rVtB's prefix through its first row read, for the byte-array readers the
# runtime decodes with (`loadBytes_eq` is extensional); the list readers are private
# and only proofs and fixtures run them. Ignore layout, but inventory every region
# so a missing declaration or terminator cannot pass.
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
# The six bounds the byte-array readers forward, the history's on its rows' cells as well as on
# their count.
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
# The checkpoint hooks are `IO`, so no theorem sees them use the proved codec: write the
# session's snapshot, its terminal and record fields, read through the observer the headline
# theorems name, the session machine's `snapshot`, with the second its daemon asked for the save,
# which the hook is given (`Checkpoint.Ckpt.asked`), through the store's `save` (`saveBytes_eq`),
# replacing the file whole, and durably but for the final screen an ending places before it is
# told, whose flushed save follows (`flushes_follow`), find the program whose directory a save
# reads through the machine's `metadata`, the start's (`fields_from_owners`), and hand the file's
# bytes to `Recovery.decide`, which decodes them with `loadBytes` (`resume_restores`).
resume_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Resume.lean)"
for tie in \
  'let live ← match [(][(]M[.]metadata st[)][.]lookup "pid"[)][.]bind String[.]toNat[?] with [|] some p => Os[.]Shell[.]dirOf [(]UInt32[.]ofNat p[)] [|] none => pure ""' \
  'def saver [{]Plan : Type[}] [(]M : Session[.]Machine Terminal[.]Vt[.]Vt Plan[)] [(]name : String[)] : IO [(]Bool → M[.]State → Nat → IO Unit[)] := do let lastDir ← IO[.]mkRef "" return fun first st wall => do' \
  'let snap := M[.]snapshot st let ck : Ckpt Terminal[.]Vt[.]Vt := [{] snap with cwd := if known[.]isEmpty then snap[.]cwd else known, asked := some wall [}] let bytes := Linger[.]Session[.]store[.]save ck unless first do Os[.]Shell[.]replaceFile Linger[.]Os[.]Env[.]fileMode path bytes return' \
  'def lookCkpt [(]name : String[)] : IO [(]Os[.]Found ByteArray[)] := do Os[.]Shell[.]readFound [(]← Paths[.]ckptPath name[)]' \
  'def saveFinal [{]Plan : Type[}] [(]M : Session[.]Machine Terminal[.]Vt[.]Vt Plan[)] [(]name : String[)] [(]flush : Bool[)] [(]st : M[.]State[)] : IO Unit := do let path ← Paths[.]finalPath name let bytes := Linger[.]Session[.]store[.]save [(]M[.]snapshot st[)] if flush then Os[.]Shell[.]replaceFile Linger[.]Os[.]Env[.]fileMode path bytes else Os[.]Shell[.]placeFile Linger[.]Os[.]Env[.]fileMode path bytes +/--'; do
  flat_has "$resume_code" "$tie" \
    || fail "checkpoint hooks bypassed the proved codec: $tie"
done
# A takeover runs its steps as the process's table orders them (`Linger.Session.process.takeover`,
# `upgrade_continues`), each check of the daemon of the process its pidfd pinned, and only while
# that pidfd says it is not reaped: a step before the stop that fails gives up with the daemon
# untouched, one from the stop on gives back what it took and then continues the daemon it
# stopped, and only once every step passed does it serve the session. It stops, continues and
# kills the daemon only through that pidfd, once each. Linger.Session.Suites.Takeover takes a
# session over and gives one up.
takeover_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Takeover.lean)"
for tie in \
  'for _ in [[]0:Linger[.]Session[.]Takeover[.]order[.]length [+] 1[]] do match Linger[.]Session[.]process[.]takeover passed with [|] [.]run step => passed := passed [+][+] [[]← guarded step[]] [|] [.]quit => giveUp d [{] [(]← held[.]get[)] with stopped := false [}] d[.]close return ← refuse [(]← failure[.]get[)] [|] [.]resume => giveUp d [(]← held[.]get[)] d[.]close' \
  'unless ← runStep step do return false if step != [.]kill then unless ← d[.]alive do return ← fail s!"[^"]*"' \
  'for fd in h[.]ptyFd[.]toList [+][+] h[.]listenFd[.]toList [+][+] h[.]locks do close fd if let some pin := h[.]pin then pin[.]close if h[.]stopped then try discard <[|] d[.]signal sigcont'; do
  flat_has "$takeover_code" "$tie" \
    || fail "a takeover runs other than as Linger.Session.process.takeover orders it: $tie"
done
# Before it ends the daemon, a takeover holds all it serves the session with
# (`Session.Takeover.Step.ready`, `upgrade_continues`): the name's daemon lock, which it takes
# first, as a daemon takes it once it listens, the screen of the daemon's last checkpoint and the
# session's name, read while the daemon is stopped, any of which, failing, gives the session back
# to the daemon it stopped. It ends the daemon only once it holds them, and serves the session with
# what it read then, reading nothing anew, so that nothing it has yet to read can fail once the
# daemon has ended and leave the program with none. Linger.Session.Suites.Takeover gives up a
# takeover whose daemon lock cannot be taken and one whose name cannot be read, and the daemon goes
# on untouched.
for tie in \
  'let path ← Paths[.]daemonLockPath id let lock ← try Paths[.]takeDaemonLock id catch err => return ← fail s!"[^"]*" let some lock := lock [|] fail s!"[^"]*" held[.]modify fun h => [{] h with daemonLock := some [(]lock, path[)] [}] let some ptyFd := [(]← held[.]get[)][.]ptyFd [|] fail "[^"]*" let [(]vt0, saved[)] ← firstScreen M ptyFd recover let name ← try pure [(][(]← Names[.]nameOf id[)][.]getD [(][(]fields[.]lookup "name"[)][.]getD id[)][)] catch err => return ← fail s!"[^"]*" held[.]modify fun h => [{] h with ready := some [(]vt0, saved, name[)] [}] return true' \
  'unless [(]← held[.]get[)][.]ready[.]isSome do return ← fail "[^"]*" killStep d return true' \
  'let some [(]vt0, saved, name[)] := h[.]ready [|] return ← refuse "[^"]*"'; do
  flat_has "$takeover_code" "$tie" \
    || fail "a takeover ends the daemon before it holds all it serves the session with, or reads anew once it ended it (upgrade_continues): $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])(firstScreen|Names[.]nameOf|takeDaemonLock|daemonLockPath)([^[:alnum:]_]|$)' \
    Linger/Session/WorldCode/Takeover.lean)" -eq 5 ] \
  || fail "a takeover reads the session's screen, its name or its daemon lock other than once, as it readies itself before the kill"
for signal in sigstop sigcont sigkill; do
  [ "$(code_count "d[.]signal $signal" Linger/Session/WorldCode/Takeover.lean)" -eq 1 ] \
    && [ "$(code_count "$signal" Linger/Session/WorldCode/Takeover.lean)" -eq 1 ] \
    || fail "a takeover sends $signal other than once, through its daemon's pidfd"
done
