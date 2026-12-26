# A command that asks a session's daemon for anything first meets it (`Inventory.meet`): it asks the
# daemon for its `info` on a connection of its own, again, on a new one, while a look tells nothing of
# the daemon, exactly as the process decides (`Process.again`), its connection lost, its queue of
# connections full or no answer yet, with no clock (`patient`), pausing 20 ms from one ask to the
# next, telling once that it waits (`Env.waits`), and leaving only at its caller's deadline or once
# whoever asked has left. It asks for the rest on the connection on which the daemon answered, so
# that nothing it asks waits in the queue of a daemon that answers nobody, to be done once whoever
# asked has left: an attach, a watch, a send and a rename through `reachOn`, which has the daemon
# pinned by a pidfd before it answers (`pinnedMeet`), first hands an older daemon over to this
# binary, or takes its session over from one too old to hand it over, meets the daemon that answers
# then on a new connection (`upgrade_continues`), and goes on only with one that says that it speaks
# this version's protocol (`formats_round_trip`); the chooser runs `linger attach`.
# Linger.Session.Suites.Attach checks the refusals against older daemons' answers, and that an attach
# and a send wait for a daemon that answers nothing, having sent it nothing; Suites.Identity that each
# command asks again as often as its connection is lost; and Suites.Robust that each waits out a
# stopped daemon and a full queue. A daemon that closes the attach before it lets it in
# (`Client.Outcome.unanswered`), having sent it nothing but its `info`, as an ending one does, is no
# refusal: the attach looks at the name again until a daemon answers for it or it is free, for at
# most `Wait.heldNameMs`, so that one that came as its session ended tells how it ended, and past
# that it is refused, saying why, as it is at once when a daemon that answers elsewhere holds the
# name, as one of another runtime directory does (`heldWaits`). An attach that lost its session, no
# daemon taking another connection, ends as the session did when that ended meanwhile, as its end
# record says once the name is free (`endedMeanwhile`), and else says that its connection is lost.
# Linger.Session.Suites.Keyboard ends a program while no worker serves its attach.
for tie in \
  'private def pinnedMeet [(]s : Names[.]Ref[)] [(]waiting : Client[.]Waiting[)] [(]k : UInt32 → List [(]String × String[)] → Pin → IO Reached[)] : IO Reached := do let pin ← IO[.]mkRef [(]Pin[.]unpinned false "[^"]*"[)] let unpin : IO Unit := do if let some p := [(]← pin[.]get[)][.]pidfd[?] then p[.]close pin[.]set [(][.]unpinned false "[^"]*"[)] try let met ← meet s[.]id waiting fun fd => do unpin pin[.]set [(]← pinPeer fd[)] match met with [|] [.]answered fd fields => k fd fields [(]← pin[.]get[)] [|] [.]refused why => return [.]unheard why [|] [.]gone => return [.]gone [|] [.]left => return [.]left finally unpin' \
  'private def reachOn [(]env : Env[)] [(]s : Names[.]Ref[)] [(]act : Act[)] [(]waiting : Client[.]Waiting[)] : IO Reached := pinnedMeet s waiting fun fd fields pin => do match Linger[.]App[.]client[.]handover act Linger[.]App[.]cli[.]build fields with' \
  'private def spokenOn [(]env : Env[)] [(]s : Names[.]Ref[)] [(]fd : UInt32[)] [(]fields : List [(]String × String[)][)] [(]pin : Pin[)] : IO Reached := do let level := [(]fields[.]lookup "wire"[)][.]bind String[.]toNat[?] if Linger[.]Session[.]wire[.]admits level then return [.]spoken fd fields close fd if Linger[.]App[.]client[.]reach Linger[.]App[.]cli[.]build fields == [.]newer then return ← stranded env s fields [.]newer true pin return [.]refused fields' \
  'private def reconnect [(]env : Env[)] [(]s : Names[.]Ref[)] [(]waiting : Client[.]Waiting[)] : IO Reached := pinnedMeet s waiting fun fd fields pin => spokenOn env s fd fields pin' \
  '[|] [.]handOver => let kept ← try handOver env fd finally close fd if let some why := kept then say env s!"[^"]*" reconnect env s waiting [|] [.]takeOver => close fd takeOver env s fields pin waiting' \
  '[|] [.]spoken fd _ => do let outcome ← match env[.]tty with [|] some tty => tty[.]attach s[.]name fd mode [(]some mirror[)] [|] none => let ended ← Client[.]attach s[.]name fd [(][.]of s[.]id[)] [(]attentionSample s[.]name[)] [(]mode == [.]readOnly[)] [(]unsentSaid env s[.]name[)] if ended matches [.]lost _ then pure [(][(]← endedMeanwhile env s [(]mode == [.]readOnly[)][)][.]getD ended[)] else pure ended if let [.]unanswered := outcome then return some [(][.]error s!"[^"]*"[)] return some [(][.]ok [(][.]ok outcome[)][)] [|] [.]refused fields => do say env [(]Linger[.]App[.]client[.]refusal s[.]name fields[)] return some [(][.]ok [(][.]error [.]refused[)][)] [|] [.]unheard why => do say env s!"[^"]*" return some [(][.]ok [(][.]error [.]refused[)][)] [|] [.]gone => pure none [|] [.]left => pure [(]some [(][.]ok [(][.]ok [.]detached[)][)][)]' \
  'let reached ← reachOn env s [(][.]attach mode command[)] waiting if let [.]spoken _ fields := reached then spoke fields attachReached env s mode mirror reached' \
  'let free ← nameFree s match Linger[.]Session[.]Record[.]settled [(]← Record[.]load s[.]id[)] with [|] some [(]some [(][.]program outcome[)][)] => if free then if let [.]ok [(][.]ok [(]some seen[)][)][[:space:]]*← visitOffline env s readOnly then return some seen return some [(][.]ended [(][.]outcome outcome[)][)] [|] some [(]some [(][.]saved signal[)][)] => return some [(][.]ended [(][.]saved signal[)][)] [|] _ => if free then return none' \
  'if ← listens s then return none unless ← nap deadline 10 do return none return none' \
  'match attached with [|] [.]ok result => return ← attachEnded env s[.]name result [|] [.]error why => let first := heldSince[.]getD [(]← monotonicMs[)] heldSince := some first let deadline := first [+] Linger[.]App[.]client[.]heldNameMs let mut looking := true while looking do if deadline ≤ [(]← monotonicMs[)] then say env why return ← attachEnded env s[.]name [(][.]error [.]refused[)] if ← nameFree s then looking := false else if ← listens s then discard <[|] nap deadline 20 looking := false else unless ← heldWaits s deadline do say env why return ← attachEnded env s[.]name [(][.]error [.]refused[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "an attach bypasses its daemon's protocol level (wire.admits): $tie"
done
# One command begins one daemon at most for its name (`starts_once`): an attach begins the
# session's daemon only in its upsert, as the client decides of whether it began one at an earlier
# look, which it then records, and the record is the attach's own, fresh for each command; so an
# attach whose daemon hung up before it said what it is, as one whose program cannot start does,
# answers from what that daemon left. `start` and `resume` begin theirs once each, and the upsert's
# `spawnDaemon` its own, through `beginRequest`, which makes the request's ticket first;
# `beginDaemon` has no caller but that and a takeover's (`takeOver`), which begins a daemon that
# takes over the session an older linger's daemon runs and starts none, as `Handover.plan` decides
# of that daemon's answer, and `serve` reaches them only through `Api.perform`, once a request.
# The record holds the daemon's pid, where it reports (`serveDaemon`) and the request's wait lock,
# which the attach holds from before it begins that daemon until a daemon speaks to it, said what
# it is and that it speaks this linger's wire level, or it ends (`endBegan`), and at each look the
# attach waits for that daemon as `start` waits for its own (`awaitReport`), within
# `socketWaitCapMs`, looking first for a daemon that listens on the name's socket (`listens`), which
# it then meets as every command does: it says what the
# daemon reported and finds of it what `start` finds of its own (`startStatus`), but of a name no
# session holds, which it finds as `resume` does (`toldLine`), and of a daemon that ended without
# saying, which left a checkpoint that does not decode as it is (`undecoded`); it puts back what
# such a daemon left of a session that never ran, whether or not it took the ticket
# (`putBackUnsaved`), and of one that took it, looks at the name once more (`lookAgain`), showing a
# session that ended there as an attach shows one, before it says `start`'s line. An attach that no
# daemon speaks to lets the lock go before it answers, once it read what the daemon's log ends with
# (`endingOf`), waits for a daemon whose report it took to end (`awaitDaemonEnd`), and drops the ID
# of one that ended first or without a word (`Names.dropOwn`), as `start` does. However the
# attach ends, answering or failing, it takes the ticket of the daemon it began (`cmdAttach`), so
# that one short of its commit point starts nothing once the attach has ended, and then ends its
# wait for that daemon, unless a daemon spoke to it before (`attachSpoken`), removing what it
# reported, which nothing reads then.
# Linger.Session.Suites.Agent attaches to create a session whose program cannot start, and reads
# that the attach says why as `start` does, with `start`'s answer, and that nothing of the session
# is left, its log included, and one whose first save fails, which starts as `start`'s does, and
# Linger.Session.Suites.Resume one whose daemon does not answer within the cap, which answers as
# `start` does then, quoting the end of its daemon's log, each control a visible mark, one whose
# daemon runs its session to its end before the attach looks again, one whose daemon is killed
# before it said that its program runs, which leaves nothing of the session, two that reach
# another command's daemon once theirs ended, one that gives up on a held name and one that fails,
# which leave no request behind.
flat_has "$cli_code" 'if Linger[.]App[.]client[.]starts [(]← began[.]get[)][.]isSome then refuseBeforeStart s cmd let report ← Paths[.]startReportPath s[.]id s!"[{]← getpid[}]-[{]← IO[.]rand 0 0xFFFFFFFF[}]" let [(]pid, wait[)] ← spawnDaemon env s report cwd cmd began[.]set [(]some [(]pid, report, some wait[)][)]' \
  && flat_has "$cli_code" 'private def attachLooks [(]env : Env[)] [(]s : Names[.]Ref[)] [(]mode : Linger[.]Session[.]Mode[)] [(]cmd : List String[)] [(]began : IO[.]Ref [(]Option [(]UInt32 × String × Option UInt32[)][)][)] : IO Found := do let waiting ← env[.]waits s[.]name' \
  && flat_has "$cli_code" 'let mut heldSince : Option Nat := none repeat let attached : Except String [(]Except Found Client[.]Outcome[)] ← match ← attachSpoken env s mode cmd waiting spoke with [|] some attached => pure attached [|] none =>' \
  && flat_has "$cli_code" 'IO Found := do let began ← IO[.]mkRef [(]none : Option [(]UInt32 × String × Option UInt32[)][)] try attachLooks env s mode cmd began finally if let some [(]_, report, _[)]← began[.]get then discard <[|] takeTicket report endBegan began' \
  && flat_has "$cli_code" 'let some [(]pid, report, _[)] ← began[.]get [|] throw [(]IO[.]userError s!"daemon for .[{]s[.]name[}]. did not come up [(]see [{]log[}][)]"[)]' \
  && flat_has "$cli_code" 'match ← awaitReport pid report socketWaitCapMs [(]listens s[)] with [|] [.]answered => return [.]ok [(][)] [|] waited =>' \
  && flat_has "$cli_code" 'if ← listens s then return [.]ok [(][)]' \
  && flat_has "$cli_code" 'let ending ← endingOf log waited endBegan began awaitDaemonEnd pid waited if let [.]told [(]some [(][.]missing line[)][)] := waited then return [.]error [(][.]error [(]← toldLine env line s!"no session .[{]s[.]name[}]." [.]missing[)][)] if waited matches [.]took false [|] [.]silent then putBackUnsaved s[.]id if waited matches [.]silent then if let some outcome[[:space:]]*← lookAgain then return [.]error [(][.]ok outcome[)] if waited matches [.]took false [|] [.]silent then if let some [(]answer, ckpt[)]← undecoded s[.]id then return [.]error [(][.]error [(]← refused env s answer ckpt[)][)] Names[.]dropOwn s[.]id return [.]error [(][.]error [(]← startStatus env s log waited ending socketWaitCapMs[)][)]' \
  && flat_has "$cli_code" 'let lookAgain : IO [(]Option Client[.]Outcome[)] := do match ← [(]visitOffline env s false[)][.]toBaseIO with [|] [.]ok [(][.]ok [(][.]ok [(]some outcome[)][)][)] => pure [(]some outcome[)] [|] _ => pure none match ← connectUpsert env s cmd began lookAgain with [|] [.]ok [(][)] => continue [|] [.]error result => pure [(][.]ok result[)]' \
  && flat_has "$cli_code" 'beginDaemon env log [[]"__take-over", report, s[.]id, toString d[.]pid[]]' \
  && [ "$(code_count 'spawnDaemon env' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count 'connectUpsert env' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count 'attachLooks env' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count 'beginRequest env' Linger/App/WorldCode/Api.lean)" -eq 3 ] \
  && [ "$(code_count 'beginDaemon env' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  || fail "a command begins a daemon other than once at most: an attach as Linger.App.client.starts decides (starts_once), start and resume once each"
# An attach ends its wait for the daemon it began once, as a daemon first speaks to it, when it says
# where a resumed session runs, as it answers with no daemon speaking to it, before
# it waits for a daemon whose report it took to end (`connectUpsert`), or as the attach ends,
# whichever comes first: a daemon says that it speaks this linger's wire level only once its
# program runs (`Daemon.serve`), and so reports nothing, or is another command's, which leaves the
# one the attach began to report what nothing reads (`settle`); until then, its report, as of a
# program that could not start, stays for the attach's next look (`awaitReport`). The resume suite
# reads the logs directory as an attach that reached another command's daemon attaches, and as its
# own daemon, which it gave up on, ends.
flat_has "$cli_code" 'private def endBegan [(]began : IO[.]Ref [(]Option [(]UInt32 × String × Option UInt32[)][)][)] : IO Unit := do if let some [(]pid, report, some wait[)]← began[.]get then began[.]set [(]some [(]pid, report, none[)][)] endWait report wait' \
  && flat_has "$cli_code" 'let reached ← reachOn env s [(][.]attach mode command[)] waiting if let [.]spoken _ fields := reached then spoke fields attachReached env s mode mirror reached' \
  && flat_has "$cli_code" 'let spoke [(]info : List [(]String × String[)][)] : IO Unit := do if [(]← began[.]get[)] matches some [(]_, _, some _[)] then sayMoved env s info endBegan began' \
  && [ "$(code_count 'endBegan began' Linger/App/WorldCode/Api.lean)" -eq 3 ] \
  && [ "$(code_count 'attachSpoken env' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  || fail "an attach ends its wait for the daemon it began other than once a daemon spoke to it or as it ends"
# An attach whose daemon closes the connection before it sent anything was never let in, for the
# attach client and for `serve`'s attaches and tables alike (`Client.Outcome.unanswered`). Once let
# in, the attach client loses its session only as nothing takes another connection of it, after
# `futileCap` in a row that ended before the session's repaint on them was whole, or where it types
# on the connection that ended, which may have lost some of it.
client_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Client.lean)"
flat_has "$serve_code" 'let some bytes := chunk [|] return if heard then [.]lost "connection lost" else [.]unanswered heard := true' \
  && flat_has "$client_code" 'if leaving then pure [(][)] else if !letIn then result := [.]unanswered leaving := true else if typing matches [.]frames [|][|] futileCap ≤ futile then result := [.]lost "connection lost" leaving := true' \
  && [ "$(code_count 'letIn := true' Linger/Session/WorldCode/Client.lean)" -eq 1 ] \
  || fail "an attach whose daemon closed the connection before it sent anything is taken for a lost connection"
# A remote attach's client converses with the host's `session/attach` through its bridge, which the
# host's `serve` has shaken hands for, and whose far end checks its daemon's level as this one does.
[ "$(code_count 'Client[.]attach([^[:alnum:]_]|$)' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  && [ "$(code_count 'Client[.]attach target bridge[.]fd' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  || fail "Client.attach is called outside attachReached, whose daemon reachOn first asked its protocol level, and remoteAttach, on its bridge"
# The session inventory the listing, the prompt summary and the importer share. Every info answer
# it reads, an attach's, a watch's and a listing's, it reads as this linger names its fields
# (`formats_round_trip`), waiting for each as its asker waits (`Client.Waiting`): a command that
# meets its session's daemon (`meet`) with no clock, asking again while a look tells nothing of it
# (`Process.again`); a look that others wait for, taken holding a lock, once, until its deadline
# (`lookFor`); and a listing's daemons, all together, `listingMs` unless its caller gives it a window
# or a wait of its own, each asked again within it. It takes sessions' sockets and
# checkpoints in the listings' order of names (`views_stable`), each by the name a command reads
# it by (`Names.shows`, `unread_refused`), its name record read only where no entry leads to it.
# A live
# row whose daemon answered carries `reach` only as the listing's caller words it, which `ls`
# words as linger's client reaches the daemon (`Handover.Reach.of`), never as the daemon gave it.
# A connect that fails it reads as the process reads the failure (`Process.unreached`): only one
# heard as no daemon's leaves its socket to be removed, so a listener whose queue of connections is
# full, as a stopped daemon's fills, keeps its socket and is listed, unavailable.
inventory_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Inventory.lean)"
for tie in \
  'let some fields := fields[?] [|] return [.]error [(][.]refused, "invalid info record"[)] return [.]ok [(]Linger[.]Session[.]wire[.]named fields[)]' \
  'match ← Client[.]reach id with [|] [.]error failure => return Linger[.]Session[.]process[.]unreached failure [|] [.]ok fd => try match ← askInfo fd [(]← Client[.]Waiting[.]quietly [(]some stopAt[)][)] with [|] [.]ok fields => return [.]answered fields [|] [.]error [(]look, _[)] => return look finally close fd' \
  'def meet [(]id : String[)] [(]waiting : Client[.]Waiting[)] [(]connected : UInt32 → IO Unit := fun _ => pure [(][)][)] : IO Met := do waiting[.]renew repeat match ← Client[.]reach id with [|] [.]error failure => unless Linger[.]Session[.]process[.]again [(]Linger[.]Session[.]process[.]unreached failure[)] do return [.]gone [|] [.]ok fd => let asked ← try connected fd askInfo fd waiting catch err => close fd throw err match asked with [|] [.]ok fields => return [.]answered fd fields [|] [.]error [(]look, why[)] => close fd unless Linger[.]Session[.]process[.]again look do return if Linger[.]Session[.]process[.]heard look == some [.]live then [.]refused why else [.]gone unless ← waiting[.]again do return [.]left' \
  'private def readAnswer [(]fd : UInt32[)] [(]waiting : Client[.]Waiting[)] : IO [(]Except [(]Linger[.]Session[.]Start[.]Look × String[)] [(]List [(]String × String[)][)][)] := do let mut reading : Reading := [{][}] repeat let late := waiting[.]stopAt[.]any [(]· ≤ [(]← monotonicMs[)][)] if late [&][&] reading[.]lateBytes > infoReplyCap [+] Linger[.]Session[.]Wire[.]maxPayload then break unless ← waiting[.]ready fd POLLIN do break match ← reading[.]look fd late with [|] none => if late then break [|] some [(][.]more next[)] => reading := next [|] some [(][.]finished answer[)] => return answer return [.]error [(][.]silent, infoSilent[)]' \
  'def askInfo [(]fd : UInt32[)] [(]waiting : Client[.]Waiting[)] : IO [(]Except [(]Linger[.]Session[.]Start[.]Look × String[)] [(]List [(]String × String[)][)][)] := do try Client[.]sendMsg fd [.]info catch err => return [.]error [(][.]lost, toString err[)] readAnswer fd waiting' \
  '[(]waitMs : Nat := listingMs[)] : IO [(]List [(]List [(]String × String[)][)][)] := do let deadline := stopAt[.]getD [(][(]← monotonicMs[)] [+] waitMs[)]' \
  'if late && a[.]reading[.]lateBytes > infoReplyCap [+] Linger[.]Session[.]Wire[.]maxPayload then heard := some [(][.]finished [(][.]error [(][.]silent, infoSilent[)][)][)] else if ready == 0 then if late then heard := some [(][.]finished [(][.]error [(][.]silent, infoSilent[)][)][)] else match ← a[.]reading[.]look a[.]fd late with' \
  'let sockets := [(]Linger[.]Display[.]View[.]byName Linger[.]Display[.]listing[.]before [(]·[.]2[)] [(]← named [(]← Paths[.]listSocketNames[)][)][)][.]toArray' \
  'let ckpts := Linger[.]Display[.]View[.]byName Linger[.]Display[.]listing[.]before [(]·[.]2[)] [(]← named [(]← Paths[.]listCkptNames[)][)]' \
  'let named [(]ids : List Paths[.]Listed[)] : IO [(]List [(]Paths[.]Listed × String[)][)] := ids[.]filterMapM fun listed => do let some name ← Names[.]shownOf table listed[.]name [(]recordListed listed[)] [|] return none return if only[.]all [(]·[.]contains name[)] then some [(]listed, name[)] else none' \
  'match ← connectListed listed with [|] [.]error failure => let look := Linger[.]Session[.]process[.]unreached failure if Linger[.]Session[.]process[.]again look then again := again [+][+] [[][(]index, now [+] Client[.]askAgainMs[)][]] results := results[.]set! index [(]if retainUnavailable [|][|] Linger[.]Session[.]process[.]heard look != some [.]nobody then unavailable else none[)]' \
  'results := results[.]set! a[.]index [(]given answer[)] if let [.]error [(]look, _[)] := answer then if Linger[.]Session[.]process[.]again look then again := again [+][+] [[][(]a[.]index, now [+] Client[.]askAgainMs[)][]]' \
  'let infos ← queryInfos [(]asked[.]map [(]·[.]1[)][)] deadline stopAt[.]isSome' \
  'let free ← try listed[.]withLockBy deadline [(]pure true[)] catch _ => pure false return if free then none else some seen' \
  'match ← publishedSeen listed deadline with' \
  'let reached := fun [(]info : List [(]String × String[)][)] => info[.]filter [(]·[.]1 != "reach"[)] [+][+] [(][(]reach info[)][.]map [(][(]"reach", ·[)][)][)][.]toList' \
  'for [(][(]listed, name[)], result[)] in asked[.]zip infos do match result with [|] some info => confirmedLive := confirmedLive [+][+] [[]listed[.]name[]] rows := rows [+][+] [[]liveRow listed name [(][(]info[.]toOption[.]map reached[)][.]getD [[][]][)][]] [|] none => if ![(]← removeStaleSocket listed deadline[)] then'; do
  flat_has "$inventory_code" "$tie" \
    || fail "listing or prompt bypassed its shared policy: $tie"
done
# Environment policies decide unset and empty values for every input. The runtime
# reads LINGER_NO_DETACH_KEY and the chooser's LINGER_SESSION once each into their policies, and
# the one home once for remote hosts (`Paths.home`): HOME when it is an absolute path, read as
# linger reads a variable that names a path (`Paths.pathVar`), which refuses one whose bytes are not
# UTF-8, else the account's. A daemon reads SHELL as the command that began it had it,
# which that command handed it (`Start.varOf`), and never as its own environment has it, and that
# command reads it as linger reads a variable that names a path before it begins the daemon, to
# refuse one whose bytes are not UTF-8 first (`refuseBeforeStart`), with the one home where the
# daemon would resume its session there (`resumesHome`), refusing there no home as the daemon
# would (`Env.resumeIn`), so that no daemon begins to refuse them; and so does an attach or
# a resume of a saved tmux pane before it writes the pane's checkpoint, the one home where its
# directory is gone and SHELL where its session would run its shell, given `[]` by a resume and the
# attach's command by an attach (`adoptPane`, `Import.Shell.adopt`). No home configures no remote
# hosts (remotesFile_eq_none_iff): a fallback such as world-writable `/tmp` would let another
# account choose them, and a suite cannot create `/tmp/.config`. The remotes
# file's lines mean what `Remote.config` reads them as, or refuse the whole file, and
# `remoteConfig` alone reads it.
flat_has "$cli_code" 'match Linger[.]Os[.]Env[.]remotesFile [(]← Paths[.]home[)] with [|] none => pure [[][]] [|] some path => if ← System[.]FilePath[.]pathExists path then pure [(][(]← IO[.]FS[.]readFile path[)][.]splitOn' \
  || fail "remote configuration bypasses Env.remotesFile, which reads no file where there is no home"
flat_has "$cli_code" 'else pure [[][]] match Linger[.]Target[.]Remote[.]config lines with [|] [.]ok config => return config [|] [.]error e => throw [(]IO[.]userError e[)]' \
  || fail "remote configuration bypasses Remote.config, which reads each line of the remotes file as one meaning"
[ "$(code_count 'Env[.]remotesFile' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' ':!Linger/Os/CoreCode/Env.lean')" -eq 1 ] \
  || fail "the remotes file is read outside remoteConfig, which reads it through Env.remotesFile and Remote.config"
for var in LINGER_NO_DETACH_KEY LINGER_SESSION; do
  [ "$(code_count "getEnv \"$var\"" 'Linger/*' 'packages/*')" -eq 1 ] \
    || fail "$var is read more than once or not at all; read it once, into its Env policy"
done
[ "$(code_count 'getEnv "SHELL"' 'Linger/*' 'packages/*')" -eq 0 ] \
  && [ "$(code_count 'pathVar "SHELL"' 'Linger/Session/WorldCode/Daemon*.lean')" -eq 1 ] \
  && [ "$(code_count 'pathVar "SHELL"' Linger/Import/WorldCode.lean)" -eq 1 ] \
  && [ "$(code_count 'pathVar "SHELL"' 'Linger/*' 'packages/*')" -eq 3 ] \
  && flat_has "$cli_code" 'private def refuseBeforeStart [(]s : Names[.]Ref[)] [(]cmd : List String[)] : IO Unit := do if let some dir← resumesHome s then discard <[|] IO[.]ofExcept [(]Linger[.]Os[.]Env[.]resumeIn s[.]name [(]← Paths[.]home[)] dir false[)] if cmd[.]isEmpty then discard <[|] Paths[.]pathVar "SHELL"' \
  && flat_has "$cli_code" 'if ← Paths[.]thereAt [(]← Paths[.]ckptPath s[.]id[)] then refuseBeforeStart s [[][]] else if ← noneHolds s then return ← noSession env s[.]name let report ← Paths[.]startReportPath' \
  && flat_has "$cli_code" 'private def adoptPane [(]env : Env[)] [(]name : String[)] [(]cmd : List String[)] : IO Unit := do if ← env[.]source[.]adopt name cmd [(][(]← monotonicMs[)] [+] Linger[.]App[.]client[.]heldNameMs[)] then' \
  && flat_has "$cli_code" 'private def cmdResume [(]env : Env[)] [(]s : Names[.]Ref[)] : IO Found := do adoptPane env s[.]name [[][]] match ← heardOf s[.]id [(]← env[.]waits s[.]name[)] with' \
  || fail "SHELL is read other than by a daemon, of what its command handed it, and by that command before it begins the daemon or adopts a saved pane for a session that runs its shell"
# A command reads its session's checkpoint before it begins the daemon only to refuse first a HOME
# its resume would read (`resumesHome`), and only a regular file: the daemon alone loads one that
# is no regular file, such as the FIFOs with which Linger.Session.Suites.Resume holds a load.
flat_has "$cli_code" 'let metadata ← [(]System[.]FilePath[.]metadata [(]← Paths[.]ckptPath s[.]id[)][)][.]toBaseIO unless metadata[.]toOption[.]any [(]·[.]type == [.]file[)] do return none' \
  || fail "a command reads a checkpoint that is no regular file before it begins its daemon"
# Linger paints its own listings exactly as Paint.of says of Env.escapes and Env.withColor
# (escapes_iff, withColor_iff): `ls` and the chooser each read whether standard output is a
# terminal, TERM and NO_COLOR once, into them, and an attach on this process's terminal reads TERM
# once, beside its terminal check, into Env.escapes. A TERM of `dumb` names a terminal that takes
# no escape sequences, so `ls` writes none and the chooser and an attach, which draw with them,
# refuse it; an unset or empty TERM says nothing of the terminal, so each writes them. A NO_COLOR
# of any nonempty value turns color off, as no-color.org says, and keeps the other attributes. The
# chooser passes its frames the paint it read and names no paint of its own.
# Linger.App.Suites.Manager runs `ls` and the chooser with NO_COLOR unset, empty and set and with
# TERM unset, empty and `dumb`, `ls` also redirected and listing a saved session and a saved tmux
# pane, and an attach with TERM unset, empty and `dumb`.
paint_read='let paint := Linger[.]Display[.]Listing[.]Paint[.]of [(]Linger[.]Os[.]Env[.]escapes terminal term[)] [(]Linger[.]Os[.]Env[.]withColor terminal [(]← IO[.]getEnv "NO_COLOR"[)] term[)]'
for tie in \
  "let terminal ← [(]← IO[.]getStdout[)][.]isTty let term ← IO[.]getEnv \"TERM\" $paint_read" \
  '[(]Linger[.]Display[.]listing[.]terminalListing paint width' \
  'if interactive then unless Linger[.]Os[.]Env[.]escapes true [(]← IO[.]getEnv "TERM"[)] do throw [(]IO[.]userError attachNeedsEscapes[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "ls or an attach reads TERM or NO_COLOR outside Paint.of, Env.escapes and Env.withColor: $tie"
done
for tie in \
  'let terminal := [(]← stdinIsTty[)] && [(]← [(]← IO[.]getStdout[)][.]isTty[)] unless terminal do return [.]refused "the picker needs terminal input and output" let term ← IO[.]getEnv "TERM" unless Linger[.]Os[.]Env[.]escapes terminal term do return [.]refused needsEscapes' \
  "$paint_read"; do
  flat_has "$picker_code" "$tie" \
    || fail "the chooser reads TERM or NO_COLOR outside Paint.of, Env.escapes and Env.withColor: $tie"
done
chooser_frames="$(printf '%s\n' "$picker_code" \
  | grep -Eo 'impl[.]frame(Rows)? state snapshot [(]statuses[.]getD · default[)] loaded [^ ]+' || true)"
[ "$(code_count 'Paint[.]of' 'Linger/Selector/WorldCode.lean')" -eq 1 ] \
  && ! code_grep '(^|[^[:alnum:]_])(Paint)?[.](plain|attributes|colors)([^[:alnum:]_]|$)' \
    'Linger/Selector/WorldCode.lean' \
  && [ "$(printf '%s\n' "$chooser_frames" | grep -c ' loaded paint$')" -eq 3 ] \
  && [ -z "$(printf '%s\n' "$chooser_frames" | grep -v ' loaded paint$')" ] \
  || fail "the chooser paints a frame in a paint other than the one Paint.of gives of what it read"
[ "$(code_count 'getEnv "TERM"' 'Linger/*' 'packages/*')" -eq 3 ] \
  || fail "TERM is read other than once for each of ls, the chooser and an attach, into Env.escapes"
[ "$(code_count 'getEnv "NO_COLOR"' 'Linger/*' 'packages/*')" -eq 2 ] \
  || fail "NO_COLOR is read other than once for each of ls and the chooser, into Env.withColor"
# Discovery keeps bounded ownership until completion. Remote signal handlers
# are installed before spawning the transports' isolated groups, so cancelling the chooser
# reaches those groups through its listing helper, and a signal that came before they stop, even
# while the groups are retired, ends the listing with that signal's answer. Each host's listing
# runs its `serve` through its transport (`Remote.argv`), which takes the lines `Serve.remote`'s
# lines writes for `sessions/list` and whose answer `Serve.remote`'s heard reads (`one_request`), of
# what linger keeps of the lines its `serve` writes, read as they come, each up to `hostLineCap`
# (`Remote.kept`); a host that refused `serve` lists nothing, as one that does not answer, of which
# linger keeps what its transport wrote on standard error, or why it could not start. The deadline
# ends the wait, not the answers: once it passes, a command that ended by itself answers once its
# group is retired (`Command.Feeding.finish`), as a polled one does.
# Linger.Target.Suites.Remote checks output order, the job limit, shared deadlines, answers that
# came before the deadline, descendant cleanup and the signal's ending, and the perf suite the
# overlap, slot reuse and cancellation's speed. `ls` lists its local rows on a thread of its own,
# beside its hosts', once one can start, and else first (`Os.Shell.dedicated`); a listing's local
# info conversations run in the listing's own thread, `localQueryLimit` at a time, polled together
# with the set frozen for each round, each read as one conversation reads it (`Reading.look`), and
# every connection opened is closed, even on error (`queryInfos`).
for tie in \
  'for signal in [[]Std[.]Async[.]Signal[.]sigterm, [.]sigint, [.]sighup[]] do let waiter ← Std[.]Async[.]Signal[.]Waiter[.]mk signal true try let task ← waiter[.]wait signals[.]modify [(]·[.]push [(]waiter, task[)][)] catch e => waiter[.]stop throw e let deadline := [(]← monotonicMs[)] [+] remoteQueryTimeoutMs' \
  'while next < hosts[.]size [|][|] ![(]← jobs[.]get[)][.]isEmpty do if let some signal[[:space:]]*← [(][{] waiters := ← signals[.]get [}] : Os[.]Shell[.]Watched[)][.]came then return [.]error signal if [(]← monotonicMs[)] ≥ deadline then break' \
  'while next < hosts[.]size && [(]← jobs[.]get[)][.]size < remoteQueryLimit && [(]← monotonicMs[)] < deadline do' \
  'if let cmd :: args := Linger[.]Target[.]Remote[.]argv hosts[[]index[]]![.]2 then pending[.]set [(]some [(]← Command[.]startFeeding cmd args[.]toArray [(]Linger[.]App[.]Serve[.]remote[.]lines client "sessions/list" [(]Serve[.]Listed[.]json [{] names[?] := none [}][)][)][.]toUTF8 Remote[.]kept[)][)]' \
  'let messages := output[.]stdout let silent := Listed[.]silent [(]Remote[.]errorLines output[.]stderr[)] match Linger[.]App[.]Serve[.]remote[.]heard messages output[.]exitCode with [|] [.]answered [.]done shows => [(]shows[.]records[?][.]map [.]records[)][.]getD silent [|] [.]refused => [.]refused [|] _ => if Serve[.]Remote[.]unwelcomed messages then [.]unwelcomed else silent' \
  'let mut outputs : Array Listed := Array[.]replicate hosts[.]size [(][.]silent [[][]][)]' \
  'catch err => outputs := outputs[.]set! index [(][.]silent [(]Remote[.]errorLines [(]toString err[)][)][)]' \
  'if let some output[[:space:]]*← Command[.]Feeding[.]poll pending then outputs := outputs[.]set! index [(]listedOf output[)]' \
  'for [(]index, pending[)] in ← jobs[.]get do try if let some output[[:space:]]*← Command[.]Feeding[.]finish pending then outputs := outputs[.]set! index [(]listedOf output[)] catch _ => pure [(][)] pure outputs' \
  'finally for [(]_, pending[)] in ← jobs[.]get do try Command[.]Feeding[.]stop pending catch _ => pure [(][)] for [(]waiter, _[)] in ← signals[.]get do waiter[.]stop if let some signal[[:space:]]*← [(][{] waiters := ← signals[.]get [}] : Os[.]Shell[.]Watched[)][.]came then return [.]error signal return [.]ok listed' \
  'let listing := localRows [(]reach := reachWord[)] match ← [(]Os[.]Shell[.]dedicated "the listing of local sessions" listing[)][.]toBaseIO with [|] [.]error _ => let locals ← listing pure [(]locals, ← listRemotes env[.]client remotes[.]toArray[)] [|] [.]ok task => try let remote ← listRemotes env[.]client remotes[.]toArray let locals ← IO[.]ofExcept [(]← IO[.]wait task[)] pure [(]locals, remote[)] finally discard <[|] IO[.]wait task'; do
  flat_has "$cli_code" "$tie" \
    || fail "discovery lost its bounded task or process ownership: $tie"
done
for tie in \
  'while asking[.]size < localQueryLimit && [(]← monotonicMs[)] < deadline do' \
  'let due := if asking[.]size < localQueryLimit then again[.]map [(]·[.]2[)] else [[][]] let fds := asking[.]map [(]·[.]fd[)] let left := due[.]foldl min deadline - now let revs ← poll fds [(]fds[.]map fun _ => POLLIN[)] [(]Int32[.]ofNat [(]min 0x7FFFFFFF left[)][)]' \
  'asking := still held[.]set [(]still[.]map [(]·[.]fd[)][)] for fd in ended do close fd return results finally for fd in ← held[.]get do close fd'; do
  flat_has "$inventory_code" "$tie" \
    || fail "discovery lost its bounded task or process ownership: $tie"
done
code_grep '^[[:space:]]+let connected ← unixConnect path true$' Linger/Session/WorldCode/Client.lean >/dev/null \
  || fail "status connect lost its nonblocking boundary"

# Title writes use the bounded, control-free encoder and the terminal's parser alone
# (`Terminal.Vt.Parser`, `parser_agrees`). Observe raw application bytes only, reassert
# repeated OSC titles, and defer every injected title until the parser and UTF-8 decoder are
# idle. A title shows what the daemon last told of its session's saves in the attention's room
# (`Title.attention`, `saves_shown`).
# Attention is sampled in the client's process, on the attach's one sampler, a thread it starts
# before its terminal is raw (`Sampler.start`), one sample at a time, and the sampler is joined
# after the socket closes; a sample's notifications are written
# only between the program's sequences, and tell only of an ask that began after the client asked
# to attach, by the time it took just before it asked (`views_stable`), of the clock the daemon
# that dated the ask read too (`before_attach_untold`, over the world claim `Clock.Shared`, which
# its check and the attach suite test).
# Linger.Display.Suites.Title checks that an idle client reaps no children and that detach joins a
# held sample.
# The handback is `Terminal.Render.leaveFrom` of whether the observer last saw the terminal between
# the program's sequences and characters, through a reference the loop sets, since a `finally` sees
# no `let mut` the loop changes: no prefix of it changes the title (`leave_titles_last`). Its tab
# stops are for the width the client last read of its terminal, through another (`lastWidth`).
# Linger.Session.Suites.Attach detaches from inside a title the program left unfinished. The first
# connection's `attach` waits in the client's outbox until the loop writes it, once the terminal is
# raw and the client read its clock.
for tie in \
  'let mut observer := Terminal[.]Vt[.]Parser[.]of [(]Terminal[.]Vt[.]Vt[.]init 1 1[)]' \
  'while !leaving do if let some s := sampler then if outstanding then if let some made[[:space:]]*← s[.]take then outstanding := false let fresh ← match made with [|] [.]ok sampled => previous := some sampled[.]statuses known := sampled[.]known alerts := [(]alerts [+][+] sampled[.]alerts[)][.]take alertCap pure sampled[.]summary [|] [.]error _ => pure [(]String[.]singleton [(]Linger[.]Display[.]status[.]icon [.]unknown[)][)] titleDirty := titleDirty [|][|] fresh != summary summary := fresh nextSummary := [(]← monotonicMs[)] [+] 1000 if !outstanding && [(]← monotonicMs[)] ≥ nextSummary then s[.]ask since previous known outstanding := true if view[.]isNone then match ← again[.]view with [|] [.]ok fd => opened[.]modify [(]fd :: ·[)] view := some fd lastSize ← winsizeGet stdinFd dec := Linger[.]Session[.]wire[.]start outbox := Outbox[.]add [{][}] [(][.]attach mode lastSize[.]1 lastSize[.]2[)] whole := false [|] [.]error failure => unless queued failure do result := [.]lost "connection lost" break let room := Linger[.]Session[.]process[.]attachRoom [(]outbox[.]held [+] keys[.]held[)] if room == 0 then heldBack[.]set true let reads := if room == 0 then 0 else POLLIN let events [(]o : Outbox[)] := if o[.]frames[.]isEmpty then POLLIN else POLLIN [|][|][|] POLLOUT let trying := view[.]isNone [|][|] letIn && !readOnly && typing matches [.]waits let fds := #[[]stdinFd, view[.]getD closedFd, typing[.]fd[.]getD closedFd[]] let evts := #[[]reads, events outbox, events keys[]] let revs ← poll fds evts [(]if trying then Int32[.]ofNat askAgainMs else 200[)]' \
  'writeAll stdoutFd [(]ByteArray[.]mk shown[.]toArray[)] observer := observer[.]feed shown atEdge[.]set observer[.]atBoundary receivedOutput := true' \
  'let atEdge ← IO[.]mkRef true try' \
  'let lastWidth ← IO[.]mkRef cols[.]toNat let saved ← termRaw stdinFd' \
  'let size ← winsizeGet stdinFd lastWidth[.]set size[.]1[.]toNat if size != lastSize && !readOnly && room != 0 && view[.]isSome then' \
  'if receivedOutput && titleDirty && !leaving then let title := Linger[.]Display[.]listing[.]compose name observer[.]windowTitle [(]Linger[.]Display[.]listing[.]attention summary saves[.]1 saves[.]2[)] Terminal[.]Title[.]maxChars let bytes := Terminal[.]Title[.]update observer title if !bytes[.]isEmpty then writeAll stdoutFd [(]ByteArray[.]mk bytes[.]toArray[)] titleDirty := false' \
  'try let leave := Terminal[.]Render[.]leaveFrom [(]← atEdge[.]get[)] [(]← lastWidth[.]get[)] writeAll stdoutFd [(]ByteArray[.]mk leave[.]toArray[)] finally try if ← heldBack[.]get then let held ← drained [(][(]← monotonicMs[)] [+] Linger[.]Session[.]process[.]replyMs[)] untaken[.]modify [(]· [+] held[)] finally termRestore stdinFd saved let told ← untaken[.]get if told > 0 then unsent told return result finally for fd in ← opened[.]get do close fd' \
  'if !alerts[.]isEmpty && observer[.]atBoundary && !leaving then for alert in alerts do writeAll stdoutFd [(]ByteArray[.]mk alert[.]toArray[)] alerts := [[][]]' \
  'let mut outbox := Outbox[.]add [{][}] [(][.]attach mode cols rows[)] let mut whole := false let mut futile := 0' \
  'let since ← monotonicMs while !leaving do' \
  'if let some fd := view then outbox := [(]← outbox[.]push fd[)][.]1' \
  'def attach [(]name : String[)] [(]fd : UInt32[)] [(]again : Reaches[)] [(]sample : Nat → Option [(]List [(]String × Linger[.]Display[.]Status[.]Attention[)][)] → List [(]String × Nat[)] → IO Sample[)] [(]readOnly : Bool := false[)] [(]unsent : Nat → IO Unit := fun _ => pure [(][)][)] : IO Outcome := do let sampler ← Sampler[.]start sample try converse name fd again sampler readOnly unsent finally if let some s := sampler then s[.]stop' \
  'let loop : IO Unit := do repeat let asked ← state[.]atomicallyOnce wake [(]do return [(]← get[)][.]done [|][|] [(]← get[)][.]asked[.]isSome[)] do let now ← get set [{] now with asked := none [}] return if now[.]done then none else now[.]asked let some [(]since, previous, known[)] := asked [|] return let made ← [(]sample since previous known[)][.]toBaseIO state[.]atomically [(]modify fun now => [{] now with given := some made [}][)] match ← [(]Os[.]Shell[.]dedicated "the attach'\''s sampler" loop[)][.]toBaseIO with'; do
  flat_has "$client_code" "$tie" \
    || fail "attached title lost its observer, sampler or handback contract: $tie"
done
# SIGTERM, SIGHUP and SIGINT (`Os.Shell.handbackSignals`) end an attach, and a view of a saved
# session, as a detach does: they are caught before raw mode, the next poll round leaves the
# loop, so the terminal is handed back on the same path, and the answer is the first that came,
# even during the handback (`Os.Shell.watching`). Linger.Session.Suites.Attach sends each.
for tie in \
  'try watching handbackSignals Outcome[.]stopped fun stops => do let detachEnabled' \
  'let revs ← poll fds evts [(]if trying then Int32[.]ofNat askAgainMs else 200[)] if let some signal[[:space:]]*← stops[.]came then result := [.]stopped signal leaving := true continue' \
  'IO Outcome := watching handbackSignals Outcome[.]stopped fun stops => do let lastWidth ← IO[.]mkRef 0 let saved ← termRaw stdinFd let sizes ← resizes try' \
  'let ready ← poll fds events 200 if let some signal[[:space:]]*← stops[.]came then return [.]stopped signal'; do
  flat_has "$client_code" "$tie" \
    || fail "an attached client ends on a signal other than as a detach does: $tie"
done
# The attach client starts no process but its terminal's `/bin/stty`, through `Os.Shell.termRaw`,
# at its start, before its terminal is raw, and hands its terminal back through tcsetattr(3)
# (`Os.Shell.termRestore`), which starts no process and no thread: it samples title attention in
# its own process. Once its terminal is raw, the attach starts no thread either: `converse` starts
# none, its sampler's thread having started before it (`Sampler.start`), so that an attach whose
# process can start none, as under a limit of processes, still detaches and hands its terminal back
# (Linger.Session.Suites.Attach), where a task's thread that cannot start would end the process
# with the terminal raw. A view of a saved session starts none either.
converse_code="$(printf '%s\n' "$client_code" | sed -n 's/.*private def converse \(.*\)[/]-- Interactive attach to the session .*/\1/p')"
view_code="$(printf '%s\n' "$client_code" | sed -n 's/.*\(def viewSaved .*\)[/]-- What one attention sample tells.*/\1/p')"
[ -n "$converse_code" ] && [ -n "$view_code" ] \
  || fail "the attach's conversation (converse) or a saved view (viewSaved) is not where the gate reads it"
! printf '%s\n' "$converse_code" "$view_code" \
    | grep -Eq 'IO[.]asTask|Task[.]spawn|dedicated|Sampler[.]start|Tool[.]run|IO[.]Process' \
  || fail "an attach or a saved view starts a thread or a process once its terminal is raw"
# Every thread linger starts, a command's, the daemon's and `serve`'s, it starts once one can
# (`Os.Shell.dedicated`), since Lean's runtime ends the process when a task's thread cannot start,
# so that one that cannot start is told, never an abort: no program code starts a task, maps or
# binds one, nor runs what starts a thread inside it, as `IO.Process.output` and `IO.Process.run`
# start a reader of the child's standard output, but `dedicated` itself. The fallback of
# `Os.Shell.getuid`, `/usr/bin/id -ru`, starts no thread: it runs on pipes this process keeps,
# which it reads on its caller's thread (`idRu`).
starts="$(code_grep 'asTask|mapTask|bindTask|Task[.](spawn|map|bind)|Process[.](output|run)' \
    'Linger/*.lean' 'packages/*.lean' \
    ':!Linger/*/Suites/*' ':!packages/*/Suites/*' ':!Linger/*/WorldCode/Checks.lean' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
[ "$starts" = 'packages/os/Os/WorldCode.lean: IO.asTask act Task.Priority.dedicated' ] \
  && flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode.lean)" \
    'private def idRu : IO [(]Except String Nat[)] := do let piped ← match ← trySpawnPiped "/usr/bin/id" #[[]"-ru"[]] true with [|] [.]ok piped => pure piped [|] [.]error failure => return [.]error failure[.]why close piped[.]input' \
  || fail "linger starts a thread other than once one can (Os.Shell.dedicated): $starts"
# Only an attach, a view of a saved session and the chooser set a terminal raw.
[ "$(code_count 'termRaw stdinFd' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 3 ] \
  || fail "a terminal is set raw other than by an attach, a saved view or the chooser"
! code_grep 'IO[.]Process|Command[.]|spawnDetached|spawnPty|appPath' Linger/Session/WorldCode/Client.lean \
  || fail "the attach client starts a process other than its terminal's stty; it samples title attention in its own process"
[ "$(code_count 'observer := observer[.]feed shown$' Linger/Session/WorldCode/Client.lean)" -eq 1 ] \
  && [ "$(code_count 'observer := observer[.]feed' Linger/Session/WorldCode/Client.lean)" -eq 2 ] \
  || fail "title observer must consume application output, and the CAN that ends what a lost connection cut, each exactly once"
[ "$(code_count '(^|[[:space:]])observer([[:space:]]+:[^=]*)?[[:space:]]*(:=|←)' Linger/Session/WorldCode/Client.lean)" -eq 3 ] \
  || fail "title observer may only initialize once and consume what its terminal is written"
awk '
  /receivedOutput := true/ { output = 1; next }
  output && /^[[:space:]]*--/ { next }
  output { if ($0 !~ /^[[:space:]]*titleDirty := true$/) bad = 1; output = 0; checked++ }
  END { exit (checked != 1 || bad) }
' Linger/Session/WorldCode/Client.lean \
  || fail "repeated application titles no longer trigger reassertion"
# What a person types at an attach goes on a line of its own to the session's keyboard, which a
# read-only attach never opens, and in frames on its connection only where nothing listens there
# (`Process.again`). A connection that ended inside a sequence of the program's leaves the terminal
# there, which CAN ends before the next one's repaint (`feed_cancels`).
# Linger.Session.Suites.Keyboard stops and kills workers under a person's attach, and plays a
# session that loses its clients' connections.
for tie in \
  'private def Reaches[.]typing [(]again : Reaches[)] : IO [(]Option Typing[)] := do match ← again[.]line with [|] [.]ok fd => return some [(][.]line fd [.]empty[)] [|] [.]error failure => return if queued failure then none else some [.]frames' \
  'if !readOnly && typing matches [.]waits && [(]letIn [|][|] leaving && !keys[.]frames[.]isEmpty[)] then if let some way[[:space:]]*← again[.]typing then typing := way if let some fd := way[.]fd then opened[.]modify [(]fd :: ·[)] else outbox := outbox[.]frame keys keys := [{][}]' \
  'writeAll stdoutFd [(]ByteArray[.]mk #[[]0x18[]][)] observer := observer[.]feed [[]0x18[]] atEdge[.]set observer[.]atBoundary'; do
  flat_has "$client_code" "$tie" \
    || fail "an attach types other than on a line to the keyboard, or in frames where there is none, or its next repaint goes on with a sequence its last connection cut: $tie"
done
