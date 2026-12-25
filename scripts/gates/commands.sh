# All session verbs consume the same exact target parser. Fuzzy matching stays
# in the interactive picker. A remote verb runs `linger serve` on its host, through the transport
# the remotes file gives it or else ssh (`Remote.transportFor`), with nothing after the transport's
# command but `linger serve` (`Remote.argv`), and calls there the request it performs
# (`Serve.remote`'s call, `one_request`) as JSON-RPC on the transport's standard input, so no word of
# it reaches a shell; what the command finds and shows is what the host answered, but a send whose
# host's `send` answers `done` whatever its daemon dropped finds that it cannot tell what reached
# the session, and says so (`Serve.Remote.sendUncounted`, `Serve.Remote.sendUnconfirmed`). An
# attach goes through a bridge to the host's `session/attach`, on which the attach client
# converses as with a daemon (`subscriptions_exact`).
! code_grep '(^|[^A-Za-z0-9_.])Fuzzy[.]|Name[.]sanitize' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean Linger/Session/WorldCode/Client.lean \
  || fail "noninteractive command lookup must not fuzzy-match or rewrite a name"
code_grep '^[[:space:]]+Linger[.]Target[.]Remote[.]targetValid target = true ∧ target ∉ candidates := by$' Linger/Selector/Proofs/Picker.lean >/dev/null \
  || fail "selector creation and command arguments no longer share the target grammar"
# `withSession` and `withNew` are `withTarget`, their local action given the session the name
# leads to (`Names.find`, `Names.claim`), and every verb on a target goes through one of them, its
# request with it, which a remote target's host performs (`remoteRequest`). A new session's name is
# clean text (`Linger.Target.Name.fresh`, cli_orthogonal): `withNew` claims an ID, its one
# `Names.claim`, for no other name, lets its claim go and drops the ID once an action that began
# no request of it ends (`Names.dropOwn`), and leads one only to a session that is there
# (`present`), and a rename takes no other name as its new one.
[ "$(code_count 'Names[.]claim' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  || fail "a session is given an ID outside withNew, which gives one only to a fresh name"
for tie in \
  'withTarget env request target fun name => do if [(]Linger[.]Target[.]Name[.]fresh name[)][.]isNone then match ← findNamed env name with [|] [.]ok [(]some s[)] => if ← present env s then localAction s else return [{] found := ← invalidTarget env [}] [|] [.]ok none => return [{] found := ← invalidTarget env [}] [|] [.]error found => return [{] found [}] else match ← findNamed env name with [|] [.]ok [(]some s[)] => localAction s [|] [.]error found => return [{] found [}] [|] [.]ok none => let s ← Names[.]claim name try localAction s finally if ← s[.]letGo then Names[.]dropOwn s[.]id' \
  'let valid := [(]Linger[.]Target[.]Name[.]fresh new[)][.]isSome' \
  '[|] [.]attach _ target _, [.]attach mode command => if mode == [.]readOnly then withSession env request target fun s => reply [(]cmdAttach env s mode command[)] else withNew env request target fun s => reply [(]cmdAttach env s mode command[)]' \
  '[|] [.]start target _ _, [.]start program args => withNew env request target fun s => reply [(]cmdStart env s [(]program :: args[)][)]' \
  '[|] [.]resume target, [.]resume => withSession env request target fun s => reply [(]cmdResume env s[)]' \
  '[|] [.]send target [(][.]text _[)], [.]deliver bytes => withSession env request target fun s => reply [(]requireLiveSend env s [(][.]deliver bytes[)] bytes[)]' \
  '[|] some bytes => withSession env request target fun s => reply [(]requireLiveSend env s [.]pipe bytes[.]toList[)]' \
  '[|] none => withSession env request target fun s => reply [(]cmdSendStdin env s[)]' \
  '[|] [.]detach target, [.]ask m => withSession env request target fun s => reply [(]requireLive env s m[)]' \
  '[|] [.]kill target, [.]ask m => withSession env request target fun s => reply [(]cmdKill env m s[)]' \
  '[|] [.]rename target _, [.]rename new => withTarget env request target fun name => reply [(]cmdRename env new name[)]' \
  '[|] [.]capture history target, [.]ask m => withSession env request target fun s => cmdRead env s m [(]if history then Terminal[.]Render[.]history else Terminal[.]Render[.]screenText[)]' \
  '[|] [.]resize target _ _, [.]ask m => withSession env request target fun s => reply [(]requireLive env s m[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "session command bypassed the common exact target boundary: $tie"
done
# A command finds the session a local name leads to only through `findNamed`, which refuses a name
# whose entry a read of the names directory tells nothing of, as every command refuses it: it says
# which entry and why, in the words `Client.Policy.unresolved` gives (`unread_refused`,
# `unloaded_told`), finds their answer and changes nothing, so that no command takes such a name
# for one that leads nowhere; rename reads its names once, holding the names lock, and refuses
# either name so. The identity suite refuses an empty entry and one whose read fails for every
# command that takes a name, `attach` and `serve`'s screen among them.
flat_has "$cli_code" 'private def findNamed [(]env : Env[)] [(]name : String[)] : IO [(]Except Found [(]Option Names[.]Ref[)][)] := do match ← Names[.]find name with [|] [.]ok found => return [.]ok found [|] [.]error why => return [.]error [(]← unresolvedFound env name why[)]' \
  && flat_has "$cli_code" 'IO Found := do let [(]answer, text[)] := Linger[.]App[.]client[.]unresolved name [(]← Paths[.]stateDir[)] why say env text return recoveryFound answer' \
  && flat_has "$cli_code" 'if let some [(]name, why[)]← unresolved[.]get then return ← unresolvedFound env name why' \
  && [ "$(code_count 'Names[.]find[[:space:]]' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*')" -eq 1 ] \
  || fail "a command finds the session a name leads to other than through findNamed, which refuses a name whose entry a read of the names directory tells nothing of (unread_refused)"
# A send, of text or of `session/send`'s bytes, and `send -` first ask the daemon its wire level, an
# `info` request, on the connection they then write on, and write nothing until it said that it
# speaks this linger's, as `reachOn` reaches it, having first handed an older daemon over to this
# binary (`upgrade_continues`), and say what they heard otherwise (`unreached`): a daemon that
# answers no `info` within `replySilenceMs`, as a stopped one, is sent nothing, and one of another
# level, which may tell no drop, is refused. Then a
# send writes its frames and their fence, an `info` request, and `send -` each read's frames and
# their fence, at once, on that connection: a daemon writes the `done` that ends an `info`'s answer
# only once it stepped every frame before it (`Framer.run_stream`), having told first how many bytes
# of the connection's input it dropped, and steps frames and their fence that one read brings in one
# round, before any ending the frames bring about, as an `exit` does its shell's. A send answers and
# says as linger's client decides of what it heard (`Linger.App.client.send`,
# `Linger.App.client.sendSays`, `answers_true`): done only once the `done` of its every fence came
# and the daemon told it that it dropped nothing, `send -`'s counted as they come, with the most drop
# told. Each write waits for the daemon to take its bytes, and each `done` for the daemon to say it,
# at most `replySilenceMs` of silence, after which the send answers that what it wrote may or may not
# have reached the session. A daemon that goes, or a session that ends, before `send -`'s stdin
# does, once every fence was answered, leaves the verdict to stdin's next event: done at its end and
# not done at a byte more, whichever of the two endings came first. A send to a name no daemon
# answers for, or to a daemon whose `info` says that its session ended, writes nothing and answers
# that no session has the name, for both alike (`Send.Heard.gone`, `Send.Heard.ended`).
# Linger.Session.Suites.Robust sends text and standard input to a stopped daemon and to one whose
# program reads none of it, Linger.Session.Suites.Attach to daemons of other levels, to one that
# answers nothing and to one that answers its level and then nothing, and
# Linger.Session.Suites.Agent an `exit` that ends a session's shell before stdin ends, and a byte
# more once its daemon was killed.
for tie in \
  'def writeWithin [(]fd : UInt32[)] [(]bytes : ByteArray[)] [(]silenceMs : Int32 := replySilenceMs[)] : IO [(]Option [(]Drained × Bool[)][)] := do' \
  '[|] [.]await => let revs ← poll #[[]fd[]] #[[]POLLOUT[]] silenceMs if revs[[]0[]]! == 0 then return some [(][.]silent, off > 0[)]' \
  '[|] [.]gone => return some [(][.]lost "connection lost", off > 0[)]' \
  'def fenced [(]ms : List Msg[)] : ByteArray := ByteArray[.]mk [(][(]ms [+][+] [[]Msg[.]info[]][)][.]flatMap Linger[.]Session[.]wire[.]encode[)][.]toArray' \
  'if fences == 0 then return [(][.]done, dropped[)] let told ← IO[.]mkRef dropped let ended ← drainReplies fd true [(]fun _ => pure [(][)][)] silenceMs dec fences fun bytes => told[.]modify [(]max · bytes[.]toNat[)] return [(]ended, ← told[.]get[)]' \
  '[|] [.]done => if untilDone then left := left - 1 if left == 0 then return [.]done' \
  '[|] [.]dropped bytes => told bytes'; do
  flat_has "$client_code" "$tie" \
    || fail "a send no longer awaits, within replySilenceMs, the done of the fence written with its frames, and the drops its daemon tells: $tie"
done
for tie in \
  'private def unreached [(]name : String[)] : Reached → Linger[.]App[.]Send[.]Heard [|] [.]refused fields => [.]cut 0 [(]Linger[.]App[.]client[.]refusal name fields[)] [|] [.]unheard why silent => if silent then [.]unanswered else [.]cut 0 s!"session .[{]name[}]. did not say which wire level it speaks [(][{]why[}][)]" [|] [.]spoken [.][.] => [.]unanswered [|] [.]unconnected => [.]unanswered [|] [.]gone => [.]gone' \
  '[|] [.]silent => if total == 0 then [.]unanswered else [.]cut dropped [(]sendWhy name [.]silent[)] [|] ended => [.]cut dropped [(]sendWhy name ended[)]' \
  'setNonblock fd if let some [(]ended, wrote[)][[:space:]]*← Client[.]writeWithin fd bytes then return if wrote then [.]unconfirmed 0 [(]sendWhy name ended[)] else unwritten name 0 0 ended match ← Client[.]confirmed fd Linger[.]Session[.]wire[.]start 1 with [|] [(][.]done, dropped[)] => return [.]confirmed dropped [|] [(]ended, dropped[)] => return [.]unconfirmed dropped [(]sendWhy name ended[)]' \
  'for line in Linger[.]App[.]client[.]sendSays name total heard do say env line return Linger[.]App[.]client[.]send heard' \
  'match ← Client[.]dial s[.]id with [|] [.]error [.]late => sent env s[.]name bytes[.]length [.]unanswered [|] [.]error _ => sent env s[.]name bytes[.]length [.]gone [|] [.]ok fd => match ← reachOn env s act fd with [|] [.]spoken fd fields => try if endedIn fields then sent env s[.]name bytes[.]length [.]ended else sent env s[.]name bytes[.]length [(]← sendOn s[.]name fd [(]Client[.]fenced [(]Linger[.]Session[.]wire[.]inputFrames bytes[)][)][)] finally close fd [|] other => sent env s[.]name bytes[.]length [(]unreached s[.]name other[)]' \
  'let fd ← match ← Client[.]dial s[.]id with [|] [.]ok fd => pure fd [|] [.]error [.]late => return ← sent env s[.]name 0 [.]unanswered [|] [.]error _ => return ← sent env s[.]name 0 [.]gone match ← reachOn env s [.]pipe fd with [|] [.]spoken fd fields => if endedIn fields then try sent env s[.]name 0 [.]ended finally close fd else pipeOn env s fd [|] other => sent env s[.]name 0 [(]unreached s[.]name other[)]' \
  'private def endedIn [(]info : List [(]String × String[)][)] : Bool := Linger[.]Session[.]process[.]heard [(][.]answered info[)] == some [.]ended' \
  'pipeOn [(]env : Env[)] [(]s : Names[.]Ref[)] [(]fd : UInt32[)] : IO Found := do try setNonblock fd let mut dec : Linger[.]Session[.]Wire[.]Decoder := Linger[.]Session[.]wire[.]start' \
  '[|] [.]done => awaited := awaited - 1 [|] [.]dropped bytes => dropped := max dropped bytes[.]toNat' \
  'if let some [(]ended, wrote[)][[:space:]]*← Client[.]writeWithin fd fence then return ← sent env s[.]name [(]if wrote then total [+] bs[.]size else total[)] [(]if wrote [|][|] awaited != 0 then [.]unconfirmed dropped [(]sendWhy s[.]name ended[)] else unwritten s[.]name total dropped ended[)] awaited := awaited [+] 1 total := total [+] bs[.]size' \
  'let [(]ended, told[)] ← Client[.]confirmed fd dec awaited [(]dropped := dropped[)] sent env s[.]name total [(]match ended with [|] [.]done => [.]confirmed told [|] ended => [.]unconfirmed told [(]sendWhy s[.]name ended[)][)] finally close fd' \
  'private def whenGone [(]name : String[)] [(]awaited dropped : Nat[)] [(]why : Client[.]Drained[)] : IO Linger[.]App[.]Send[.]Heard := if awaited == 0 then stdinDecides dropped [(]sendWhy name why[)] else pure [(][.]unconfirmed dropped [(]sendWhy name why[)][)]' \
  'match ← read stdinFd 65536 with [|] none => return [.]confirmed dropped [|] some bs => if !bs[.]isEmpty then return [.]cut dropped why return [.]cut dropped why' \
  'match received with [|] none => return ← sent env s[.]name total [(]← whenGone s[.]name awaited dropped [(][.]lost "connection lost"[)][)]' \
  'if Linger[.]Session[.]wire[.]failed dec then return ← sent env s[.]name total [(]← whenGone s[.]name awaited dropped [(][.]lost "invalid response from daemon"[)][)]' \
  '[|] [.]err msg => return ← sent env s[.]name total [(]← whenGone s[.]name awaited dropped [(][.]refused [(]Client[.]replyText "request refused" msg[)][)][)]' \
  '[|] [.]ended outcome => return ← sent env s[.]name total [(]← whenGone s[.]name awaited dropped [(][.]exited [(][.]outcome outcome[)][)][)]' \
  '[|] [.]exited status => return ← sent env s[.]name total [(]← whenGone s[.]name awaited dropped [(][.]exited [(][.]status status[)][)][)]' \
  '[|] [.]saved signal => return ← sent env s[.]name total [(]← whenGone s[.]name awaited dropped [(][.]exited [(][.]saved signal[)][)][)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "a send answers or says other than as Linger.App.client decides of its daemon's level and of the done of each fence written with its frames: $tie"
done
# Every send and `send -` asks its daemon's level first: one connection each, through `reachOn`.
[ "$(code_count 'match ← reachOn env s (act|[.]pipe) fd with' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  && [ "$(code_count 'Client[.]writeWithin' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  || fail "a send writes on a connection whose daemon's level it did not ask first (reachOn)"
# A command line reaches its operation only through its request (`cli_one_meaning`): the session CLI
# reads it as `cli.top` says (`Entry.top`, cli_orthogonal), the request `Api.parse` makes of it or
# help, the version or a usage error; `Api.parse` looks up its first word in the command table and
# reads the rest as that row's command line, its options in the row's order and each at most once,
# then its operands, after `--` or not (`Api.readLine`), and that line as its `Op`'s request
# (`Api.ofLine`), `Api.perform` takes the transition `Api.plan` gives the request, and
# the exit status is `Api.answer`'s, each through the command line's bundle, `Linger.App.cli`; no
# pattern of its own names a command word, which would be a second spelling no headline sees. What
# a reply does once it is shown (`Reply.after`), a listing of every session's sweep, runs once its
# rows are rendered, in the namespace of its request wherever its caller runs it (`afterIn`).
for tie in \
  'let top := Linger[.]App[.]cli[.]top args match top, top[.]told with [|] [.]request request, _ =>' \
  'let reply ← Linger[.]App[.]Api[.]perform env request render request reply[.]shown reply[.]after return Linger[.]App[.]cli[.]answer reply[.]found' \
  'def parse : List String → Option Request [|] word :: args => [(]Commands[.]lookup word[)][.]bind fun command => [(]readLine command args[)][.]bind fun line => ofLine command[.]op line [|] [[][]] => none' \
  'afterIn env <[$]> Paths[.]withDirs env[.]dirs do try match request, Linger[.]App[.]cli[.]plan request with' \
  'private def afterIn [(]env : Env[)] [(]reply : Reply[)] : Reply := [{] reply with after := Paths[.]withDirs env[.]dirs do try reply[.]after catch err => say env err[.]toString [}]'; do
  flat_has "$cli_code" "$tie" \
    || fail "the session CLI no longer reaches its operation through Linger.App.cli's parse and plan and Api.perform: $tie"
done
! code_grep '^[[:space:]]*[|] [[]?"[a-z][a-z-]*"' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  || fail "a command word is matched outside the command table (Commands.lookup)"
# `ls NAME` shows of a local name what the command line's client does with what it found of it
# (`named_as_listed`), through the bundle (`Linger.App.client.named`): the row the listing of every
# session gives the name, the row of how the last session to hold it ended, or an answer, and a
# name another process holds is what `namedHeard` hands the bundle as held only once the listing,
# asked again, still gives it no row. The program names the bundle's part only through the bundle.
for tie in \
  'match ← namedHeard env rows target[.]name with [|] [.]error refusal => found := Linger[.]App[.]cli[.]worse found refusal [|] [.]ok [(]heard, why[)] => match Linger[.]App[.]client[.]named target[.]name heard with [|] [.]lists row => shown := shown [+][+] [[]row[]] [|] [.]answer [.]missing =>' \
  'let again ← localRows [(]reach := reachWord[)] [(]only := some [[]name[]][)] match again[.]find[?] [(]·[.]lookup "name" == some name[)] with [|] some row => return [.]ok [(][.]listed row, ""[)] [|] none => return [.]ok [(][.]held, why[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "ls NAME shows a local name or answers for it other than as Linger.App.client.named decides, which named_as_listed states: $tie"
done
# A listing of every session tells what its sweep read and did (`Names.Told`), a line each, through
# its command's `tell`: each entry its re-links placed, in `Recovery.relinked`'s words; each session
# whose records it keeps though no name leads to it and that it cannot re-link, in
# `Recovery.orphaned`'s; each write that failed, in `Recovery.writeFailed`'s, and the writes it did
# not start, in `Recovery.writesLeft`'s; and each names entry it could not read, in the words a
# command that names it says (`Client.Policy.unresolved`). Only the command line tells them, on its
# standard error, once its rows are shown, and its answer stays as it is; `serve` tells none. The
# identity suite reads the lines and a whole read's silence.
flat_has "$cli_code" 'private def tellSwept [(]env : Env[)] [(]told : Names[.]Told[)] : IO Unit := do let state ← Paths[.]stateDir for [(]name, id[)] in told[.]relinked do env[.]tell [{] text := Linger[.]App[.]Recovery[.]relinked name id state [}] for id in told[.]orphans do env[.]tell [{] text := Linger[.]App[.]Recovery[.]orphaned id state [}] for [(]write, why[)] in told[.]failed do env[.]tell [{] text := Linger[.]App[.]Recovery[.]writeFailed write state why [}] unless told[.]left[.]isEmpty do env[.]tell [{] text := Linger[.]App[.]Recovery[.]writesLeft told[.]left [}] for [(]name, why[)] in told[.]unread do env[.]tell [{] text := [(]Linger[.]App[.]client[.]unresolved name state why[)][.]2 [}]' \
  && flat_has "$cli_code" 'tell := fun said => IO[.]eprint [(]Linger[.]App[.]cli[.]render said[)],' \
  && [ "$(code_count 'tellSwept env' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])tell := ' Linger/App/WorldCode.lean)" -eq 2 ] \
  || fail "a listing tells what its sweep read and did other than through its command's tell, in the words of Recovery.relinked, Recovery.orphaned, Recovery.writeFailed, Recovery.writesLeft and Client.Policy.unresolved, or a command other than the command line's tells it"
! code_grep '(^|[^[:alnum:]_.])((Linger[.])?App[.])?Named[.]decide([^[:alnum:]_]|$)' \
    'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean' \
  || fail "the program decides what ls NAME shows by the name the bundle is built of: call it through Linger.App.client.named, which named_as_listed states"
# A command of several requests, `ls` of several names, answers the worse of their findings
# (`cli_one_meaning`), and a status read back, of a daemon's report of a program that did not
# start or of a listing that failed, gives the answer `signals_standard` states: each fold of
# `cmdListNamed` takes the worse through the command line's bundle (`Linger.App.cli.worse`), each
# read of a daemon's report, by `startStatus`, which an attach's `connectUpsert` reads its own
# through, and `resumeStatus`, reads through it (`failedFound`, `Linger.App.cli.ofCode`) and says
# the line the daemon reported (`toldLine`), the selector reads a failed listing's status with the
# reader `main` hands it, the bundle's, as roles.sh holds `main`, and the program names the spec's
# `Api.Found.worse` and `Os.Answer.ofCode` only in the bundle.
for tie in \
  'found := Linger[.]App[.]cli[.]worse found remote[.]found else match ← namedHeard env rows target[.]name with [|] [.]error refusal => found := Linger[.]App[.]cli[.]worse found refusal [|] [.]ok [(]heard, why[)] =>' \
  '[|] [.]answer [.]missing => found := Linger[.]App[.]cli[.]worse found [(]← noSession env target[.]name[)] [|] [.]answer answer => say env s!"no answer for .[{]target[.]name[}].: [{]why[}]" found := Linger[.]App[.]cli[.]worse found answer return [{] found, shown := [.]rows porcelain shown [}]' \
  'private def toldLine [(]env : Env[)] [(]line : List UInt8[)] [(]fallback : String[)] [(]found : Found[)] : IO Found := do say env [(]Client[.]replyText fallback line[)] return found' \
  'private def failedFound [(]status : UInt8[)] : Found := match Linger[.]App[.]cli[.]ofCode status[.]toUInt32 with [|] [.]notDone => [.]refused [|] _ => [.]unstarted status' \
  '[|] [.]notStarted, [.]told [(]some [(][.]failed status line[)][)] => toldLine env line s!"session .[{]s[.]name[}]. did not start: no reason" [(]failedFound status[)]' \
  '[|] [.]notStarted, [.]told [(]some [(][.]missing line[)][)] => toldLine env line s!"no session .[{]s[.]name[}]." [.]missing [|] [.]notStarted, [.]told [(]some [(][.]failed status line[)][)] => toldLine env line s!"session .[{]s[.]name[}]. did not resume: no reason" [(]failedFound status[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command's findings or a status read back bypass Linger.App.cli's worse and ofCode, which cli_one_meaning and signals_standard state: $tie"
done
[ "$(code_count 'failedFound status' Linger/App/WorldCode/Api.lean)" -eq 2 ] \
  && [ "$(code_count 'ofCode status' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  || fail "a status a daemon reported is read other than through failedFound, the command line's ofCode"
for tie in \
  'def run [(]executable : String[)] [(]nameOf : Lookup[)] [(]ofCode : UInt32 → Linger[.]Os[.]Answer[)] [(]list : Bool → Array String[)] [(]attach : String → Bool → Array String[)] [(]readOnly : Bool := false[)] : IO Linger[.]Os[.]Answer :=' \
  'if !stderr[.]isEmpty then IO[.]eprint stderr return ofCode status'; do
  flat_has "$picker_code" "$tie" \
    || fail "the selector reads a failed listing's status other than with the reader main hands it, Linger.App.cli.ofCode: $tie"
done
[ -z "$(code_grep '(^|[^[:alnum:]_])(Found[.]worse|Answer[.]ofCode)([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/App/CoreCode/Cli.lean')" ] \
  || fail "the program folds a command's findings or reads a status back outside Linger.App.cli, whose worse and ofCode cli_one_meaning and signals_standard state"
for tie in \
  'match Linger[.]Target[.]Remote[.]parseTarget target with [|] none => return [{] found := ← invalidTarget env [}] [|] some parsed =>' \
  'match parsed[.]host with [|] none => localAction parsed[.]name [|] some host => remoteRequest env request parsed[.]name host' \
  'let some targets := names[.]mapM Linger[.]Target[.]Remote[.]parseTarget [|] invalidTarget env let mut found : Found := [.]done' \
  'found ← match target[.]host with [|] none => waitNamed env m deadline target[.]name [|] some host => [(]·[.]found[)] <[$]> remoteRequest env [(][.]wait names[)] target[.]name host' \
  'let [(]heard, why[)] ← hear env s m silenceMs match Linger[.]App[.]client[.]wait deadline heldSince [(]← monotonicMs[)] heard with' \
  'heldSince := since if let some first := since then discard <[|] nap [(]first [+] Linger[.]App[.]client[.]heldNameMs[)] 20' \
  'let interactive := request[.]op == [.]attach && env[.]tty[.]isNone if interactive && [(]![(]← stdinIsTty[)] [|][|] ![(]← [(]← IO[.]getStdout[)][.]isTty[)][)] then' \
  'let transport := Linger[.]Target[.]Remote[.]transportFor [(]← remote[.]config[)] host match request, env[.]input with' \
  '[|] [.]attach readOnly _ command, _ => return [{] found := ← remoteAttach env remote transport readOnly name host command [}]' \
  '[|] [.]send _ [.]stdin, none => remoteReply env request host [(]← Linger[.]App[.]Remote[.]stream transport remote[.]terminal env[.]client name [(]read stdinFd 65536[)] Linger[.]App[.]Serve[.]remote[.]answerMs[)]' \
  '[|] _, input => match Linger[.]App[.]Serve[.]remote[.]call request name [(][(]input[.]map [(]·[.]toList[)][)][.]getD [[][]][)] with [|] some [(]method, params[)] => let told ← IO[.]mkRef false let pending : IO Unit := do if request[.]op == [.]kill [&][&] ![(]← told[.]get[)] then told[.]set true if let some text := Linger[.]App[.]client[.]killSays s!"[^"]*" [.]asked then env[.]tell [{] text [}] remoteReply env request host [(]← Linger[.]App[.]Remote[.]ask transport remote[.]terminal env[.]client method params Linger[.]App[.]Serve[.]remote[.]answerMs Linger[.]App[.]Serve[.]remote[.]deadMs pending[)]' \
  '[|] [.]answered answer shows => for line in Linger[.]App[.]Serve[.]remote[.]said host shows do say env line if let some build := Linger[.]App[.]Serve[.]remote[.]sendUncounted request asked[.]wrote answer then say env [(]Serve[.]Remote[.]sendUnconfirmed host build[)] return [{] found := [.]unknown [}] return [{] found := Linger[.]App[.]Serve[.]remote[.]found answer shows, shown := remoteShown request host shows [}]' \
  '[|] [.]refused => say env [(]remoteRefusal host[)] return [{] found := [.]refused [}]' \
  '[|] [.]silent => if asked[.]unwelcomed then say env [(]remoteUnwelcomed host[)] return [{] found := [.]refused [}] for line in Linger[.]App[.]Serve[.]remote[.]unheard host asked[.]errors do say env line return [{] found := [.]refused [}]' \
  'if let some [(]found, says[)] := asked[.]gaveUp host then for line in says do say env line return [{] found [}] if let some build := asked[.]stale then say env [(]Serve[.]Remote[.]staleRefusal host build[)] return [{] found := [.]refused [}] match asked[.]heard with' \
  'let bridged ← match env[.]tty[.]bind [(]·[.]looks[)] with [|] some looks => Linger[.]App[.]Remote[.]tableBridge transport remote[.]terminal env[.]client host name readOnly looks [(]env[.]tty[.]bind [(]·[.]asks[)][)] Linger[.]App[.]Serve[.]remote[.]answerMs [|] none => Linger[.]App[.]Remote[.]bridge transport remote[.]terminal env[.]client host name readOnly command [(]env[.]tty[.]bind [(]·[.]asks[)][)] Linger[.]App[.]Serve[.]remote[.]answerMs match bridged with' \
  'match env[.]tty with [|] some tty => tty[.]attach target bridge[.]fd mode none [|] none => Client[.]attach target bridge[.]fd [(]attentionSample target[)] readOnly [(]unsentSaid env target[)] catch err => discard bridge[.]join throw err let asked ← bridge[.]join' \
  'remote := some [{] config := remoteConfig, terminal := true [}],' \
  'let served := [{] env with remote := some [{] config := remoteConfig [}], argv := none, tell := fun _ => pure [(][)] [}] let env := [{] env with serve := some [(]server served[)], table := some [(]peer served[)] [}]' \
  '[|] [.]serveTable _ target, [.]table mode => match env[.]table with [|] some peer => reply [(]peer target [(]mode == [.]readOnly[)][)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "command transport lost exact targets, its call, stdin or terminal ownership: $tie"
done
# A host's `serve` runs with its transport's command and `linger serve`, and nothing else; a one-shot
# call writes the handshake and the call as `Serve.remote`'s lines writes them and reads the host's
# answer as `Serve.remote`'s heard does; `send -` writes the handshake as `Serve.remote`'s handshake
# writes it and then standard input a read at a time, each a `session/send` request 2 as
# `Serve.remote`'s request writes it, answered before the next; each answer a command awaits, the
# handshake's among them, it awaits as long as `Serve.remote`'s answerMs says of its method, from
# when it begins to write it, and once one is overdue it ends the transport (`overdue`), with
# SIGTERM first when the transport shares its terminal (`Command.Talk.endBy`), and tells so as
# `Serve.remote`'s overdue and overdueSays say; while a command awaits them, it waits for the host
# to write something as long as `Serve.remote`'s deadMs says of what it kept and of its method,
# from when the host last did, and once that passed and nothing the host wrote is left to read
# (`Talk.written`), it ends the transport so and tells so as `Serve.remote`'s overdue and deadSays
# say (`Asked.gaveUp`); a bridge waits so for the handshake, and for the
# host's end once its client let it go, `endMs`, as a command does once its answers came; and an
# attach's bridge writes the
# handshake as `Serve.remote`'s handshake writes it, relays the host's stream to the client as
# `Serve.remote`'s relay frames it, and the client's messages as `Serve.remote`'s up and leave write
# them, to a host that is fenced or not as its welcome says (`Serve.Remote.fenced`); a table's
# bridge asks for the host's table as `Serve.remote`'s tabling writes it, relays its frames as
# `Serve.remote`'s tableRelay reads them, each look handed to the table whole, the grid with what
# passed, and the table's keys and size as `Serve.remote`'s noted writes them; and a bridge of
# `serve`'s attach or table opens, writable unless read-only, on no host whose `serve` answers a
# control `done` once it wrote it, writing it nothing past the handshake (`Serve.Remote.refusing`),
# writes each key, size and key events as the step forwarded it (`Serve.Remote.isControl`), taking
# the oldest kind the step gave, as `Serve.remote`'s forwarded writes it, hands the step a response
# of the host's as an answer only when its id is that of the oldest request the bridge awaits, an
# answer of keys as no confirmation when the host's welcome names a build whose `serve` answers keys
# `done` whatever its session's daemon dropped (`Serve.Remote.taken`, `Serve.Remote.keysUncounted`),
# and ends at a line that is neither a response nor a notification (`RPC.response?`,
# `RPC.notification?`); the bundle writes keys with the params its keys gives of them, the spec's
# (`Serve.Remote.keys`), and each line with the spec's writers (`one_request`); and a command, a
# listing and an attach read their host's lines as they come, from the bundle's `hostStart` through
# its `hostFeed`, which `one_request` states reads them up to `hostLineCap` as `serve` reads its own
# input (`Received.linesAt`), each line as JSON within `Listing.depth`, as `serve` reads one of its
# own (`HostLine.read`), and keeps of them what it reads, the first response to the handshake and
# the first to its call (`Serve.Remote.firsts`, `Remote.heard_firsts`), among them the host's
# welcome (`Asked.wrote`).
remote_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Remote.lean)"
for tie in \
  'match Linger[.]Target[.]Remote[.]argv transport with [|] cmd :: args => match ← Command[.]talk cmd args[.]toArray [(]isolated := !terminal[)] with [|] [.]ok command => return [.]ok [{] command, lines := ← IO[.]mkRef [(]Linger[.]App[.]Serve[.]remote[.]hostStart, [[][]][)] [}] [|] [.]error failure => return [.]error [(]unstarted cmd failure[)] [|] [[][]] => return [.]error [[][]]' \
  'private def unstarted [(]cmd : String[)] [(]failure : SpawnFailure[)] : List String := errorLines s!"could not execute '\''[{]cmd[}]'\'': [{]failure[.]why[}]"' \
  'let begun ← monotonicMs let welcomed := [(]answerMs "initialize"[)][.]map [(]begun [+] ·[)] let answered := [(]answerMs method[)][.]map [(]begun [+] ·[)] let lines := [(]Linger[.]App[.]Serve[.]remote[.]lines client method params[)][.]toUTF8' \
  'let callAt := [(]Linger[.]App[.]Serve[.]remote[.]handshake client[)][.]toUTF8[.]size let wrote ← talk[.]command[.]writeBy lines welcomed let written := callAt < wrote[.]count lines[.]size if wrote matches [.]late _ then return ← overdue talk method written talk[.]hangUp match ← awaitAnswers talk [[][]] [[][(]1, welcomed[)], [(]2, answered[)][]] [(]deadMs · method[)] pending with [|] [.]answered kept => finish talk kept [|] [.]overdue => overdue talk method written [|] [.]silent => return [{] ← overdue talk method written with dead := true [}]' \
  'let due := [(]waiting[.]filterMap [(]·[.]2[)][)][.]min[?] match ← talk[.]lineWith [(]talk[.]readHeard heard [(]silence kept[)] due[)] with [|] [.]ended => return [.]answered kept [|] [.]late => let now ← monotonicMs return if due[.]any [(]· ≤ now[)] then [.]overdue else [.]silent' \
  'let silent := quiet[.]map [(][(]← heard[.]get[)] [+] ·[)] let got ← match ← t[.]command[.]readBy [(]silent[.]toList [+][+] due[.]toList[)][.]min[?] with [|] [.]late => let now ← monotonicMs if due[.]any [(]· ≤ now[)] then pure [.]late else if ← t[.]written then t[.]command[.]readBy none else pure [.]late [|] got => pure got if got matches [.]bytes _ then heard[.]set [(]← monotonicMs[)] return got' \
  'asked[.]overdue[.]map fun [(]method, written[)] => let found := Linger[.]App[.]Serve[.]remote[.]overdue method written [(]found, if asked[.]dead then Linger[.]App[.]Serve[.]remote[.]deadSays host [(]found == [.]untold[)] asked[.]errors else Linger[.]App[.]Serve[.]remote[.]overdueSays host [(]found == [.]untold[)] asked[.]errors[)]' \
  'let begun ← monotonicMs let welcomed := [(]answerMs "initialize"[)][.]map [(]begun [+] ·[)] if [(]← talk[.]command[.]writeBy [(]Linger[.]App[.]Serve[.]remote[.]handshake client[)][.]toUTF8 welcomed[)] matches [.]late _ then return ← overdue talk "session/send" false let hello ← match ← answerTo talk 1 welcomed with [|] [.]ok [(]some hello[)] => pure hello [|] [.]ok none => return ← finish talk [[][]] [|] [.]error [(][)] => return ← overdue talk "session/send" false' \
  'sent := true let sending ← monotonicMs let due := [(]answerMs "session/send"[)][.]map [(]sending [+] ·[)] let line := [(]Linger[.]App[.]Serve[.]remote[.]request 2 "session/send" [(]Sending[.]json [{] data := Base64[.]encode bytes[.]toList, name [}][)][)][.]toUTF8 let wrote ← talk[.]command[.]writeBy line due written := written [|][|] 0 < wrote[.]count line[.]size if wrote matches [.]late _ then return ← overdue talk "session/send" written let answered ← match ← answerTo talk 2 due with [|] [.]ok [(]some answered[)] => pure answered [|] [.]ok none => return ← finish talk [[]hello[]] [|] [.]error [(][)] => return ← overdue talk "session/send" written' \
  'let begun ← monotonicMs let welcomed := [(]answerMs "initialize"[)][.]map [(]begun [+] ·[)] if [(]← talk[.]command[.]writeBy [(]Linger[.]App[.]Serve[.]remote[.]handshake client[)][.]toUTF8 welcomed[)] matches [.]late _ then return [.]error [(]← overdue talk method false[)] let hello ← match ← answerTo talk 1 welcomed with [|] [.]ok [(]some hello[)] => pure hello [|] [.]ok none => return [.]error [(]← finish talk [[][]][)] [|] [.]error [(][)] => return [.]error [(]← overdue talk method false[)]' \
  'talk[.]hangUp let [(]kept, ended[)] ← readAll talk [(]Serve[.]Remote[.]firsts before[)] [(]some [(][(]← monotonicMs[)] [+] endMs[)][)] unless ended do talk[.]stop let status ← talk[.]finish return [{] heard := Linger[.]App[.]Serve[.]remote[.]heard kept status, errors := errorLines [(]← talk[.]errors[)], unwelcomed := Serve[.]Remote[.]unwelcomed kept, wrote := kept [}]' \
  'private def overdue [(]talk : Talk[)] [(]method : String[)] [(]written : Bool[)] : IO Asked := do talk[.]command[.]endBy endGraceMs return [{] heard := [.]silent, errors := errorLines [(]← talk[.]errors[)], overdue := some [(]method, written[)] [}]' \
  'let [(]reader, ready[)] ← t[.]lines[.]modifyGet fun held => [(]held, [(]Linger[.]App[.]Serve[.]remote[.]hostStart, [[][]][)][)] match ready with [|] line :: rest => t[.]lines[.]set [(]reader, rest[)] return [.]line line [|] [[][]] => match ← read with [|] [.]bytes chunk => let [(]reader, ended[)] := Linger[.]App[.]Serve[.]remote[.]hostFeed reader chunk t[.]lines[.]set [(]reader, ended[.]toList[)] [|] [.]ended => return [.]ended [|] [.]late => t[.]lines[.]set [(]reader, [[][]][)] return [.]late' \
  'private def Talk[.]lineBy [(]t : Talk[)] [(]deadline : Option Nat[)] : IO Came := t[.]lineWith [(]t[.]command[.]readBy deadline[)]' \
  'private def readLine [(]line : HostLine[)] : Option ExactJSON[.]Value := [(]HostLine[.]read [(]ExactJSON[.]Value[.]reader Linger[.]Display[.]Listing[.]depth[)][.]run line[)][.]toOption' \
  'let mut kept := kept repeat match ← talk[.]lineBy deadline with [|] [.]ended => break [|] [.]late => return [(]kept, false[)] [|] [.]line line => if let some message := readLine line then kept := Serve[.]Remote[.]keep kept message return [(]kept, true[)]' \
  'def kept [(]command : Command[.]Talk[)] : IO [(]List ExactJSON[.]Value[)] := do return [(]← readAll [{] command, lines := ← IO[.]mkRef [(]Linger[.]App[.]Serve[.]remote[.]hostStart, [[][]][)] [}] [[][]][)][.]1' \
  'let talk := [{] talk with lines := ← IO[.]mkRef [(]← talk[.]lines[.]swap [(]Linger[.]App[.]Serve[.]remote[.]hostStart, [[][]][)][)] [}]' \
  'let frames ← down message if !frames[.]isEmpty && !ended then tell lock ours frames' \
  'lock[.]atomically do try writeAll ours [(]ByteArray[.]mk [(]messages[.]flatMap Linger[.]Session[.]wire[.]encode[)][.]toArray[)]' \
  'for message in messages do if message == [.]info then tell lock ours [[][.]infoReply [[][]], [.]done[]] match asks[.]filter fun _ => Linger[.]App[.]Serve[.]Remote[.]isControl message with [|] some asks =>' \
  'if let some line := Linger[.]App[.]Serve[.]remote[.]forwarded id request next message then if request then awaited[.]modify [(]· [+][+] [[][(]next, Linger[.]App[.]Serve[.]Remote[.]carriesKeys message[)][]][)] discard <[|] talk[.]say line next := next [+] 1 [|] none => for line in up next message do discard <[|] talk[.]say line next := next [+] 1 discard <[|] talk[.]say [(]Linger[.]App[.]Serve[.]remote[.]leave id next[)] talk[.]hangUp' \
  'let read := [(]readLine line[)][.]bind fun message => if [(]ExactJSON[.]RPC[.]response[?] message[)][.]isSome [|][|] [(]ExactJSON[.]RPC[.]notification[?] message[)][.]isSome then some message else none let some message := read [|] if asks[.]isSome then strayed := true' \
  'let response := ExactJSON[.]RPC[.]response[?] message if let some asks := asks then if let some [(]answering, answer[)] := response then if answering != id then' \
  'awaited[.]modifyGet fun waiting => match waiting, answering with [|] [(]next, keys[)] :: rest, [.]integer n => if n = [(]next : Int[)] then [(]some [(]hear keys answer[)], rest[)] else [(]none, waiting[)] [|] _, _ => [(]none, waiting[)] match taken with [|] some answer => asks[.]replied answer [|] none => strayed := true' \
  'for line in opening do discard <[|] talk[.]say line let [(]ours, theirs[)] ← socketPair' \
  'if asks[.]isSome then if let some build := Linger[.]App[.]Serve[.]remote[.]refusing readOnly [[]hello[]] then return [.]error [{] [(]← finish talk [[]hello[]][)] with stale := some build [}] for line in opening do' \
  'Os[.]Shell[.]dedicated "the relay to the host" [(]relayUp talk lock ours id [(]up [(]Serve[.]Remote[.]fenced [[]hello[]][)][)] asks awaited[)] catch err => talk[.]stop close theirs discard <[|] IO[.]wait down close ours throw err' \
  'let hear [(]keys : Bool[)] := Serve[.]Remote[.]taken host [(]Linger[.]App[.]Serve[.]remote[.]keysUncounted keys [[]hello[]][)] let down ← try Os[.]Shell[.]dedicated "the relay from the host" [(]relayDown talk lock ours id updates down final asks awaited hear[)] catch err => close ours close theirs throw err' \
  'return [{] asked with heard := Linger[.]App[.]Serve[.]remote[.]heard last 0, wrote := last [}]' \
  'return [{] heard := Linger[.]App[.]Serve[.]remote[.]heard answered status, errors := errorLines [(]← talk[.]errors[)], wrote := answered [}]' \
  'bridgeWith transport terminal client host "session/attach" [[][]] "session/output" [(]fun message => pure [(]Linger[.]App[.]Serve[.]remote[.]relay [(][.]integer 2[)] message[)][)] [(]Linger[.]App[.]Serve[.]remote[.]up [(][.]integer 2[)] name command[)] readOnly asks answerMs' \
  'bridgeWith transport terminal client host "session/table" [[]Linger[.]App[.]Serve[.]remote[.]tabling name readOnly[]] "session/table/changed" [(]fun message => do let [(]look, frames[)] := Linger[.]App[.]Serve[.]remote[.]tableRelay [(][.]integer 2[)] [(]← held[.]get[)] message if let some look := look then held[.]set [(]some look[.]grid[)] looks look return frames[)] [(]Linger[.]App[.]Serve[.]remote[.]noted [(][.]integer 2[)][)] readOnly asks answerMs' \
  'let letGo := [(]← monotonicMs[)] [+] endMs while ![(]← IO[.]hasFinished up[)] do unless ← nap letGo 20 do talk[.]stop break discard <[|] IO[.]wait up'; do
  flat_has "$remote_code" "$tie" \
    || fail "a remote command bypassed its host's serve, its call or its bridge: $tie"
done
# What linger writes a host's `serve` is what `one_request` states of `Linger.App.Serve.remote`:
# the program's code names the spec's writers of those lines, `Serve.Remote.request` to
# `Serve.Remote.forwarded`, only in the bundle, which writes them with ExactJSON's `Value.render`,
# and every other module writes a host's `serve` through the bundle, as the ties above hold them.
[ "$(code_grep '(^|[^[:alnum:]_])Remote[.](request|notification|handshake|lines|control|noted|up|leave|tabling|forwarded)([^[:alnum:]_?]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' | cut -d: -f1 | sort -u)" = 'Linger/App/CoreCode/RemoteClient.lean' ] \
  || fail "the program writes a host's serve outside Linger.App.Serve.remote, whose writers one_request states"
# A host's lines are read as `one_request` states of `Linger.App.Serve.remote`: the program's code
# names the reader only in the bundle's module, private there, and every other module reads a host's
# lines through the bundle's `hostFeed`, as the ties above hold the remote module's reads.
[ "$(code_grep '(^|[^[:alnum:]_])Reader[.](feed|feedAt|add|ended)([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' | cut -d: -f1 | sort -u)" = 'Linger/App/CoreCode/RemoteClient.lean' ] \
  || fail "the program reads a host's lines outside Linger.App.Serve.remote, whose reader one_request states"
# A command's target is read as `names_one_to_one` states of linger's targets: the program's code
# names the spec's reader of a command's words, `Remote.operand`, only as the field of the bundle,
# `Linger.Target.impl`, and every other module reads a command's target through that field
# (`Remote.targetArgs`), as `Linger.App.cli`'s complaint does (`cli_one_meaning`).
[ "$(code_grep '(^|[^[:alnum:]_])Remote[.]operand([^[:alnum:]_]|$)|([(]|:=|<[|]|[|]>|←)[[:space:]]*operand([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')" \
    = 'Linger/Target/CoreCode/Remote.lean: targetArgs := Remote.operand' ] \
  || fail "the program reads a command's target outside Linger.Target.impl, whose targetArgs names_one_to_one states"
# Reaching a host is the transport's (`Transport.Delivers`): the program names ssh only as the
# transport of a host the remotes file gives no command (`Remote.ssh`), and runs no option of its;
# it builds a transport only in the spec, ssh or a remotes line's command (`Remote.ssh`,
# `Remote.transportOf`), whose file and transports `one_request` states; and it starts a host's
# `serve` at two places only, each through its transport's argv, as the ties above and client.sh's
# hold them: an attach or a one-shot call (`Command.talk`) and a listing (`Command.startFeeding`).
program_grep() {                             # program_grep <ere>: code_grep over the program
  code_grep "$1" 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' 'packages/*.lean'
}
[ "$(program_grep '"ssh"' | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')" \
    = 'Linger/Target/CoreSpec.lean: @[expose] def ssh (host : String) : Transport := { command := ["ssh", "-T", "--", host] }' ] \
  || fail "the program runs ssh outside Remote.ssh, the transport of a host the remotes file gives no command"
[ "$(program_grep '[{] *command :=|Transport[.]mk' | cut -d: -f1 | sort -u)" = 'Linger/Target/CoreSpec.lean' ] \
  || fail "the program builds a transport outside the spec's Remote.ssh and Remote.transportOf"
[ "$(program_grep '(^|[^[:alnum:]_])Command[.]talk([^[:alnum:]_]|$)' | cut -d: -f1)" \
    = 'Linger/App/WorldCode/Remote.lean' ] \
  || fail "the program talks to a process outside Remote.start, which runs a host's serve through its transport"
[ "$(program_grep '(^|[^[:alnum:]_])Command[.]startFeeding([^[:alnum:]_]|$)' | cut -d: -f1)" \
    = 'Linger/App/WorldCode/Api.lean' ] \
  || fail "the program feeds a process outside listRemotes, which runs a host's serve through its transport"
