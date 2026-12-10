# All session verbs consume the same exact target parser. Fuzzy matching stays
# in the interactive picker. A remote verb runs `linger serve` on its host, through the transport
# the remotes file gives it or else ssh (`Remote.transportFor`), with nothing after the transport's
# command but `linger serve` (`Remote.argv`), and calls there the request it performs
# (`Serve.remote`'s call, `one_request`) as JSON-RPC on the transport's standard input, so no word of
# it reaches a shell; what the command finds and shows is what the host answered. An attach goes
# through a bridge to the host's `session/attach`, on which the attach client converses as with a
# daemon (`subscriptions_exact`).
! code_grep '(^|[^A-Za-z0-9_.])Fuzzy[.]|Name[.]sanitize' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean Linger/Session/WorldCode/Client.lean \
  || fail "noninteractive command lookup must not fuzzy-match or rewrite a name"
code_grep '^[[:space:]]+Linger[.]Target[.]Remote[.]targetValid target = true ∧ target ∉ candidates := by$' Linger/Selector/Proofs/Picker.lean >/dev/null \
  || fail "selector creation and command arguments no longer share the target grammar"
# `withSession` and `withNew` are `withTarget`, their local action given the session the name
# leads to (`Names.find`, `Names.claim`), and every verb on a target goes through one of them, its
# request with it, which a remote target's host performs (`remoteRequest`).
for tie in \
  '[|] [.]attach _ target _, [.]attach mode command => if mode == [.]readOnly then withSession env request target fun s => reply [(]cmdAttach env s mode command[)] else withNew env request target fun s => reply [(]cmdAttach env s mode command[)]' \
  '[|] [.]start target _ _, [.]start program args => withNew env request target fun s => reply [(]cmdStart env s [(]program :: args[)][)]' \
  '[|] [.]resume target, [.]resume => withSession env request target fun s => reply [(]cmdResume env s[)]' \
  '[|] [.]send target [(][.]text _[)], [.]deliver bytes => withSession env request target fun s => reply [(]requireLiveSend env s [(]Linger[.]Session[.]wire[.]inputFrames bytes[)][)]' \
  '[|] none => withSession env request target fun s => reply [(]cmdSendStdin env s[)]' \
  '[|] [.]detach target, [.]ask m => withSession env request target fun s => reply [(]requireLive env s m[)]' \
  '[|] [.]kill target, [.]ask m => withSession env request target fun s => reply [(]cmdKill env m s[)]' \
  '[|] [.]rename target _, [.]rename new => withTarget env request target fun name => reply [(]cmdRename env new name[)]' \
  '[|] [.]capture history target, [.]ask m => withSession env request target fun s => cmdRead env s m [(]if history then Terminal[.]Render[.]history else Terminal[.]Render[.]screenText[)]' \
  '[|] [.]resize target _ _, [.]ask m => withSession env request target fun s => reply [(]requireLive env s m[)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "session command bypassed the common exact target boundary: $tie"
done
# A send, of text or of `session/send`'s bytes, writes its frames and then their fence, an `info`
# request, and `send -` each read's frames and their fence, at once, on one connection: a daemon
# writes the `done` that ends an `info`'s answer only once it stepped every frame before it
# (`Framer.run_stream`), and steps frames and their fence that one read brings in one round, before
# any ending the frames bring about, as an `exit` does its shell's. A send answers as linger's client
# decides of what it heard (`Linger.App.client.send`, `answers_true`): done only once the `done` of
# its every fence came, `send -`'s counted as they come, and with no input one fence of its own.
# Each write waits for the daemon to take its bytes, and each `done` for the daemon to say it, at
# most `replySilenceMs` of silence, after which the send answers that what it wrote may or may not
# have reached the session. A daemon that goes, or a session that ends, before `send -`'s stdin
# does, once every fence was answered, leaves the verdict to stdin's next event: done at its end
# and not done at a byte more, whichever of the two endings came first. Linger.Session.Suites.Robust
# sends text and standard input to a stopped daemon, and Linger.Session.Suites.Agent an `exit` that
# ends a session's shell before stdin ends, and a byte more once its daemon was killed.
for tie in \
  'def writeWithin [(]fd : UInt32[)] [(]bytes : ByteArray[)] [(]silenceMs : Int32 := replySilenceMs[)] : IO [(]Option Drained[)] := do' \
  '[|] [.]await => let revs ← poll #[[]fd[]] #[[]POLLOUT[]] silenceMs if revs[[]0[]]! == 0 then return some [.]silent' \
  'def fenced [(]ms : List Msg[)] : ByteArray := ByteArray[.]mk [(][(]ms [+][+] [[]Msg[.]info[]][)][.]flatMap Linger[.]Session[.]wire[.]encode[)][.]toArray' \
  'if fences == 0 then return [.]done drainReplies fd true [(]fun _ => pure [(][)][)] silenceMs dec fences' \
  '[|] [.]done => if untilDone then left := left - 1 if left == 0 then return [.]done' \
  'try setNonblock fd if let some ended[[:space:]]*← writeWithin fd [(]fenced ms[)] silenceMs then return some ended return some [(]← confirmed fd Linger[.]Session[.]wire[.]start 1 silenceMs[)] finally close fd'; do
  flat_has "$client_code" "$tie" \
    || fail "a send no longer awaits, within replySilenceMs, the done of the fence written with its frames: $tie"
done
for tie in \
  '[|] [.]done => pure [.]confirmed [|] [.]silent => say env [(]sendUnconfirmed name[)] pure [.]silent' \
  'return Linger[.]App[.]client[.]send heard' \
  'match ← Client[.]sendConfirmed s[.]id ms with [|] none => noSession env s[.]name [|] some result => sent env s[.]name result' \
  '[|] some fd => try setNonblock fd let mut dec : Linger[.]Session[.]Wire[.]Decoder := Linger[.]Session[.]wire[.]start' \
  '[|] [.]done => awaited := awaited - 1' \
  'if !bs[.]isEmpty then let fence := Client[.]fenced [(]Linger[.]Session[.]wire[.]inputFrames bs[.]toList[)] if let some ended[[:space:]]*← Client[.]writeWithin fd fence then return ← sent env s[.]name ended awaited := awaited [+] 1 fenced := true' \
  'if !fenced then if let some ended[[:space:]]*← Client[.]writeWithin fd [(]Client[.]fenced [[][]][)] then return ← sent env s[.]name ended awaited := 1 sent env s[.]name [(]← Client[.]confirmed fd dec awaited[)] finally close fd' \
  'private def whenGone [(]fenced : Bool[)] [(]awaited : Nat[)] [(]why : Client[.]Drained[)] : IO Client[.]Drained := if fenced && awaited == 0 then stdinDecides why else pure why' \
  'match ← read stdinFd 65536 with [|] none => return [.]done [|] some bs => if !bs[.]isEmpty then return why return why' \
  'match received with [|] none => return ← sent env s[.]name [(]← whenGone fenced awaited [(][.]lost "connection lost"[)][)]' \
  '[|] [.]ended outcome => return ← sent env s[.]name [(]← whenGone fenced awaited [(][.]exited [(][.]outcome outcome[)][)][)]' \
  '[|] [.]exited status => return ← sent env s[.]name [(]← whenGone fenced awaited [(][.]exited [(][.]status status[)][)][)]' \
  '[|] [.]saved signal => return ← sent env s[.]name [(]← whenGone fenced awaited [(][.]exited [(][.]saved signal[)][)][)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "a send answers other than as Linger.App.client.send decides of the done of each fence written with its frames: $tie"
done
# A command line reaches its operation only through its request (`cli_one_meaning`): the session CLI
# parses it with `Api.parse`, which looks up its first word in the command table and reads the rest
# as that row's `Op`'s request, `Api.perform` takes the transition `Api.plan` gives the request, and
# the exit status is `Api.answer`'s, each through the command line's bundle, `Linger.App.cli`; no
# pattern of its own names a command word, which would be a second spelling no headline sees.
for tie in \
  'match Linger[.]App[.]cli[.]parse args with [|] some request =>' \
  'let reply ← Linger[.]App[.]Api[.]perform env request render request reply[.]shown return Linger[.]App[.]cli[.]answer reply[.]found' \
  'def parse : List String → Option Request [|] word :: args => [(]Commands[.]lookup word[)][.]bind fun command => parseOp command[.]op args [|] [[][]] => none' \
  'Paths[.]withDirs env[.]dirs do try match request, Linger[.]App[.]cli[.]plan request with'; do
  flat_has "$cli_code" "$tie" \
    || fail "the session CLI no longer reaches its operation through Linger.App.cli's parse and plan and Api.perform: $tie"
done
! code_grep '^[[:space:]]*[|] [[]?"[a-z][a-z-]*"' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  || fail "a command word is matched outside the command table (Commands.lookup)"
for tie in \
  'match Linger[.]Target[.]Remote[.]parseTarget target with [|] none => return [{] found := ← invalidTarget env [}] [|] some parsed =>' \
  'match parsed[.]host with [|] none => localAction parsed[.]name [|] some host => remoteRequest env request parsed[.]name host' \
  'let some targets := names[.]mapM Linger[.]Target[.]Remote[.]parseTarget [|] invalidTarget env let mut found : Found := [.]done' \
  'found ← match target[.]host with [|] none => waitNamed env m deadline target[.]name [|] some host => [(]·[.]found[)] <[$]> remoteRequest env [(][.]wait names[)] target[.]name host' \
  'let [(]heard, why[)] ← hear s m silenceMs match Linger[.]App[.]client[.]wait deadline heldSince [(]← monotonicMs[)] heard with' \
  'heldSince := since if let some first := since then discard <[|] nap [(]first [+] Linger[.]App[.]client[.]heldNameMs[)] 20' \
  'let interactive := request[.]op == [.]attach && env[.]tty[.]isNone if interactive && [(]![(]← stdinIsTty[)] [|][|] ![(]← [(]← IO[.]getStdout[)][.]isTty[)][)] then' \
  'let transport := Linger[.]Target[.]Remote[.]transportFor [(]← remote[.]config[)] host match request, env[.]input with' \
  '[|] [.]attach readOnly _ command, _ => return [{] found := ← remoteAttach env remote transport readOnly name host command [}]' \
  '[|] [.]send _ [.]stdin, none => remoteReply env request host [(]← Linger[.]App[.]Remote[.]stream transport remote[.]terminal env[.]client name [(]read stdinFd 65536[)][)]' \
  '[|] _, input => match Linger[.]App[.]Serve[.]remote[.]call request name [(][(]input[.]map [(]·[.]toList[)][)][.]getD [[][]][)] with [|] some [(]method, params[)] => remoteReply env request host [(]← Linger[.]App[.]Remote[.]ask transport remote[.]terminal env[.]client method params[)]' \
  '[|] [.]answered answer shows => for line in Linger[.]App[.]Serve[.]remote[.]said host shows do say env line return [{] found := Linger[.]App[.]Serve[.]remote[.]found answer shows, shown := remoteShown request host shows [}]' \
  '[|] [.]refused => say env [(]remoteRefusal host[)] return [{] found := [.]refused [}]' \
  'if let some build := asked[.]stale then say env [(]Serve[.]Remote[.]staleRefusal host build[)] return [{] found := [.]refused [}] match asked[.]heard with' \
  'let bridged ← match env[.]tty[.]bind [(]·[.]grids[)] with [|] some grids => Linger[.]App[.]Remote[.]tableBridge transport remote[.]terminal env[.]client name readOnly grids [(]env[.]tty[.]bind [(]·[.]asks[)][)] [|] none => Linger[.]App[.]Remote[.]bridge transport remote[.]terminal env[.]client name readOnly command [(]env[.]tty[.]bind [(]·[.]asks[)][)] match bridged with' \
  'match env[.]tty with [|] some tty => tty[.]attach target bridge[.]fd mode none [|] none => Client[.]attach target bridge[.]fd [(]attentionSample target[)] readOnly catch err => discard bridge[.]join throw err let asked ← bridge[.]join' \
  'remote := some [{] config := remoteConfig, terminal := true [}],' \
  'let served := [{] env with remote := some [{] config := remoteConfig [}] [}] let env := [{] env with serve := some [(]server served[)], table := some [(]peer served[)] [}]' \
  'if args[.]head[?] = some flag then [(]true, Linger[.]Target[.]Remote[.]targetArgs args[.]tail[)] else [(]false, Linger[.]Target[.]Remote[.]targetArgs args[)]' \
  'match flagged "--read-only" args with [|] [(]true, some [(]target, [[][]][)][)] => some [(][.]attach true target [[][]][)] [|] [(]false, some [(]target, command[)][)] => some [(][.]attach false target command[)]' \
  'match flagged "--history" args with [|] [(]history, some [(]target, [[][]][)][)] => some [(][.]capture history target[)]' \
  'match flagged "--read-only" args with [|] [(]readOnly, some [(]target, [[][]][)][)] => some [(][.]serveTable readOnly target[)]' \
  '[|] [.]serveTable _ target, [.]attach mode _ => match env[.]table with [|] some peer => reply [(]peer target [(]mode == [.]readOnly[)][)]'; do
  flat_has "$cli_code" "$tie" \
    || fail "command transport lost exact targets, its call, stdin or terminal ownership: $tie"
done
# A host's `serve` runs with its transport's command and `linger serve`, and nothing else; a one-shot
# call writes the handshake and the call and reads the host's answer as `Serve.remote`'s heard does;
# `send -` sends standard input a read at a time, each answered before the next; and an attach's
# bridge relays the host's stream to the client as `Serve.remote`'s relay frames it, and the client's
# messages as `Serve.Remote.up` and `Serve.Remote.leave` write them, to a host that is fenced or not
# as its welcome says (`Serve.Remote.fenced`); a table's bridge asks for the host's table
# (`Serve.Remote.tabling`), relays its frames as `Serve.Remote.tableRelay` reads them, each grid
# handed to the table first, and the table's keys and size as `Serve.Remote.noted` writes them; and
# a bridge of `serve`'s attach or table opens, writable unless read-only, on no host whose `serve`
# answers a control `done` once it wrote it, writing it nothing past the handshake
# (`Serve.Remote.refusing`), writes each key and size as the step forwarded it
# (`Serve.Remote.forwarded`), and hands the step a response of the host's as an answer only when
# its id is that of the oldest request the bridge awaits.
remote_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Remote.lean)"
for tie in \
  'match Linger[.]Target[.]Remote[.]argv transport with [|] cmd :: args => return some [(]← Command[.]talk cmd args[.]toArray [(]isolated := !terminal[)][)]' \
  'discard <[|] talk[.]say [(]Serve[.]Remote[.]lines client method params[)] finish talk [[][]]' \
  'return [{] heard := Linger[.]App[.]Serve[.]remote[.]heard [(]before [+][+] rest[)] status, errors := errorLines [(]← talk[.]errors[)], unwelcomed := Serve[.]Remote[.]unwelcomed [(]before [+][+] rest[)] [}]' \
  'let some answered ← answerTo talk 2 [|] return ← finish talk [[]hello[]]' \
  'let frames ← down message if !frames[.]isEmpty && !ended then tell lock ours frames' \
  'lock[.]atomically do try writeAll ours [(]ByteArray[.]mk [(]messages[.]flatMap Linger[.]Session[.]wire[.]encode[)][.]toArray[)]' \
  'for message in messages do if message == [.]info then tell lock ours [[][.]infoReply [[][]], [.]done[]] match asks, message with [|] some asks, [.]input _ [|] some asks, [.]resize [.][.] =>' \
  'if let some line := Serve[.]Remote[.]forwarded id request next message then if request then awaited[.]modify [(]· [+][+] [[]next[]][)] discard <[|] talk[.]say line next := next [+] 1 [|] _, _ => for line in up next message do discard <[|] talk[.]say line next := next [+] 1 discard <[|] talk[.]say [(]Serve[.]Remote[.]leave id next[)] talk[.]hangUp' \
  'awaited[.]modifyGet fun waiting => match waiting, answering, Serve[.]Remote[.]answer[?] message with [|] next :: rest, some [(][.]integer n[)], some answer => if n = [(]next : Int[)] then [(]some answer, rest[)] else [(]none, waiting[)] [|] _, _, _ => [(]none, waiting[)] match taken with [|] some answer => asks[.]replied answer [|] none => strayed := true' \
  'for line in opening do discard <[|] talk[.]say line let [(]ours, theirs[)] ← socketPair' \
  'if asks[.]isSome then if let some build := Linger[.]App[.]Serve[.]remote[.]refusing readOnly [[]hello[]] then return [.]error [{] [(]← finish talk [[]hello[]][)] with stale := some build [}] for line in opening do' \
  'IO[.]asTask [(]relayUp talk lock ours id [(]up [(]Serve[.]Remote[.]fenced [[]hello[]][)][)] asks awaited[)]' \
  'bridgeWith transport terminal client [[][]] "session/output" [(]fun message => pure [(]Linger[.]App[.]Serve[.]remote[.]relay [(][.]integer 2[)] message[)][)] [(]Serve[.]Remote[.]up [(][.]integer 2[)] name command[)] readOnly asks' \
  'bridgeWith transport terminal client [[]Serve[.]Remote[.]tabling name readOnly[]] "session/table/changed" [(]fun message => do let [(]grid, frames[)] := Serve[.]Remote[.]tableRelay [(][.]integer 2[)] [(]← held[.]get[)] message if let some grid := grid then held[.]set [(]some grid[)] grids grid return frames[)] [(]Serve[.]Remote[.]noted [(][.]integer 2[)][)] readOnly asks'; do
  flat_has "$remote_code" "$tie" \
    || fail "a remote command bypassed its host's serve, its call or its bridge: $tie"
done
# Reaching a host is the transport's (`Transport.Delivers`): the program names ssh only as the
# transport of a host the remotes file gives no command (`Remote.ssh`), and runs no option of its.
[ "$(code_grep '"ssh"' 'Linger/*.lean' ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' 'packages/*.lean' | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')" \
    = 'Linger/Target/CoreCode/Remote.lean: def ssh (host : String) : Transport := { command := ["ssh", "-T", "--", host] }' ] \
  || fail "the program runs ssh outside Remote.ssh, the transport of a host the remotes file gives no command"
