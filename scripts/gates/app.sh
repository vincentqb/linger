# Terminal loops and remote discovery own helpers through this one executor. A job, as a talk,
# runs on pipes whose ends linger keeps and is reaped by linger itself, never by Lean's runtime,
# which reaps its programs in the background and takes SIGCHLD from a signal pipe; each signal and
# reap of one goes through one lock, so that no signal reaches it once it was reaped. Reap only
# after both pipes close; clear ownership before a reader error can throw.
# Cancellation can first request cooperative cleanup. It always force-retires
# the isolated group before reaping its reserved leader PID, then joins both
# readers even when termination or reaping throws. A finished job is retired so too, and answers
# only when its leader ended by itself, not by the retirement's signal 9. A transport runs as a
# talk, on pipes whose ends linger keeps: an end closes only once no read or write of it is under
# way, so that none reaches its descriptor once the system may have given it another file, and a
# talk signals and reaps its process under one lock, so that no signal reaches it once it was
# reaped. Its own end of the program's input does not block, so that a write the program takes
# nothing of waits in slices, as its reads do, until its caller's deadline (`Talk.writeBy`,
# `Talk.readBy`). A listing's talk is fed as a job is run, and collected, finished and stopped as
# one is.
command_code="$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode/Command.lean)"
for tie in \
  'unless ← Os[.]Shell[.]threadRoom do throw [(]← Os[.]Shell[.]noThread executable[)] match ← Os[.]Shell[.]trySpawnPiped executable args true with [|] [.]error failure => return [.]error failure [|] [.]ok piped =>' \
  'Os[.]Shell[.]close piped[.]input let stdout ← try Os[.]Shell[.]dedicated executable [(]closing piped[.]output out[)] catch failure => killStarted piped[.]pid true Os[.]Shell[.]close piped[.]output Os[.]Shell[.]close piped[.]errors throw failure let stderr ← try Os[.]Shell[.]dedicated executable [(]closing piped[.]errors err[)] catch failure => killStarted piped[.]pid true Os[.]Shell[.]close piped[.]errors throw failure return [.]ok [{] pid := piped[.]pid, stdout, stderr, ended := ← Std[.]Mutex[.]new none [}]' \
  'private def closing [(]fd : UInt32[)] [(]read : UInt32 → IO String[)] : IO String := do try read fd finally Os[.]Shell[.]close fd' \
  'private def killStarted [(]pid : UInt32[)] [(]isolated : Bool[)] : IO Unit := do if isolated then discard <[|] [(]Os[.]Shell[.]signalGroup pid 9[)][.]toBaseIO discard <[|] [(]Os[.]Shell[.]kill pid 9[)][.]toBaseIO let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] Os[.]hangMs repeat match ← [(]Os[.]Shell[.]reapNohang pid[)][.]toBaseIO with [|] [.]ok [.]running => unless ← Os[.]Shell[.]nap deadline 10 do break [|] _ => break' \
  'def tryStart [(]executable : String[)] [(]args : Array String[)] : IO [(]Except Os[.]Shell[.]SpawnFailure Job[)] := reading executable args [(]readLimited · none[)] [(]readLimited · none[)]' \
  'match ← reading executable args out err with [|] [.]ok job => return job [|] [.]error failure => throw [(]IO[.]userError s!"could not execute '\''[{]executable[}]'\'': [{]failure[.]why[}]"[)]' \
  'def start [(]executable : String[)] [(]args : Array String[)] : IO Job := started executable args [(]readLimited · none[)] [(]readLimited · none[)]' \
  'def startLimited [(]executable : String[)] [(]args : Array String[)] [(]limit : Nat[)] : IO Job := started executable args [(]readLimited · [(]some limit[)][)] [(]readLimited · [(]some [(]64 [*] 1024[)][)][)]' \
  'let some chunk ← Os[.]Shell[.]read fd 65536 [|] break if chunk[.]isEmpty then break match limit with [|] some cap => if !exceeded && bytes[.]size [+] chunk[.]size ≤ cap then bytes := bytes [+][+] chunk else exceeded := true [|] none => bytes := bytes [+][+] chunk' \
  'if let some cap := limit then if exceeded then throw [(]IO[.]userError s!"command output exceeds [{]cap[}] bytes"[)] let some text := String[.]fromUTF8[?] bytes [|] throw [(]IO[.]userError "command output is not UTF-8"[)] return text' \
  'def poll [(]pending : IO[.]Ref [(]Option Job[)][)] : IO [(]Option IO[.]Process[.]Output[)] := do if let some job[[:space:]]*← pending[.]get then if [(]← IO[.]hasFinished job[.]stdout[)] && [(]← IO[.]hasFinished job[.]stderr[)] then if let some exitCode[[:space:]]*← job[.]tryWait then pending[.]set none let stdout ← IO[.]ofExcept [(]← IO[.]wait job[.]stdout[)] let stderr ← IO[.]ofExcept [(]← IO[.]wait job[.]stderr[)] return some [{] exitCode, stdout, stderr [}] return none' \
  'if let some job[[:space:]]*← pending[.]get then pending[.]set none try try try if graceMs > 0 then signalOf job[.]pid 15 false job[.]ended let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] graceMs repeat if [(]← IO[.]hasFinished job[.]stdout[)] && [(]← IO[.]hasFinished job[.]stderr[)] then break unless ← Os[.]Shell[.]nap deadline 5 do break finally retireGroup job finally discard job[.]wait finally discard <[|] IO[.]wait job[.]stdout discard <[|] IO[.]wait job[.]stderr' \
  'let some job ← pending[.]get [|] return none pending[.]set none let waited ← IO[.]mkRef [(]none : Option UInt32[)] try try retireGroup job finally waited[.]set [(]some [(]← job[.]wait[)][)] finally discard <[|] IO[.]wait job[.]stdout discard <[|] IO[.]wait job[.]stderr let some exitCode ← waited[.]get [|] return none if exitCode == 128 [+] 9 then return none' \
  'private def retireGroup [(]job : Job[)] : IO Unit := signalOf job[.]pid 9 true job[.]ended' \
  'private def signalOf [(]pid signal : UInt32[)] [(]group : Bool[)] [(]ended : Std[.]Mutex [(]Option [(]Except IO[.]Error UInt32[)][)][)] : IO Unit := do ended[.]atomically do if [(]← get[)][.]isNone then if group then try discard <[|] Os[.]Shell[.]signalGroup pid signal catch _ => pure [(][)] try Os[.]Shell[.]kill pid signal catch _ => pure [(][)]' \
  'ended[.]atomically do if let some ended[[:space:]]*← get then return some ended let ended : Option [(]Except IO[.]Error UInt32[)] ← match ← Os[.]Shell[.]reapNohang pid with [|] [.]running => pure none [|] [.]exited code => pure [(]some [(][.]ok code[.]toUInt32[)][)] [|] [.]signaled signal => pure [(]some [(][.]ok [(]128 [+] signal[.]toUInt32[)][)][)] [|] [.]unreapable => pure [(]some [(][.]error [(]IO[.]userError s!"[{]what[}]: process [{]pid[}] cannot be reaped"[)][)][)] set ended return ended' \
  'private def Job[.]tryWait [(]job : Job[)] : IO [(]Option UInt32[)] := tryWaitOf "command" job[.]pid job[.]ended' \
  'private def Job[.]wait [(]job : Job[)] : IO UInt32 := waitOf "command" job[.]tryWait' \
  'let taken ← e[.]state[.]modifyGet fun s => match s[.]fd, s[.]closing with [|] some fd, false => [(]some fd, [{] s with users := s[.]users [+] 1 [}][)] [|] _, _ => [(]none, s[)] let some fd := taken [|] return none try return some [(]← act fd[)] finally let last ← e[.]state[.]modifyGet fun s => if s[.]closing && s[.]users == 1 then [(]s[.]fd, [{] s with fd := none, users := 0 [}][)] else [(]none, [{] s with users := s[.]users - 1 [}][)] if let some fd := last then Os[.]Shell[.]close fd' \
  'let now ← e[.]state[.]modifyGet fun s => if s[.]users == 0 then [(]s[.]fd, [{] s with fd := none, closing := true [}][)] else [(]none, [{] s with closing := true [}][)] if let some fd := now then Os[.]Shell[.]close fd' \
  'unless ← Os[.]Shell[.]threadRoom do throw [(]← Os[.]Shell[.]noThread executable[)] match ← Os[.]Shell[.]trySpawnPiped executable args isolated with [|] [.]error failure => return [.]error failure [|] [.]ok piped =>' \
  'Os[.]Shell[.]setNonblock piped[.]input let errors ← End[.]of piped[.]errors let stderr ← try Os[.]Shell[.]dedicated executable [(]drainTail errors[)] catch failure =>' \
  'killStarted piped[.]pid isolated errors[.]close Os[.]Shell[.]close piped[.]input Os[.]Shell[.]close piped[.]output throw failure return [.]ok [{] pid := piped[.]pid, input := ← End[.]of piped[.]input, output := ← End[.]of piped[.]output, stderr, errorEnd := errors, isolated, ended := ← Std[.]Mutex[.]new none [}]' \
  'def Talk[.]tryWait [(]t : Talk[)] : IO [(]Option UInt32[)] := tryWaitOf "talk" t[.]pid t[.]ended' \
  'def Talk[.]wait [(]t : Talk[)] : IO UInt32 := waitOf "talk" t[.]tryWait' \
  'private def Talk[.]kill [(]t : Talk[)] : IO Unit := signalOf t[.]pid 9 t[.]isolated t[.]ended' \
  'def Talk[.]stop [(]t : Talk[)] : IO Unit := do t[.]hangUp t[.]kill try discard t[.]wait catch _ => pure [(][)] t[.]output[.]close' \
  'match ← talk executable args [(]isolated := true[)] with [|] [.]error failure => throw [(]IO[.]userError s!"could not execute '\''[{]executable[}]'\'': [{]failure[.]why[}]"[)] [|] [.]ok t => let stdout ← try Os[.]Shell[.]dedicated executable [(]consume t[)] catch failure => t[.]stop throw failure discard <[|] t[.]write input t[.]hangUp return [{] talk := t, stdout [}]' \
  'def Feeding[.]poll [{]α : Type[}] [(]pending : IO[.]Ref [(]Option [(]Feeding α[)][)][)] : IO [(]Option [(]Fed α[)][)] := do if let some job[[:space:]]*← pending[.]get then if [(]← IO[.]hasFinished job[.]stdout[)] && [(]← IO[.]hasFinished job[.]talk[.]stderr[)] then if let some exitCode[[:space:]]*← job[.]talk[.]tryWait then pending[.]set none let stdout ← IO[.]ofExcept [(]← IO[.]wait job[.]stdout[)] return some [{] exitCode, stdout, stderr := ← job[.]talk[.]errors [}] return none' \
  'let some job ← pending[.]get [|] return none pending[.]set none let waited ← IO[.]mkRef [(]none : Option UInt32[)] try try job[.]talk[.]kill finally waited[.]set [(]some [(]← job[.]talk[.]wait[)][)] finally discard <[|] IO[.]wait job[.]stdout discard <[|] IO[.]wait job[.]talk[.]stderr let some exitCode ← waited[.]get [|] return none if exitCode == 128 [+] 9 then return none' \
  'if let some job[[:space:]]*← pending[.]get then pending[.]set none try try job[.]talk[.]kill finally discard job[.]talk[.]wait finally discard <[|] IO[.]wait job[.]stdout discard <[|] IO[.]wait job[.]talk[.]stderr'; do
  flat_has "$command_code" "$tie" \
    || fail "owned command lost its process or pipe lifetime contract: $tie"
done

# Pure rendering and summary claims cannot see CLI/terminal IO. Pin the actual
# consumers: `-r`, which takes no argument, lists the remotes file's hosts, which
# `remoteConfig` validates in their order (client.sh), one shared row, palette-only badge styling,
# and styles as Paint.of paints them, of Env.escapes and Env.withColor. A host that listed nothing
# has no row: linger says why, a silent host's lines as the bundle's `unheard` gives them, and lists
# and finds as its `listing` does (one_request), so that `ls -r` exits 1. Prompt sampling shares one
# reply deadline, the client's `summaryMs`, which `patient` holds to the hang bound; a busy
# nonblocking connect remains unknown and cannot authorize stale-socket removal. An attached
# client's sample shares one window for its rows and its notices, and holds the attention of a live
# row whose daemon did not answer within it as `Linger.Display.listing.held` says (`patient`).
cli_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean)"
for tie in \
  'if !remote then return some [[][]] match env[.]remote with [|] none => say env "no transport reaches a remote host: this caller runs none" return none [|] some remote => return some [(]← remote[.]config[)]' \
  'let mut hosts : List [(]String × Option [(]List Serve[.]Record[)][)] := [[][]] for [(][(]host, _[)], output[)] in remotes[.]zip remote[.]toList do match output with [|] [.]records records => hosts := hosts [+][+] [[][(]host, some records[)][]] [|] [.]refused => say env [(]remoteRefusal host[)] hosts := hosts [+][+] [[][(]host, none[)][]] [|] [.]unwelcomed => say env [(]remoteUnwelcomed host[)] hosts := hosts [+][+] [[][(]host, none[)][]] [|] [.]silent errors => for line in Linger[.]App[.]Serve[.]remote[.]unheard host errors do say env line hosts := hosts [+][+] [[][(]host, none[)][]]' \
  'let [(]listed, found[)] := Linger[.]App[.]Serve[.]remote[.]listing hosts let rows := locals [+][+] listed[.]map Linger[.]Display[.]Listing[.]Record[.]fields' \
  'let table ← Names[.]load let records : Linger[.]Session[.]Records := [{] sockets := sockets[.]map [(]·[.]name[)], checkpoints := checkpoints[.]map [(]·[.]name[)], endings := endings[.]map [(]·[.]name[)], entries := table[.]flatMap fun [(]name, id[)] => [[]name, id[]] [}] let shown := Shown[.]rows porcelain [(]rows [+][+] [(]← env[.]source[.]rows records[)][)] return [{] found, shown, after := tidy [(]table[.]map [(]·[.]2[)][)] [(]told := tellSwept env[)] [}]' \
  '[|] [[]"-r"[]], [[][]] => some [(][.]every false true[)] [|] [[]"-r", "--porcelain"[]], [[][]] => some [(][.]every true true[)]' \
  '[|] [.]every porcelain remote => do match ← resolveRemotes env remote with [|] some remotes => cmdList env porcelain remotes' \
  'let paint := Linger[.]Display[.]Listing[.]Paint[.]of [(]Linger[.]Os[.]Env[.]escapes terminal term[)] [(]Linger[.]Os[.]Env[.]withColor terminal [(]← IO[.]getEnv "NO_COLOR"[)] term[)] let named := rows[.]map fun info => info[.]filter fun kv => [(]Linger[.]App[.]cli[.]fields[.]map Linger[.]App[.]Fields[.]Field[.]key[)][.]contains kv[.]1 let ordered := Linger[.]Display[.]listing[.]sort Linger[.]Display[.]Listing[.]statusOf named let width ← humanWidth let home ← accountHome writeAll stdoutFd [(]ByteArray[.]mk [(]Linger[.]Display[.]listing[.]terminalListing paint width [(]ordered[.]map [(]Linger[.]Display[.]Listing[.]atHome home[)][)][)][.]toArray[)]' \
  'def summaryText : IO String := do let rows ← localRows [(]some [(][(]← monotonicMs[)] [+] Linger[.]App[.]client[.]summaryMs[)][)] [(]statusOnly := true[)] return Linger[.]Display[.]status[.]summary [(]rows[.]map fun info => [(]Linger[.]Display[.]Listing[.]statusOf info[)][.]attention[)]' \
  '[|] [.]summary => do return [{] found := [.]done, shown := [.]text [(]← summaryText[)] [}]' \
  'let stopAt := [(]← monotonicMs[)] [+] titleSampleMs let rows ← localRows [(]some stopAt[)] [(]statusOnly := true[)] let statuses := Linger[.]Display[.]listing[.]held Linger[.]Display[.]Listing[.]statusOf previous rows let starts := Linger[.]Display[.]Alert[.]starts rows let announced := Linger[.]Display[.]listing[.]announce since known starts own let told ← if announced[.]isEmpty then pure [[][]] else localRows [(]some stopAt[)] [(]only := some announced[)]' \
  'known := Linger[.]Display[.]Alert[.]known known starts, alerts [}]' \
  '[|] [.]list [.]summary => unless text[.]isEmpty do IO[.]println text' \
  'match ← connectUpsert env s cmd began lookAgain with [|] [.]ok [(][)] => continue' \
  '[|] [[]"--summary"[]], [[][]] => some [.]summary' \
  'if porcelain then IO[.]print [(]Linger[.]Display[.]listing[.]porcelain rows[)] else'; do
  flat_has "$cli_code" "$tie" \
    || fail "listing or prompt bypassed its shared policy: $tie"
done
# `serve` sends a listing's records as `Serve.json` gives them, the records `ls --porcelain`
# prints and the chooser reads back (`listing_exact`), in a result and in every sample.
serve_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Serve.lean)"
for tie in \
  '[|] [.]rows _ rows => [{] base with records[?] := some [(]Linger[.]App[.]Serve[.]json[.]records rows[)] [}]' \
  'discard <[|] stepShared wake [(][.]opened id [(]Linger[.]App[.]Serve[.]json[.]records rows[)][)]' \
  'discard <[|] conn[.]atomically [(]stepShared wake [(][.]sampled [(]Linger[.]App[.]Serve[.]json[.]records rows[)][)][)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve sends a listing's records other than as Serve.json gives them: $tie"
done
# serve's executor starts, steps and reads its connection through `Serve.impl`, the connection the
# headlines state.
for tie in \
  'state : State := Linger[.]App[.]Serve[.]impl[.]init' \
  'let [(]state, effects[)] := Linger[.]App[.]Serve[.]impl[.]step shared[.]state ev' \
  'let [(]state, effects[)] := Linger[.]App[.]Serve[.]impl[.]step s[.]state ev'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve's executor starts or steps its connection other than through Serve.impl: $tie"
done
[ "$(code_count 'Linger[.]App[.]Serve[.]impl[.](watching|subscription) ' Linger/App/WorldCode/Serve.lean)" -eq 5 ] \
  || fail "serve's executor reads its connection's watches or subscription other than through Serve.impl"
# serve's clock ticks once its connection wrote nothing for the interval `pending_noticed` holds to
# `Patience.noticeMs` (`impl.noticeMs`), by which a remote client judges its host's link: `run`
# starts the clock once, with the interval its caller gives, `impl.noticeMs` unless it gives
# another, nothing else starts it, and the program's one call of `run`, `main`'s, gives none, so
# that only the serve suite's probe, which checks the clock without waiting 30 s for each tick,
# makes it tick sooner. It starts once a thread can (`Os.Shell.dedicated`); when none can, `run`
# reads no line, finishes the machine and throws the refusal, which the command answers as linger's
# own failure (`Api.perform`), as it does a writer's.
flat_has "$serve_code" 'def run [(]env : Api[.]Env[)] [(]noticeMs : Nat := Linger[.]App[.]Serve[.]impl[.]noticeMs[)] : IO Api[.]Found := do' \
  && flat_has "$serve_code" 'let ticking ← match ← [(]Os[.]Shell[.]dedicated "serve.s clock" [(]ticker noticeMs m[.]conn m[.]wake stop[)][)][.]toBaseIO with [|] [.]ok ticking => pure ticking [|] [.]error err => stop[.]close discard <[|] m[.]finish env throw err' \
  && [ "$(code_count '(^|[^[:alnum:]_.])ticker ' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'Serve[.]Shell[.]run([^[:alnum:]_]|$)' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  && code_grep '^[[:space:]]+Linger[.]App[.]Serve[.]Shell[.]run env[)]$' Linger/App/WorldCode/Main.lean >/dev/null \
  || fail "serve's clock ticks other than after impl.noticeMs, the interval pending_noticed holds to Patience.noticeMs, or starts other than once a thread can"
# serve's executor follows a watch, an attach or a table as the watch the step opened is
# (`Machine.watching`), the watch `one_request` states the call opens (`Call.watch?`), and never by
# its method's name; it performs each request the step performs on a thread of its own, once, and
# that thread hands the step the request's answer once, unless it follows a watch, whose ending
# answers it (`Event.unwatched`), or no thread can start for it, when the step is handed at once
# that linger failed, as a watch's ending is then (`Machine.unanswered`), so that each ticket the
# step gave is answered once.
! code_grep '"session/(screen|history|attach|table)"' Linger/App/WorldCode/Serve.lean >/dev/null \
  && [ "$(code_count 'stepShared (m[.])?wake [(][.]answered ' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'Os[.]Shell[.]dedicated "serve.s answer" answering[)]' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "serve's executor follows a watch by its method's name, or answers a request other than once"
# serve's sampler and writer start once a thread can, as its other threads do
# (`Os.Shell.dedicated`): a sampler for which none can start leaves the connection unsampled, so
# that a later answer starts it again, and says why on standard error; a writer for which none can
# start throws the refusal, which the command answers as linger's own failure (`Api.perform`).
for tie in \
  'if start then if let [.]error err[[:space:]]*← [(]Os[.]Shell[.]dedicated "serve.s sampler" [(]sampler env conn wake[)][)][.]toBaseIO then conn[.]atomically [(]modify fun s => [{] s with sampling := false [}][)] wake[.]notifyAll tell [{] text := err[.]toString [}]' \
  'let writing ← Os[.]Shell[.]dedicated "serve.s writer" [(]writer emit conn wake[)] return [{] conn, wake, writing [}]'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve's sampler or writer starts other than once a thread can, or a refusal of one goes untold: $tie"
done
# serve's writer wakes when its connection has a turn and takes the first, at its event, as the turns
# `updates_in_turn` states, and reads the turns nowhere else; once the connection is ending it takes
# no turn, and it stops only once the connection drained (`Machine.finish`) or writing failed, so
# that it writes the end of every watch, which the follows queue as the connection ends.
for tie in \
  'return [!]s[.]room[.]outbox[.]isEmpty [|][|] [!]s[.]ended && [!][(]Linger[.]App[.]Serve[.]impl[.]turns s[.]state[)][.]isEmpty [|][|] s[.]drained [|][|] s[.]room[.]broken[)]' \
  'match [(]Linger[.]App[.]Serve[.]impl[.]turns s[.]state[)][.]head[?][.]map Turn[.]event with [|] some ev => if s[.]ended [|][|] s[.]room[.]broken then return none else' \
  '[|] none => if ← conn[.]atomically [(]return [(]← get[)][.]drained [|][|] [(]← get[)][.]room[.]broken[)] then writing := false'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve's writer takes an update other than the first in its turn: $tie"
done
[ "$(code_count 'Linger[.]App[.]Serve[.]impl[.]turns ' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  || fail "serve's executor reads its connection's turns other than to wake its writer and take the first"
# serve reads its standard input, and serve-table its pane's, a line at a time as `Serve.json`
# reads them (`serve_is_jsonrpc`): from the line its reader starts with (`json.start`), each chunk
# through the reader (`json.feed`), and each line it ends read with the bundle's reader of a line's
# text (`Received.read json.readLine`), and does nothing else with it; the end of input drops the
# bytes of a line no newline ended, as `Received.lines` does. No other program module starts or
# feeds the reader or reads a line with another reader, and outside the bundle's module `Received`
# is named only in those two reads: a line read by dot notation (`line.read`), which names no
# `Received.read`, could come from nowhere else.
for tie in \
  'let mut lines := Linger[.]App[.]Serve[.]json[.]start repeat let _ ← poll fds [(]fds[.]map fun _ => POLLIN[)] [(]-1[)] if ← stop then return false match ← read stdinFd 65536 with [|] none => return true [|] some chunk => let [(]next, ended[)] := Linger[.]App[.]Serve[.]json[.]feed lines chunk[.]toList lines := next for line in ended do hear [(]Received[.]read Linger[.]App[.]Serve[.]json[.]readLine line[)] return false' \
  'let mut lines := Linger[.]App[.]Serve[.]json[.]start let mut unreadable : Option IO[.]Error := none repeat let now ← peer[.]atomically get' \
  'match ← [(]read stdinFd 65536[)][.]toBaseIO with [|] [.]error err => unreadable := some err break [|] [.]ok none => break [|] [.]ok [(]some chunk[)] => let [(]next, ended[)] := Linger[.]App[.]Serve[.]json[.]feed lines chunk[.]toList lines := next for line in ended do let asks ← peer[.]atomically do let [(]next, effects[)] := Linger[.]App[.]Serve[.]peer[.]step [(]← get[)] [(][.]pane [(]Received[.]read Linger[.]App[.]Serve[.]json[.]readLine line[)][)] set next tell effects return Table[.]Peer[.]asks effects for ask in asks do m[.]hear env [(][.]ok ask[)] finishing[.]set true let last ← peer[.]atomically get'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve or serve-table reads its input's lines other than as Serve.json reads them: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_])json[.](start|feed)([^[:alnum:]_]|$)' 'Linger/*/CoreCode.lean' \
    'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*.lean')" -eq 4 ] \
  && [ -z "$(code_grep '(^|[^[:alnum:]_])Received[.]read([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' \
    | grep -v -F 'Received.read Linger.App.Serve.json.readLine line)')" ] \
  && [ -z "$(code_grep '(^|[^[:alnum:]_])Received([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/App/CoreCode/Json.lean' \
    | grep -v -F 'Received.read Linger.App.Serve.json.readLine line)')" ] \
  || fail "a program module reads serve's lines outside its two read sites, or a line with another reader of a line's text than Serve.json's readLine"
# A watch's look is the screen its mirror renders and the rows that left it, each through the one
# renderer `capture` uses (`subscriptions_exact`), and a watch attaches, read-only, only over the
# connection `Api.watch` opened, once its daemon said in an info answer on it that it speaks this
# version's protocol (`Wire.admits`), as every attach does, with no size of its own, so that its
# daemon restarts it at each size the session's terminal takes and its mirror lays each repaint out
# at the size the daemon says it shows (`clients_follow_size`); an attach's stream is what the step
# decodes of each read of its connection, each handed with what its request said by then, which a
# read that ends the attach shows in its `closed` (`subscriptions_exact`), which attaches, with no
# size of its own, first on the connection `reachOn` admitted, and a saved screen an attach shows,
# an ended session's or a read-only attach's of a saved one, is its stream's first read, the
# screen's repaint as `Serve.screen`'s paint frames it (`subscriptions_exact`).
for tie in \
  'discard <[|] stepShared wake [(][.]watched id [(]Linger[.]App[.]Serve[.]screen[.]render mirror[)] left[)]' \
  'Linger[.]Session[.]Shell[.]Client[.]sendMsg fd [(][.]attach [.]readOnly 0 0[)]' \
  '[|] [.]sized width height => mirror := mirror[.]resize width[.]toNat height[.]toNat restart := restart[.]map fun [(]before, entered, kept[)] => [(]before[.]resize width[.]toNat height[.]toNat, entered, kept[)]' \
  'leaving conn id number fun woken => do let connected ← watched[.]connect woken let closed ← conn[.]atomically [(]watchClosed id number[)] let some [(]fd, fields[)] := connected [|] return if closed then [.]done else [.]refused try followOn conn id number kind onLook woken fd fields' \
  'reroom wake [(]·[.]queue [[][]] [[][(]fd, [[][.]attach mode 0 0[]][)][]][)]' \
  'discard <[|] stepShared wake [(][.]read id bytes[.]toList [(]← said[.]get[)][)]' \
  'let shown := Linger[.]App[.]Serve[.]screen[.]paint [(]← repaintOf vt[)]' \
  'discard <[|] stepShared wake [(][.]read id shown [(]← said[.]get[)][)]' \
  'let [(]fed, kept[)] := feedLeaving mirror live left'; do
  flat_has "$serve_code" "$tie" \
    || fail "a watch looks or attaches otherwise than through its renderer and its checked connection: $tie"
done
tie='let env := [{] env with left := some left [}] match ← reachOn env s [(][.]attach [.]readOnly [[][]][)] [(]← env[.]waits s[.]name[)] with [|] [.]spoken fd fields => return some [(]fd, fields[)] [|] [.]refused fields => say env [(]Linger[.]App[.]client[.]refusal s[.]name fields[)]'
flat_has "$cli_code" "$tie" \
  || fail "a watch's connection bypasses its daemon's protocol level (wire.admits, as reachOn hears it): $tie"
[ "$(code_count '(Client[.]sendMsg fd [(]|[(]fd, [[])[.]attach ' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  || fail "a watch attaches outside followOn, whose connection Api.watch checked, or an attach outside converseOn, whose connection reachOn admitted"
# A table's look is the grid of the screen the one renderer gives (`table_one_renderer`),
# with what passed since the look before as `Serve.screen` gives it, the history's edit since
# that look's terminal, none at a first look and at a parting's, and the clipboard writes the
# mirror's mediator told (`lookAt`, `table_history`): a local session's, of the screen its
# mirror follows, which keeps the history its repaint replays and its output pushes and hears
# the clipboard writes, drawn anew only in the rows the mirror changed since the last look,
# from the rows that look kept, from none at the first (`Table.look`), which is the grid the
# one renderer draws whole (`Table.look_exact`), a saved one's, of its screen, and a remote
# one's, the look its host's frames give, the grid and what passed (`Serve.remote.tableRelay`),
# held until the table's connection is registered, the latest with what passed at each joined
# (`remote_table_joined`); `session/table` follows its table so, conversing as an attach does
# and, once the session ended, waiting for its mirror's last look, which is the screen the
# program left, so that output that came with the ending is in the last frame however long the
# disk holds up the final screen, and parting with the final screen (`Watched.final`) only where
# the mirror did not see the session end, so that a table that ends as it opens still ends after
# a frame; and `serve-table`
# writes only the lines its peer's step gives (`Serve.peer`, `table_controls`), the hello first,
# and hands its machine only the asks the step gives, until the peer's table ended.
tie='private def finalScreen [(]s : Names[.]Ref[)] : IO [(]Option Terminal[.]Vt[.]Vt[)] := do let deadline := [(]← monotonicMs[)] [+] Linger[.]App[.]client[.]heldNameMs repeat let holder ← Paths[.]holderAt [(]← Paths[.]socketPath s[.]id[)] [(]← Paths[.]daemonLockPath s[.]id[)] let found ← Resume[.]lookFinal s[.]id if found matches [.]missing then if holder == [.]daemon then if ← nap deadline 10 then continue break match Linger[.]App[.]client[.]recover false found with [|] [.]resume ck => return some ck[.]vt [|] _ => break return none'
flat_has "$cli_code" "$tie" \
  || fail "a table that did not see its session end parts with a screen other than the name's final screen, which an ending daemon leaves before it gives the name up, such as a checkpoint it deletes: $tie"
for tie in \
  'private def lookAt [(]grid : Table[.]Grid[)] [(]prev : Option Terminal[.]Vt[.]Vt[)] [(]v : Terminal[.]Vt[.]Vt[)] [(]told : List [(]Option Terminal[.]Mediation[.]Clip[)][)] : Table[.]Look := [{] grid, passed := [{] history := Linger[.]App[.]Serve[.]screen[.]history prev v, clips := Linger[.]App[.]Serve[.]screen[.]clips told [}] [}]' \
  'let mut mirror := Terminal[.]Vt[.]Vt[.]init cols rows let mut scan : Terminal[.]Mediation[.]Scan := [.]ground let mut told : List [(]Option Terminal[.]Mediation[.]Clip[)] := [[][]]' \
  '[|] [.]table => let heard := Terminal[.]Mediation[.]feed [(]mirror[.]feed paint[)] scan live mirror := heard[.]vt scan := heard[.]scan told := told [+][+] heard[.]clips' \
  'if let some found := ending then if !painting then onLook mirror left told true return found return [.]refused' \
  'if !painting then onLook mirror left told false left := [{][}] told := [[][]]' \
  'let onLetIn : IO Unit := do if let some watched := mirror then conn[.]atomically [(]modify fun s => [{] s with mirrors := s[.]mirrors [+] 1 [}][)] let looks : IO Unit := do let drawn ← IO[.]mkRef [(][[][]] : Table[.]Drawn[)] let last ← IO[.]mkRef [(]none : Option Terminal[.]Vt[.]Vt[)] try discard <[|] follow conn id number [.]table [(]fun vt _ told over => do let grid ← drawn[.]modifyGet fun kept => let [(]next, grid[)] := Table[.]look kept vt [(]grid, next[)] let prev ← last[.]swap [(]some vt[)] tableLook conn wake id number [(]lookAt grid prev vt told[)] if over then seen[.]set true[)] watched finally conn[.]atomically [(]modify fun s => [{] s with mirrors := s[.]mirrors - 1 [}][)] wake[.]notifyAll match ← [(]Os[.]Shell[.]dedicated "serve.s mirror" looks[)][.]toBaseIO with' \
  'if let [.]ended _ := outcome then if let some watched := mirror then if let some task[[:space:]]*← mirrored[.]get then discard <[|] IO[.]wait task let final ← if ← seen[.]get then pure none else watched[.]final tablePart conn wake id number [(]final[.]map fun vt => lookAt [(]Linger[.]App[.]Serve[.]screen[.]grid vt[)] none vt [[][]][)] return outcome' \
  'tablePart conn wake id number [(]some [(]lookAt [(]Linger[.]App[.]Serve[.]screen[.]grid vt[)] none vt [[][]][)][)] if hold then' \
  'discard <[|] stepShared wake [(][.]tabled id look[)]' \
  'discard <[|] stepShared wake [(][.]parted id last[)]' \
  '[|] [.]table => followTable env conn wake id number kinds request' \
  '[{] attach := fun _ fd mode mirror => tableOn conn wake id number gate said woken fd mode mirror view := fun _ vt hold => tableShow conn wake id number vt hold looks := some fun look => gate[.]atomically do let [(]registered, held[)] ← get if registered then tableLook conn wake id number look else let passed := held[.]elim look[.]passed fun before => before[.]passed[.]join look[.]passed set [(]false, some [{] look with passed [}][)] [}]' \
  'let [(]state, started[)] := Linger[.]App[.]Serve[.]peer[.]start target readOnly' \
  'let tell [(]effects : List Table[.]Peer[.]Effect[)] : Std[.]AtomicT Table[.]Peer[.]State IO Unit := do for line in Table[.]Peer[.]writes effects do if ![(]← lost[.]get[)] then try emit line catch _ => lost[.]set true wakeLoop' \
  'peer[.]atomically [(]tell started[)] let m ← Machine[.]start fun out => do' \
  'let before ← get let [(]next, effects[)] := Linger[.]App[.]Serve[.]peer[.]step before [(][.]serve out[)] set next tell effects return next[.]opened != before[.]opened [|][|] Linger[.]App[.]Serve[.]peer[.]ended next != Linger[.]App[.]Serve[.]peer[.]ended before if wakes then wakeLoop' \
  'for line in Table[.]Peer[.]asks started do m[.]hear env [(][.]ok line[)]' \
  'let now ← peer[.]atomically get if Linger[.]App[.]Serve[.]peer[.]ended now [|][|] [(]← lost[.]get[)] [|][|] [(]← m[.]broken[)] then break' \
  'let fds := if now[.]opened then #[[]woken, stdoutFd, stdinFd[]] else #[[]woken, stdoutFd[]] let revents ← poll fds [(]if now[.]opened then #[[]POLLIN, 0, POLLIN[]] else #[[]POLLIN, 0[]][)] [(]-1[)]' \
  'if [(]revents[[]1[]][?][.]getD 0[)] &&& [(]POLLERR [|][|][|] POLLHUP[)] != 0 then lost[.]set true break if now[.]opened && [(]revents[[]2[]][?][.]getD 0[)] != 0 then match ← [(]read stdinFd 65536[)][.]toBaseIO with' \
  'let [(]next, effects[)] := Linger[.]App[.]Serve[.]peer[.]step [(]← get[)] [(][.]pane [(]Received[.]read Linger[.]App[.]Serve[.]json[.]readLine line[)][)] set next tell effects return Table[.]Peer[.]asks effects' \
  'let last ← peer[.]atomically get if !Linger[.]App[.]Serve[.]peer[.]ended last then'; do
  flat_has "$serve_code" "$tie" \
    || fail "a table looks other than through the one renderer, or serve-table writes other than its peer's step gives: $tie"
done
[ "$(code_count 'tableLook conn wake id number([[:space:]]|$)' Linger/App/WorldCode/Serve.lean)" -eq 3 ] \
  && [ "$(code_count 'tablePart conn wake id number([[:space:]]|$)' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'stepShared wake [(][.]tabled' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])emit line' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '[(]fun vt _ told over =>' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count 'lookAt ' Linger/App/WorldCode/Serve.lean)" -eq 4 ] \
  && [ "$(code_count 'Table[.]look ' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "a table's look reaches the step other than through tableLook, or serve-table writes outside its peer's step"
# A table's mirror attaches once the session's daemon let the table in, at the first message on
# the table's connection that does not end its attach, its repaint, and once for each table: the
# mirror's task starts at one place, in that hook, which converseOn runs once and an attach leaves
# empty, and a table let in has heard its daemon, so its attach is not `unanswered` and it looks at
# the name no more (`Api.cmdAttach`; client.sh pins `heard`). So no watch of the table's sees the
# session before the table does: a session that ends first was seen by none, so its daemon keeps
# the checkpoint the table looks at again, and a detach closes the table's connection with its
# mirror's (the table suite's held checks). A mirror is counted from that hook to its looks' end
# (`Shared.mirrors`), or to the refusal of a thread for them (`Os.Shell.dedicated`), which `serve`
# waits for before it exits.
for tie in \
  'let onAttached : IO Unit := gate[.]atomically do let [(]_, held[)] ← get set [(]true, [(]none : Option Table[.]Look[)][)] if let some look := held then tableLook conn wake id number look let onLetIn : IO Unit := do' \
  'match ← [(]Os[.]Shell[.]dedicated "serve.s mirror" looks[)][.]toBaseIO with [|] [.]ok task => mirrored[.]set [(]some task[)] [|] [.]error err => conn[.]atomically [(]modify fun s => [{] s with mirrors := s[.]mirrors - 1 [}][)] wake[.]notifyAll throw err let outcome ← converseOn conn wake id number said woken fd mode onAttached onLetIn' \
  'let mut heard := false let mut letIn := false repeat' \
  'if let some outcome := endingIn messages then return outcome if !letIn && !messages[.]isEmpty then letIn := true onLetIn return [.]detached finally' \
  'attach := fun _ fd mode _ => converseOn conn wake id number said woken fd mode [(]pure [(][)][)] [(]pure [(][)][)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "a table's mirror starts other than once its daemon let the table in, once for each table: $tie"
done
[ "$(code_count 'Os[.]Shell[.]dedicated "serve.s mirror" looks[)]' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])onLetIn([^[:alnum:]_]|$)' Linger/App/WorldCode/Serve.lean)" -eq 4 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])letIn :=' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])mirrors :=' Linger/App/WorldCode/Serve.lean)" -eq 3 ] \
  || fail "a table's mirror starts other than from the hook its connection runs once its daemon let the table in, or is counted other than from that hook to its looks' end"
# serve-table's loop wakes on a pair of its own, which a writer the table started may still wake
# once the table has ended by an error, its machine's writer running on: every wake and the close
# take the waker's lock, a wake writes only while the pair is open, and the table closes the pair
# once, last (the table suite's waker checks). A follow, and a table's mirror, wakes on one of its
# own so (`leaving`), as each of its waits on a session's daemon polls it beside the connection, the
# attach's and the watch's looks for that daemon among them (`Api.Env.left`): the step that closes
# its watch wakes it, as the connection's ending wakes each, so that `serve` ends, and a watch is
# let go, whatever the session's daemon does, as one a signal stopped answers nobody. The serve
# suite closes two of each at a stopped daemon, and ends its input with two more of each open.
for tie in \
  'def Waker[.]wake [(]w : Waker[)] : IO Unit := w[.]opened[.]atomically do if ← get then try discard <[|] write w[.]waking [(]ByteArray[.]mk #[[]1[]][)] 0 catch _ => pure [(][)]' \
  'def Waker[.]close [(]w : Waker[)] : IO Unit := w[.]opened[.]atomically do if ← get then set false Os[.]Shell[.]close w[.]woken Os[.]Shell[.]close w[.]waking' \
  'let waker ← Waker[.]new let woken := waker[.]woken try let wakeLoop : IO Unit := waker[.]wake' \
  'private def leaving [{]α : Type[}] [(]conn : Std[.]Mutex Shared[)] [(]id : Id[)] [(]number : Nat[)] [(]act : UInt32 → IO α[)] : IO α := do let waker ← Waker[.]new try conn[.]atomically do modify fun s => [{] s with leaves := s[.]leaves [+][+] [[][(]number, waker[)][]] [}] if ← watchClosed id number then waker[.]wake act waker[.]woken finally conn[.]atomically [(]modify fun s => [{] s with leaves := s[.]leaves[.]filter fun [(]entry : Nat × Waker[)] => entry[.]2[.]woken != waker[.]woken [}][)] waker[.]close' \
  'private def heardFrom [(]fd woken : UInt32[)] : IO Bool := do let revents ← poll #[[]fd, woken[]] #[[]POLLIN, POLLIN[]] [(]-1[)] return [(]revents[[]0[]][?][.]getD 0[)] != 0' \
  'private def wakeWatch [(]key : Id[)] : Std[.]AtomicT Shared IO Unit := do let s ← get if let some [(]number, _[)] := s[.]followed[.]lookup key then for [(]holder, waker[)] in s[.]leaves do if holder == number then waker[.]wake' \
  'unless ← heardFrom fd woken do if ← conn[.]atomically [(]watchClosed id number[)] then return [.]done continue' \
  '[(]watchClosed id number[)] if closed then return [.]detached unless ← heardFrom fd woken do continue' \
  'leaving conn id number fun woken => [(]·[.]found[)] <[$]> Api[.]perform [{] env with left := some woken, tty := some [{] tty woken with asks := some asks [}] [}] request' \
  'modify fun s => [{] s with ended := true [}] for [(]_, waker[)] in [(]← get[)][.]leaves do waker[.]wake[)] m[.]wake[.]notifyAll' \
  'finally waker[.]close[[:space:]]+end Linger[.]App[.]Serve[.]Shell'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve-table's loop or a follow is woken, or its pair closed, other than under the waker's lock, or a wait of a follow on a session's daemon outlasts its watch: $tie"
done
[ "$(code_count '(write|writeAll) [(]?[[:alnum:]_.]*waking' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count 'socketPair' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])leaving conn id number fun woken =>' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count '← heardFrom fd woken' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  || fail "serve wakes a loop on a pair other than through the waker, or a follow waits on a session's daemon other than until its watch closed"
# A subscription's id names one watch, attach or table at a time (`subscriptions_exact` states the
# step, which closes one before it opens another under the id): the step that opens one numbers
# its follow, and the one that closes it wakes the follow and unregisters it and the connections it
# registered (`Shared.followed`, `wakeWatch`); a follow registers a connection,
# and hands the step a look, a read, a parting, a host's answer or its ending, only while it holds
# its watch (`holds`), the closing check of each of its waits being that it holds it no more
# (`watchClosed`), and a watch's connection is updated and let go by its own descriptor, so that
# nothing an ending follow or a connection it still holds open tells reaches a later watch,
# attach or table with the same id.
for tie in \
  'private def holds [(]id : Id[)] [(]number : Nat[)] : Std[.]AtomicT Shared IO Bool := do return [(][(]← get[)][.]followed[.]lookup id[)][.]map [(]fun [(]entry : Nat × IO[.]Ref [(]List Bool[)][)] => entry[.]1[)] == some number' \
  'private def watchClosed [(]id : Id[)] [(]number : Nat[)] : Std[.]AtomicT Shared IO Bool := do let s ← get return ![(]← holds id number[)] [|][|] s[.]ended [|][|] s[.]room[.]broken' \
  'for [(]key, _[)] in shared[.]state[.]watches do if [(]Linger[.]App[.]Serve[.]impl[.]watching state key[)][.]isNone then wakeWatch key modify fun s => [{] s with followed := s[.]followed[.]filter fun [(]entry : Id × Nat × IO[.]Ref [(]List Bool[)][)] => entry[.]1 != key watchers := s[.]watchers[.]filter fun [(]entry : Id × UInt32 × Bool[)] => entry[.]1 != key attached := s[.]attached[.]filter fun [(]entry : Id × UInt32[)] => entry[.]1 != key [}] for [(]key, _[)] in state[.]watches do if [(]Linger[.]App[.]Serve[.]impl[.]watching shared[.]state key[)][.]isNone then let kinds ← IO[.]mkRef [(][[][]] : List Bool[)] modify fun s => [{] s with followed := s[.]followed [+][+] [[][(]key, s[.]follows, kinds[)][]], follows := s[.]follows [+] 1 [}] return' \
  'let s ← get let performs := performs[.]map fun [(]asker, request, bytes, client[)] => [(]asker, request, bytes, client, match asker with [|] [.]stream id => match s[.]followed[.]lookup id, [(]Linger[.]App[.]Serve[.]impl[.]watching s[.]state id[)][.]bind Follow[.]of[?] with [|] some [(]number, kinds[)], some follow => some [(]id, number, kinds, follow[)] [|] _, _ => none [|] [.]call _ => none[)]' \
  'if let some [(]id, number, kinds, follow[)] := followed then match follow with [|] [.]watch history => followWatch env conn wake id number history request [|] [.]attach => followAttach env conn wake id number kinds request [|] [.]table => followTable env conn wake id number kinds request return' \
  'let held ← conn[.]atomically do let held ← holds id number if held then modify fun s => [{] s with watchers := s[.]watchers[.]filter [(]·[.]1 != id[)] [+][+] [[][(]id, fd, false[)][]] [}] return held unless held do return [.]done' \
  'if entry[.]1 = id ∧ entry[.]2[.]1 = fd then [(]id, fd, false[)] else entry [}] watchClosed id number' \
  'conn[.]atomically do if ← holds id number then askWatcher id dirty := false' \
  'watchers := s[.]watchers[.]filter fun [(]entry : Id × UInt32 × Bool[)] => entry[.]1 != id [|][|] entry[.]2[.]1 != fd [}][)] close fd' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]watched id' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]read id bytes[.]toList [(]← said[.]get[)][)]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]read id shown [(]← said[.]get[)][)]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]tabled id look[)]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]parted id last[)]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]replied id answer[)]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]unwatched id found said[)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "an ending follow, or a connection it still holds open, can reach a later subscription under its id: $tie"
done
[ "$(code_count 'stepShared wake [(][.](watched|unwatched|read|tabled|replied) ' Linger/App/WorldCode/Serve.lean)" -eq 6 ] \
  || fail "a follow's look, read, host's answer or ending reaches the step other than while it holds its watch"
# Every follow `serve` counts ends counted over, so that it can tell when its connection drained
# (`Machine.finish`): the step that opens a watch, an attach or a table, in `hear`'s atomic block,
# counts its follow (`Shared.following`), and nothing that can throw stands between that block and
# the threads it starts (`spawn`, `BaseIO`); each follow catches whatever its performance throws
# and then ends in `unfollow`, which, in one atomic block, tells the step how it ended while it
# holds the watch and counts it over, as one for which no thread can start ends there at once
# (`Machine.unanswered`). That block steps the state and queues what the step writes,
# and writes nothing on the output, so that a failed output cannot keep it from the count.
for tie in \
  'modify fun s => [{] s with following := s[.]following [+] performs[.]countP fun [(]_, _, _, _, follow[)] => follow[.]isSome [}] return performs[)] let spawn : BaseIO Unit := do m[.]wake[.]notifyAll for [(]asker, request, bytes, client, follow[)] in performs do let answering := answer env m[.]conn m[.]wake asker request bytes client follow if let [.]error err[[:space:]]*← [(]Os[.]Shell[.]dedicated "serve.s answer" answering[)][.]toBaseIO then m[.]unanswered asker follow err spawn[[:space:]]+/--' \
  'private def Machine[.]unanswered [(]m : Machine[)] [(]asker : Asker[)] [(]followed : Option [(]Id × Nat × IO[.]Ref [(]List Bool[)] × Follow[)][)] [(]err : IO[.]Error[)] : BaseIO Unit := do let said := Linger[.]App[.]Serve[.]screen[.]push saidCap [(][{][}] : Log String[)] err[.]toString let found := Linger[.]App[.]cli[.]noThread let ending : IO Unit := match followed with [|] some [(]id, number, _, _[)] => unfollow m[.]conn m[.]wake id number found said [|] none => do m[.]conn[.]atomically do discard <[|] stepShared m[.]wake [(][.]answered asker found [(]shows [.]nothing found said[)][)] m[.]wake[.]notifyAll discard <[|] ending[.]toBaseIO' \
  'private def unfollow [(]conn : Std[.]Mutex Shared[)] [(]wake : Std[.]Condvar[)] [(]id : Id[)] [(]number : Nat[)] [(]found : Api[.]Found[)] [(]said : Log String[)] : IO Unit := do conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]unwatched id found said[)] modify fun s => [{] s with following := s[.]following - 1 [}] wake[.]notifyAll' \
  'let found ← try Api[.]watch env target [(]follow conn id number [(]if history then [.]history else [.]screen[)] [(]fun mirror left _ _ => look conn wake id number mirror left[)][)] catch _ => pure [.]unknown unfollow conn wake id number found [(]← said[.]get[)]' \
  'let found ← try leaving conn id number fun woken => [(]·[.]found[)] <[$]> Api[.]perform [{] env with left := some woken, tty := some [{] tty woken with asks := some asks [}] [}] request catch _ => pure [.]unknown unfollow conn wake id number found [(]← said[.]get[)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "a follow serve counts can end other than counted over: $tie"
done
[ "$(code_count '(^|[^[:alnum:]_.])following :=' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])unfollow ' Linger/App/WorldCode/Serve.lean)" -eq 4 ] \
  && [ "$(code_count 'stepShared wake [(][.]unwatched ' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "serve counts a follow other than at the step that opens it, or counts it over other than as it tells the step how it ended"
# A control's answer means what happened (`controls_reach`, `Fenced`): an attach or a table
# registers the connection its keys and size go on, its attach queued there first, before anything
# that follows it starts, so a control the step relays finds it and goes after the attach; one
# relayer writes on that connection what the steps relay on it, in the order they were queued, so
# the `info` after a control's frames, whose `done`
# confirms it, reaches the daemon after them (`Link.heard`), and nothing else writes on it, each
# write waiting for the daemon to take it with no deadline (`Client.relayMsg`), on the relayer's
# own thread, so that a daemon that reads nothing holds back the keys, which the room then holds
# back from the lines (`Shared.free`), and none of them is dropped, as no other writer waits so; it
# parts once that connection ends, and lets it go once its relayer wrote what waits, and a saved
# screen's view parts as it is shown, so nothing is relayed that no connection takes
# (`Event.parted`); one whose daemon hung up on its connection, as a daemon does on a client that
# does not read, parts before the next line is stepped, one whose relay fails to be written parts
# then, and one for which no thread can start to relay on its connection parts at once, its
# connection let go, so a control that cannot reach its session is refused and one that awaits its daemon
# is answered that it did not confirm it (`Link.settle`). Once its input ended, which the step hears
# first (`Event.ended`), the connection ends once its lines wait on no ticket and no listing
# (`awaiting`), no watch, attach or table it holds waits for the answer of its request (`asking`,
# what `Follow.of?` follows, exactly the watches `Watch.Unanswered` holds of: `asked`, `attaching`
# and `tabling`), and no control awaits its daemon or its host, or `replySilenceMs` after input
# ended, or at once when no thread can start to time that silence, when each attach or table that
# still awaits parts; or once writing failed. Then each
# follow ends, and the connection drains (`Shared.drained`) once it holds no watch, no follow runs
# and nothing waits to be written, or once writing failed, which no write past it can make good, so
# that its writer, which stops only then, writes the end of every watch.
for tie in \
  'private def hungUp [(]fd : UInt32[)] : IO Bool := do let revents ← poll #[[]fd[]] #[[]POLLIN[]] 0 return [(]revents[[]0[]][?][.]getD 0[)] &&& [(]POLLHUP [|][|][|] POLLERR[)] != 0' \
  'for [(]key, fd[)] in [(]← get[)][.]attached do if ← hungUp fd then discard <[|] stepShared m[.]wake [(][.]parted key none[)] let performs ← stepShared m[.]wake [(][.]received read[)]' \
  'let held ← conn[.]atomically do let held ← holds id number if held then modify fun s => [{] s with attached := s[.]attached[.]filter [(]·[.]1 != id[)] [+][+] [[][(]id, fd[)][]] [}] reroom wake [(]·[.]queue [[][]] [[][(]fd, [[][.]attach mode 0 0[]][)][]][)] return held unless held do close fd return [.]detached let relaying ← match ← [(]Os[.]Shell[.]dedicated "serve.s relayer" [(]relayer conn wake id fd[)][)][.]toBaseIO with [|] [.]ok relaying => pure relaying [|] [.]error err => conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]parted id none[)] modify fun s => [{] s with attached := s[.]attached[.]filter [(]· != [(]id, fd[)][)] [}] reroom wake [(]·[.]lost fd[)] wake[.]notifyAll close fd throw err try onAttached let mut dec' \
  '[|] [.]relay key _ messages [|] [.]forward key _ messages => [(]shared[.]attached[.]lookup key[)][.]map fun fd => [(]fd, messages[)]' \
  'modify fun s => [{] s with state [}] reroom wake [(]·[.]queue sent relayed[)]' \
  'private def Room[.]queue [(]r : Room[)] [(]sent : List ExactJSON[.]Value[)] [(]relayed : List [(]UInt32 × List Linger[.]Session[.]Wire[.]Msg[)][)] : Room := [{] r with outbox := r[.]outbox [+][+] sent, relays := r[.]relays [+][+] relayed [}]' \
  'let some messages := [(]← get[)][.]room[.]next fd [|] return none reroom wake [(]·[.]relayed fd[)] return some messages[)]' \
  'private def Room[.]next [(]r : Room[)] [(]fd : UInt32[)] : Option [(]List Linger[.]Session[.]Wire[.]Msg[)] := match r[.]relays[.]span [(]·[.]1 != fd[)] with [|] [(]_, [(]_, messages[)] :: _[)] => some messages [|] _ => none' \
  'private def Room[.]relayed [(]r : Room[)] [(]fd : UInt32[)] : Room := match r[.]relays[.]span [(]·[.]1 != fd[)] with [|] [(]before, _ :: after[)] => [{] r with relays := before [+][+] after [}] [|] _ => r' \
  'try for message in messages do Linger[.]Session[.]Shell[.]Client[.]relayMsg fd message catch _ => conn[.]atomically do reroom wake [(]·[.]lost fd[)] if [(]← get[)][.]attached[.]contains [(]id, fd[)] then discard <[|] stepShared wake [(][.]parted id none[)] wake[.]notifyAll' \
  'private def Room[.]lost [(]r : Room[)] [(]fd : UInt32[)] : Room := [{] r with relays := r[.]relays[.]filter [(]·[.]1 != fd[)] [}]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]parted id none[)] modify fun s => [{] s with attached := s[.]attached[.]filter [(]· != [(]id, fd[)][)] [}] wake[.]notifyAll discard <[|] IO[.]wait relaying close fd' \
  'discard <[|] stepShared wake [(][.]read id shown [(]← said[.]get[)][)] discard <[|] stepShared wake [(][.]parted id none[)]' \
  'private def awaits [(]s : State[)] : Bool := s[.]watches[.]any fun [(]_, w[)] => w[.]link[?][.]any [(]!·[.]settle[.]isEmpty[)]' \
  'private def asking [(]s : State[)] : Bool := s[.]watches[.]any fun [(]_, w[)] => [(]Follow[.]of[?] w[)][.]isSome' \
  'private def Follow[.]of[?] : Watch Session[.]wire[.]D → Option Follow [|] [.]asked history => some [(][.]watch history[)] [|] [.]attaching [.][.] => some [.]attach [|] [.]tabling [.][.] => some [.]table [|] _ => none' \
  'private def Machine[.]finish [(]m : Machine[)] [(]env : Api[.]Env[)] : IO Api[.]Found := do discard <[|] m[.]conn[.]atomically [(]stepShared m[.]wake [.]ended[)]' \
  'let silenced : IO Unit := do m[.]conn[.]atomically [(]modify fun s => [{] s with silent := true [}][)] m[.]wake[.]notifyAll let timer : IO Unit := do discard <[|] nap deadline silence silenced if let [.]error err[[:space:]]*← [(]Os[.]Shell[.]dedicated "serve.s silence timer" timer[)][.]toBaseIO then silenced env[.]say [{] text := err[.]toString [}]' \
  'm[.]conn[.]atomicallyOnce m[.]wake [(]do let s ← get return awaiting Linger[.]App[.]Serve[.]impl[.]lines Linger[.]App[.]Serve[.]impl[.]listings s[.]state == 0 && [!]asking s[.]state && [(][!]awaits s[.]state [|][|] s[.]silent[)] [|][|] s[.]room[.]broken[)] [(]do for [(]key, w[)] in [(]← get[)][.]state[.]watches do if w[.]link[?][.]any [(]!·[.]settle[.]isEmpty[)] then discard <[|] stepShared m[.]wake [(][.]parted key none[)]' \
  'm[.]conn[.]atomicallyOnce m[.]wake [(]do let s ← get return s[.]state[.]watches[.]isEmpty && s[.]following == 0 && s[.]room[.]outbox[.]isEmpty [|][|] s[.]room[.]broken[)] [(]modify fun s => [{] s with drained := true [}][)] m[.]wake[.]notifyAll discard <[|] IO[.]wait m[.]writing m[.]conn[.]atomicallyOnce m[.]wake [(]return [!][(]← get[)][.]sampling && [(]← get[)][.]following == 0 && [(]← get[)][.]mirrors == 0[)] [(]pure [(][)][)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "a control's answer can say what did not happen: $tie"
done
[ "$(code_count 'stepShared (m[.])?wake [(][.]parted' Linger/App/WorldCode/Serve.lean)" -eq 7 ] \
  && [ "$(code_count 'converseOn conn wake id number said woken fd mode' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'Client[.]sendMsg fd' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'relayMsg' 'Linger/*.lean')" -eq 2 ] \
  && [ "$(code_count 'Client[.]relayMsg fd message' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count 'stepShared m[.]wake [.]ended' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])(ended|drained) :=' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && ! code_grep '(^|[^[:alnum:]_])inFlight([^[:alnum:]_]|$)' Linger/App/WorldCode/Serve.lean >/dev/null \
  || fail "an attach or a table parts other than as its connection ends, its saved screen is shown, its daemon hung up on it, a relay on it fails or input ended, its connection is written other than by its relayer, a write waits with no deadline other than the relayer's, or serve ends other than once its input ended as the step hears it"
# A line waits for room (`Shared.free`: the tickets and the listings its lines wait on and the
# messages and relays waiting fewer than `maxInFlight` together, or writing failed) and hears each
# change that makes some: the room changes only through `reroom`, which wakes every thread that
# waits on the connection, so a relayer that takes what waited wakes a reader that waits, though the
# daemon sends nothing back and no request answers. The room is written in `reroom` alone, each
# change one of its transitions (`Room`), and nothing writes the shared state whole: each `modify`
# changes the fields it names, and each `set` sets another mutex's state, a table's gate's,
# serve-table's peer's or its waker's, as ties above pin.
tie='private def reroom [(]wake : Std[.]Condvar[)] [(]change : Room → Room[)] : Std[.]AtomicT Shared IO Unit := do modify fun s => [{] s with room := change s[.]room [}] wake[.]notifyAll[[:space:]]+/--'
flat_has "$serve_code" "$tie" \
  || fail "the room of serve's connection changes without waking what waits for some: $tie"
# It reads a line only while the tickets its lines wait on, the listings its subscriptions wait on
# and the messages and relays waiting are fewer than the spec's `maxInFlight` together, so that the
# first two alone are (`awaiting`, as `Roomy` says of the runs `lines_bounded` bounds), read under
# the lock of the step that hears the line: the wait's predicate and the step are one atomic
# section, and the executor has no cap of its own. A watch's, an attach's or a table's request,
# which its follow answers, takes no room: the state holds at most `maxWatches` of them.
for tie in \
  'private def Shared[.]free [(]s : Shared[)] : Bool := s[.]room[.]broken [|][|] awaiting Linger[.]App[.]Serve[.]impl[.]lines Linger[.]App[.]Serve[.]impl[.]listings s[.]state [+] s[.]room[.]outbox[.]length [+] s[.]room[.]relays[.]length < maxInFlight' \
  'm[.]conn[.]atomicallyOnce m[.]wake [(]return [(]← get[)][.]free[)] [(]do if [(]← get[)][.]room[.]broken then return [[][]] for [(]key, fd[)] in [(]← get[)][.]attached do'; do
  flat_has "$serve_code" "$tie" \
    || fail "a line waits for other room than the tickets and listings its lines wait on and the messages and relays waiting below their cap together, read with the step that hears it: $tie"
done
! code_grep '(^|[^[:alnum:]_.])def maxInFlight([^[:alnum:]_]|$)' Linger/App/WorldCode/Serve.lean >/dev/null \
  && [ "$(code_count '[(]← get[)][.]free[)]' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "serve's executor caps what it waits on other than by the spec's maxInFlight, or waits for room elsewhere than before the step that hears a line"

serve_with="$(printf '%s\n' "$serve_code" \
  | awk '{ n += gsub(/(^|[^[:alnum:]_.])modify fun s => [{] s with /, "&") } END { print n + 0 }')"
[ "$(code_count '(^|[^[:alnum:]_.])room([.][[:alnum:]_]+)?[[:space:]]*:=' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && ! code_grep '(with|,)[[:space:]]+room[[:space:]]*([,}]|$)' Linger/App/WorldCode/Serve.lean >/dev/null \
  && ! code_grep '(^|[^[:alnum:]_.])(modifyGet|getModify|modifyThe|MonadState|MonadStateOf|StateT|Shared[.]mk|Room[.]mk)([^[:alnum:]_]|$)' Linger/App/WorldCode/Serve.lean >/dev/null \
  && [ "$(code_count '(^|[^[:alnum:]_.])set ' Linger/App/WorldCode/Serve.lean)" -eq 5 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])modify ' Linger/App/WorldCode/Serve.lean)" -eq "$serve_with" ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])reroom ' Linger/App/WorldCode/Serve.lean)" -eq "$(($(code_count '(^|[^[:alnum:]_.])reroom (m[.])?wake [(]·[.][[:alnum:]_]+' Linger/App/WorldCode/Serve.lean) + 1))" ] \
  || fail "serve's executor writes its connection's room, or its shared state whole, other than through reroom, which wakes what waits for room"
