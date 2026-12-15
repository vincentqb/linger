# Terminal loops and remote discovery own helpers through this one executor. Reap only
# after both pipes close; clear ownership before a reader error can throw.
# Cancellation can first request cooperative cleanup. It always force-retires
# the isolated group before reaping its reserved leader PID, then joins both
# readers even when termination or reaping throws. A finished job is retired so too, and answers
# only when its leader ended by itself, not by the retirement's signal 9.
command_code="$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode/Command.lean)"
for tie in \
  'IO[.]Process[.]spawn [{] cmd := executable, args, stdin := [.]null, stdout := [.]piped, stderr := [.]piped, setsid := true [}] let stdout ← IO[.]asTask child[.]stdout[.]readToEnd Task[.]Priority[.]dedicated let stderr ← IO[.]asTask child[.]stderr[.]readToEnd Task[.]Priority[.]dedicated return [{] child, stdout, stderr [}]' \
  'IO[.]Process[.]spawn [{] cmd := executable, args, stdin := [.]piped, stdout := [.]piped, stderr := [.]piped, setsid := true [}] let [(]stdin, child[)] ← spawned[.]takeStdin let stdout ← IO[.]asTask child[.]stdout[.]readToEnd Task[.]Priority[.]dedicated let stderr ← IO[.]asTask child[.]stderr[.]readToEnd Task[.]Priority[.]dedicated' \
  'IO[.]Process[.]spawn [{] cmd := executable, args, stdin := [.]null, stdout := [.]piped, stderr := [.]piped, setsid := true [}] let stdout ← IO[.]asTask [(]readLimited child[.]stdout limit[)] Task[.]Priority[.]dedicated let stderr ← IO[.]asTask [(]readLimited child[.]stderr [(]64 [*] 1024[)][)] Task[.]Priority[.]dedicated return [{] child, stdout, stderr [}]' \
  'let chunk ← handle[.]read 4096 if chunk[.]isEmpty then break if !exceeded && bytes[.]size [+] chunk[.]size ≤ limit then bytes := bytes [+][+] chunk else exceeded := true' \
  'if exceeded then throw [(]IO[.]userError s!"command output exceeds [{]limit[}] bytes"[)] let some text := String[.]fromUTF8[?] bytes [|] throw [(]IO[.]userError "command output is not UTF-8"[)] return text' \
  'def poll [(]pending : IO[.]Ref [(]Option Job[)][)] : IO [(]Option IO[.]Process[.]Output[)] := do if let some job[[:space:]]*← pending[.]get then if [(]← IO[.]hasFinished job[.]stdout[)] && [(]← IO[.]hasFinished job[.]stderr[)] then if let some exitCode[[:space:]]*← job[.]child[.]tryWait then pending[.]set none let stdout ← IO[.]ofExcept [(]← IO[.]wait job[.]stdout[)] let stderr ← IO[.]ofExcept [(]← IO[.]wait job[.]stderr[)] return some [{] exitCode, stdout, stderr [}] return none' \
  'if let some job[[:space:]]*← pending[.]get then pending[.]set none try try try if graceMs > 0 then Os[.]Shell[.]kill job[.]child[.]pid 15 let deadline := [(]← Os[.]Shell[.]monotonicMs[)] [+] graceMs repeat if [(]← IO[.]hasFinished job[.]stdout[)] && [(]← IO[.]hasFinished job[.]stderr[)] then break unless ← Os[.]Shell[.]nap deadline 5 do break finally retireGroup job finally discard job[.]child[.]wait finally discard <[|] IO[.]wait job[.]stdout discard <[|] IO[.]wait job[.]stderr' \
  'let some job ← pending[.]get [|] return none pending[.]set none let waited ← IO[.]mkRef [(]none : Option UInt32[)] try try retireGroup job finally waited[.]set [(]some [(]← job[.]child[.]wait[)][)] finally discard <[|] IO[.]wait job[.]stdout discard <[|] IO[.]wait job[.]stderr let some exitCode ← waited[.]get [|] return none if exitCode == 128 [+] 9 then return none' \
  'private def retireGroup [(]job : Job[)] : IO Unit := do try job[.]child[.]kill catch err => match err with [|] [.]permissionDenied [.][.] [|] [.]noSuchThing [.][.] => Os[.]Shell[.]kill job[.]child[.]pid 9 [|] _ => throw err try discard <[|] Os[.]Shell[.]signalGroup job[.]child[.]pid 9 catch _ => pure [(][)]' \
  'IO[.]Process[.]spawn [{] cmd := executable, args, stdin := [.]piped, stdout := [.]piped, stderr := [.]piped, setsid := isolated [}] let [(]stdin, child[)] ← spawned[.]takeStdin let stderr ← IO[.]asTask [(]readLimited child[.]stderr [(]64 [*] 1024[)][)] Task[.]Priority[.]dedicated return [{] child, input := ← IO[.]mkRef [(]some stdin[)], stderr, isolated [}]' \
  'def Talk[.]stop [(]t : Talk[)] : IO Unit := do t[.]hangUp try if t[.]isolated then try discard <[|] Os[.]Shell[.]signalGroup t[.]child[.]pid 9 catch _ => pure [(][)] t[.]child[.]kill catch _ => pure [(][)] try discard t[.]child[.]wait catch _ => pure [(][)]'; do
  flat_has "$command_code" "$tie" \
    || fail "owned command lost its process or pipe lifetime contract: $tie"
done

# Pure rendering and summary claims cannot see CLI/terminal IO. Pin the actual
# consumers: `-r`, which takes no argument, lists the remotes file's hosts, which
# `remoteConfig` validates in their order (client.sh), one shared row, palette-only badge styling,
# and styles as Paint.of paints them, of Env.escapes and Env.withColor. A host that does not answer
# in time is one `?` record, its `host` with the status no answer gives. Prompt sampling shares one
# reply deadline, the client's `summaryMs`, which `patient` holds to the hang bound; a busy
# nonblocking connect remains unknown and cannot authorize stale-socket removal. An attached
# client's sample shares one window for its rows and its notices, and holds the attention of a live
# row whose daemon did not answer within it as `Linger.Display.listing.held` says (`patient`).
cli_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean)"
for tie in \
  'if !remote then return some [[][]] match env[.]remote with [|] none => say env "no transport reaches a remote host: this caller runs none" return none [|] some remote => return some [(]← remote[.]config[)]' \
  'for [(][(]host, _[)], output[)] in remotes[.]zip remote[.]toList do match output with [|] none => rows := rows [+][+] [[][(]"host", host[)] :: Linger[.]Display[.]Listing[.]statusFields [(]Linger[.]Display[.]status[.]classify [{] known := false [}][)][]] [|] some [(][.]records records[)] => rows := rows [+][+] [(]Linger[.]App[.]Serve[.]remote[.]rows host records[)][.]map Linger[.]Display[.]Listing[.]Record[.]fields [|] some [.]refused => say env [(]remoteRefusal host[)]' \
  '[|] [[]"-r"[]], [[][]] => some [(][.]every false true[)] [|] [[]"-r", "--porcelain"[]], [[][]] => some [(][.]every true true[)]' \
  '[|] [.]every porcelain remote => do match ← resolveRemotes env remote with [|] some remotes => cmdList env porcelain remotes' \
  'let paint := Linger[.]Display[.]Listing[.]Paint[.]of [(]Linger[.]Os[.]Env[.]escapes terminal term[)] [(]Linger[.]Os[.]Env[.]withColor terminal [(]← IO[.]getEnv "NO_COLOR"[)] term[)] let named := rows[.]map fun info => [(]match info[.]lookup "name", info[.]lookup "host" with [|] none, some host => [(]"name", "@" [+][+] host[)] :: info [|] _, _ => info[)][.]filter fun kv => [(]Linger[.]App[.]cli[.]fields[.]map Linger[.]App[.]Fields[.]Field[.]key[)][.]contains kv[.]1 let ordered := Linger[.]Display[.]listing[.]sort Linger[.]Display[.]Listing[.]statusOf named let width ← humanWidth let home ← accountHome writeAll stdoutFd [(]ByteArray[.]mk [(]Linger[.]Display[.]listing[.]terminalListing paint width [(]ordered[.]map [(]Linger[.]Display[.]Listing[.]atHome home[)][)][)][.]toArray[)]' \
  'def summaryText : IO String := do let rows ← localRows [(]some [(][(]← monotonicMs[)] [+] Linger[.]App[.]client[.]summaryMs[)][)] [(]statusOnly := true[)] return Linger[.]Display[.]status[.]summary [(]rows[.]map fun info => [(]Linger[.]Display[.]Listing[.]statusOf info[)][.]attention[)]' \
  '[|] [.]summary => do return [{] found := [.]done, shown := [.]text [(]← summaryText[)] [}]' \
  'let stopAt := [(]← monotonicMs[)] [+] titleSampleMs let rows ← localRows [(]some stopAt[)] [(]statusOnly := true[)] let statuses := Linger[.]Display[.]listing[.]held Linger[.]Display[.]Listing[.]statusOf previous rows let starts := Linger[.]Display[.]Alert[.]starts rows let announced := Linger[.]Display[.]listing[.]announce since known starts own let told ← if announced[.]isEmpty then pure [[][]] else localRows [(]some stopAt[)] [(]only := some announced[)]' \
  'known := Linger[.]Display[.]Alert[.]known known starts, alerts [}]' \
  '[|] [.]list [.]summary => unless text[.]isEmpty do IO[.]println text' \
  'match ← connectUpsert env s cmd began with [|] [.]ok fd => attachSpoken env s fd mode' \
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
[ "$(code_count 'Linger[.]App[.]Serve[.]impl[.](watching|subscription) ' Linger/App/WorldCode/Serve.lean)" -eq 11 ] \
  || fail "serve's executor reads its connection's watches or subscription other than through Serve.impl"
# serve's executor follows a watch, an attach or a table as the watch the step opened is
# (`Machine.watching`), the watch `one_request` states the call opens (`Call.watch?`), and never by
# its method's name; it performs each request the step performs on a thread of its own, once, and
# that thread hands the step the request's answer once, unless it follows a watch, whose ending
# answers it (`Event.unwatched`), so that each ticket the step gave is answered once.
! code_grep '"session/(screen|history|attach|table)"' Linger/App/WorldCode/Serve.lean >/dev/null \
  && [ "$(code_count 'stepShared wake [(][.]answered ' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count 'IO[.]asTask [(]answer ' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "serve's executor follows a watch by its method's name, or answers a request other than once"
# serve's writer wakes when its connection has a turn and takes the first, at its event, as the turns
# `updates_in_turn` states, and reads the turns nowhere else.
for tie in \
  'return [!]s[.]room[.]outbox[.]isEmpty [|][|] [!][(]Linger[.]App[.]Serve[.]impl[.]turns s[.]state[)][.]isEmpty [|][|] s[.]ended [|][|] s[.]room[.]broken[)]' \
  'match [(]Linger[.]App[.]Serve[.]impl[.]turns s[.]state[)][.]head[?][.]map Turn[.]event with [|] some ev =>'; do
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
  'let mut lines := Linger[.]App[.]Serve[.]json[.]start repeat let now ← peer[.]atomically get' \
  'match ← read stdinFd 65536 with [|] none => break [|] some chunk => let [(]next, ended[)] := Linger[.]App[.]Serve[.]json[.]feed lines chunk[.]toList lines := next for line in ended do let asks ← peer[.]atomically do let [(]next, effects[)] := Linger[.]App[.]Serve[.]peer[.]step [(]← get[)] [(][.]pane [(]Received[.]read Linger[.]App[.]Serve[.]json[.]readLine line[)][)] set next tell effects return Table[.]Peer[.]asks effects for ask in asks do m[.]hear env [(][.]ok ask[)] let last ← peer[.]atomically get'; do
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
# version's protocol (`Wire.admits`), as every attach does; an attach's stream is what the step
# decodes of each read of its connection (`subscriptions_exact`), which attaches, with no size of
# its own, first on the connection `reachOn` admitted, and a saved screen an attach shows, an ended
# session's or a read-only attach's of a saved one, is its stream's first read, the screen's
# repaint as `Serve.screen`'s paint frames it (`subscriptions_exact`).
for tie in \
  'discard <[|] stepShared wake [(][.]watched id [(]Linger[.]App[.]Serve[.]screen[.]render mirror[)] left[)]' \
  'Linger[.]Session[.]Shell[.]Client[.]sendMsg fd [(][.]attach [.]readOnly [(]UInt32[.]ofNat cols[)] [(]UInt32[.]ofNat rows[)][)]' \
  'let some [(]fd, fields[)] ← watched[.]connect [|] return [.]refused' \
  'reroom wake [(]·[.]queue [[][]] [[][(]fd, [[][.]attach mode 0 0[]][)][]][)]' \
  'discard <[|] stepShared wake [(][.]read id bytes[.]toList[)]' \
  'let shown := Linger[.]App[.]Serve[.]screen[.]paint [(]← repaintOf vt[)]' \
  'discard <[|] stepShared wake [(][.]read id shown[)]' \
  'let [(]fed, kept[)] := feedLeaving mirror live left'; do
  flat_has "$serve_code" "$tie" \
    || fail "a watch looks or attaches otherwise than through its renderer and its checked connection: $tie"
done
tie='match ← reachOn env s [(][.]attach [.]readOnly [[][]][)] fd with [|] [.]spoken fd fields => return some [(]fd, fields[)] [|] [.]refused fields => say env [(]Linger[.]App[.]client[.]refusal s[.]name fields[)]'
flat_has "$cli_code" "$tie" \
  || fail "a watch's connection bypasses its daemon's protocol level (wire.admits, as reachOn hears it): $tie"
[ "$(code_count '(Client[.]sendMsg fd [(]|[(]fd, [[])[.]attach ' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  || fail "a watch attaches outside followOn, whose connection Api.watch checked, or an attach outside converseOn, whose connection reachOn admitted"
# A table's look is the grid of the screen the one renderer gives (`table_one_renderer`): a local
# session's, of the screen its mirror follows, drawn anew only in the rows the mirror changed since
# the last look, from the rows that look kept, from none at the first (`Table.look`), which is the
# grid the one renderer draws whole (`Table.look_exact`), a saved one's, of its screen, and a
# remote one's, the grid its host's frames give (`Serve.remote.tableRelay`); `session/table`
# follows its table so, conversing as an attach does and, once the session ended, waiting for its
# mirror's last look and then parting with the screen the program left (`Watched.final`), so that
# output that came with the ending is in the last frame and a table that ends as it opens still
# ends after a frame; and `serve-table` writes only the lines its peer's step gives (`Serve.peer`,
# `table_controls`), the hello first, and hands its machine only the asks the step gives, until
# the peer's table ended.
tie='private def finalScreen [(]s : Names[.]Ref[)] : IO [(]Option Terminal[.]Vt[.]Vt[)] := do let file ← try Resume[.]readFinal s[.]id catch _ => pure none match Linger[.]App[.]client[.]recover false file with [|] [.]resume ck => return some ck[.]vt [|] _ => return none'
flat_has "$cli_code" "$tie" \
  || fail "a table parts with a screen other than the name's final screen, which an ending daemon writes before it tells anyone, such as a checkpoint it deletes after: $tie"
for tie in \
  'let onLetIn : IO Unit := do if let some watched := mirror then conn[.]atomically [(]modify fun s => [{] s with following := s[.]following [+] 1 [}][)] let looks : IO Unit := do let drawn ← IO[.]mkRef [(][[][]] : Table[.]Drawn[)] try discard <[|] follow conn id number false [(]fun vt _ => do let grid ← drawn[.]modifyGet fun kept => let [(]next, grid[)] := Table[.]look kept vt [(]grid, next[)] tableLook conn wake id number opened grid[)] watched' \
  'if let [.]ended _ := outcome then if let some watched := mirror then if let some task[[:space:]]*← mirrored[.]get then discard <[|] IO[.]wait task tablePart conn wake id number opened [(][(]← watched[.]final[)][.]map Linger[.]App[.]Serve[.]screen[.]grid[)] return outcome' \
  'tablePart conn wake id number opened [(]some [(]Linger[.]App[.]Serve[.]screen[.]grid vt[)][)] if hold then' \
  'discard <[|] stepShared wake [(][.]tabled id grid[)]' \
  'discard <[|] stepShared wake [(][.]parted id last[)]' \
  '[|] [.]tabling [.][.] => followTable env conn wake id number kinds request return' \
  '[{] attach := fun _ fd mode mirror => tableOn conn wake id number opened gate fd mode mirror view := fun _ vt hold => tableShow conn wake id number opened vt hold grids := some fun grid => gate[.]atomically do if [(]← get[)][.]1 then tableLook conn wake id number opened grid else set [(]false, some grid[)] [}]' \
  'let [(]state, started[)] := Linger[.]App[.]Serve[.]peer[.]start target readOnly' \
  'let tell [(]effects : List Table[.]Peer[.]Effect[)] : Std[.]AtomicT Table[.]Peer[.]State IO Unit := do for line in Table[.]Peer[.]writes effects do if ![(]← lost[.]get[)] then try emit line catch _ => lost[.]set true wakeLoop' \
  'peer[.]atomically [(]tell started[)] let m ← Machine[.]start fun out => do' \
  'let before ← get let [(]next, effects[)] := Linger[.]App[.]Serve[.]peer[.]step before [(][.]serve out[)] set next tell effects return next[.]opened != before[.]opened [|][|] Linger[.]App[.]Serve[.]peer[.]ended next != Linger[.]App[.]Serve[.]peer[.]ended before if wakes then wakeLoop' \
  'for line in Table[.]Peer[.]asks started do m[.]hear env [(][.]ok line[)]' \
  'let now ← peer[.]atomically get if Linger[.]App[.]Serve[.]peer[.]ended now [|][|] [(]← lost[.]get[)] [|][|] [(]← m[.]broken[)] then break' \
  'let fds := if now[.]opened then #[[]woken, stdoutFd, stdinFd[]] else #[[]woken, stdoutFd[]] let revents ← poll fds [(]if now[.]opened then #[[]POLLIN, 0, POLLIN[]] else #[[]POLLIN, 0[]][)] [(]-1[)]' \
  'if [(]revents[[]1[]][?][.]getD 0[)] &&& [(]POLLERR [|][|][|] POLLHUP[)] != 0 then lost[.]set true break if now[.]opened && [(]revents[[]2[]][?][.]getD 0[)] != 0 then match ← read stdinFd 65536 with' \
  'let [(]next, effects[)] := Linger[.]App[.]Serve[.]peer[.]step [(]← get[)] [(][.]pane [(]Received[.]read Linger[.]App[.]Serve[.]json[.]readLine line[)][)] set next tell effects return Table[.]Peer[.]asks effects' \
  'let last ← peer[.]atomically get if !Linger[.]App[.]Serve[.]peer[.]ended last then'; do
  flat_has "$serve_code" "$tie" \
    || fail "a table looks other than through the one renderer, or serve-table writes other than its peer's step gives: $tie"
done
[ "$(code_count 'tableLook conn wake id number opened' Linger/App/WorldCode/Serve.lean)" -eq 3 ] \
  && [ "$(code_count 'tablePart conn wake id number opened' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'stepShared wake [(][.]tabled' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])emit line' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '[(]fun vt _ =>' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count 'Table[.]look ' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "a table's look reaches the step other than through tableLook, or serve-table writes outside its peer's step"
# A table's mirror attaches once the session's daemon let the table in, at the first message on
# the table's connection that does not end its attach, its repaint, and once for each table: the
# mirror's task starts at one place, in that hook, which converseOn runs once and an attach leaves
# empty, and a table let in has heard its daemon, so its attach is not `unanswered` and it looks at
# the name no more (`Api.cmdAttach`; client.sh pins `heard`). So no watch of the table's sees the
# session before the table does: a session that ends first was seen by none, so its daemon keeps
# the checkpoint the table looks at again, and a detach closes the table's connection with its
# mirror's (the table suite's held checks).
for tie in \
  'let onAttached : IO Unit := gate[.]atomically do let [(]_, held[)] ← get set [(]true, [(]none : Option Table[.]Grid[)][)] if let some grid := held then tableLook conn wake id number opened grid let onLetIn : IO Unit := do' \
  'mirrored[.]set [(]some [(]← IO[.]asTask looks [.]dedicated[)][)] let outcome ← converseOn conn wake id number opened fd mode onAttached onLetIn' \
  'let mut heard := false let mut letIn := false repeat' \
  'if let some outcome := endingIn messages then return outcome if !letIn && !messages[.]isEmpty then letIn := true onLetIn return [.]detached finally' \
  'attach := fun _ fd mode _ => converseOn conn wake id number opened fd mode [(]pure [(][)][)] [(]pure [(][)][)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "a table's mirror starts other than once its daemon let the table in, once for each table: $tie"
done
[ "$(code_count 'IO[.]asTask looks' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])onLetIn([^[:alnum:]_]|$)' Linger/App/WorldCode/Serve.lean)" -eq 4 ] \
  && [ "$(code_count '(^|[^[:alnum:]_.])letIn :=' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  || fail "a table's mirror starts other than from the hook its connection runs once its daemon let the table in"
# serve-table's loop wakes on a pair of its own, which a writer the table started may still wake
# once the table has ended by an error, its machine's writer running on: every wake and the close
# take the waker's lock, a wake writes only while the pair is open, and the table closes the pair
# once, last (the table suite's waker checks).
for tie in \
  'def Waker[.]wake [(]w : Waker[)] : IO Unit := w[.]opened[.]atomically do if ← get then try discard <[|] write w[.]waking [(]ByteArray[.]mk #[[]1[]][)] 0 catch _ => pure [(][)]' \
  'def Waker[.]close [(]w : Waker[)] : IO Unit := w[.]opened[.]atomically do if ← get then set false Os[.]Shell[.]close w[.]woken Os[.]Shell[.]close w[.]waking' \
  'let waker ← Waker[.]new let woken := waker[.]woken try let wakeLoop : IO Unit := waker[.]wake' \
  'finally waker[.]close[[:space:]]+end Linger[.]App[.]Serve[.]Shell'; do
  flat_has "$serve_code" "$tie" \
    || fail "serve-table's loop is woken, or its pair closed, other than under the waker's lock: $tie"
done
[ "$(code_count '(write|writeAll) [(]?[[:alnum:]_.]*waking' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  && [ "$(code_count 'socketPair' Linger/App/WorldCode/Serve.lean)" -eq 1 ] \
  || fail "serve-table wakes its loop on a pair other than through the waker"
# A subscription's id names one watch, attach or table at a time (`subscriptions_exact` states the
# step, which closes one before it opens another under the id): the step that opens one numbers
# its follow, and the one that closes it unregisters the follow and the connections it registered,
# after the `info` that wakes them is queued (`Shared.followed`); a follow registers a connection,
# and hands the step a look, a read, a parting, a host's answer or its ending, only while it holds
# its watch (`holds`), the closing check of each of its waits being that it holds it no more
# (`watchClosed`), and a watch's connection is updated and let go by its own descriptor, so that
# nothing an ending follow or a connection it still holds open tells reaches a later watch,
# attach or table with the same id.
for tie in \
  'private def holds [(]id : Id[)] [(]number : Nat[)] : Std[.]AtomicT Shared IO Bool := do return [(][(]← get[)][.]followed[.]lookup id[)][.]map [(]fun [(]entry : Nat × IO[.]Ref [(]List Bool[)][)] => entry[.]1[)] == some number' \
  'private def watchClosed [(]id : Id[)] [(]number : Nat[)] : Std[.]AtomicT Shared IO Bool := do let s ← get return ![(]← holds id number[)] [|][|] s[.]ended [|][|] s[.]room[.]broken' \
  'for [(]key, _[)] in shared[.]state[.]watches do if [(]Linger[.]App[.]Serve[.]impl[.]watching state key[)][.]isNone then wakeWatch wake key modify fun s => [{] s with followed := s[.]followed[.]filter fun [(]entry : Id × Nat × IO[.]Ref [(]List Bool[)][)] => entry[.]1 != key watchers := s[.]watchers[.]filter fun [(]entry : Id × UInt32 × Bool[)] => entry[.]1 != key attached := s[.]attached[.]filter fun [(]entry : Id × UInt32[)] => entry[.]1 != key [}] for [(]key, _[)] in state[.]watches do if [(]Linger[.]App[.]Serve[.]impl[.]watching shared[.]state key[)][.]isNone then let kinds ← IO[.]mkRef [(][[][]] : List Bool[)] modify fun s => [{] s with followed := s[.]followed [+][+] [[][(]key, s[.]follows, kinds[)][]], follows := s[.]follows [+] 1 [}] return' \
  'let s ← get return performs[.]map fun [(]asker, request, bytes, client[)] => [(]asker, request, bytes, client, match asker with [|] [.]stream id => match s[.]followed[.]lookup id, Linger[.]App[.]Serve[.]impl[.]watching s[.]state id with [|] some [(]number, kinds[)], some watch => some [(]number, kinds, watch[)] [|] _, _ => none [|] [.]call _ => none[)][)]' \
  'if let [.]stream id := asker then if let some [(]number, kinds, watch[)] := followed then match watch with [|] [.]asked history => followWatch env conn wake id number history request return [|] [.]attaching [.][.] => followAttach env conn wake id number kinds request return [|] [.]tabling [.][.] => followTable env conn wake id number kinds request return [|] _ => pure [(][)]' \
  'IO[.]asTask [(]answer env m[.]conn m[.]wake asker request bytes client follow[)] [.]dedicated' \
  'let held ← conn[.]atomically do let held ← holds id number if held then modify fun s => [{] s with watchers := s[.]watchers[.]filter [(]·[.]1 != id[)] [+][+] [[][(]id, fd, false[)][]] [}] return held unless held do return [.]closed' \
  'if entry[.]1 = id ∧ entry[.]2[.]1 = fd then [(]id, fd, false[)] else entry [}] watchClosed id number' \
  'conn[.]atomically do if ← holds id number then askWatcher id dirty := false' \
  'watchers := s[.]watchers[.]filter fun [(]entry : Id × UInt32 × Bool[)] => entry[.]1 != id [|][|] entry[.]2[.]1 != fd [}][)] close fd' \
  'conn[.]atomically do if ← holds id number then let asked := match Linger[.]App[.]Serve[.]impl[.]watching [(]← get[)][.]state id with [|] some [(][.]asked _[)] => true [|] _ => false discard <[|] stepShared wake [(][.]watched id' \
  'conn[.]atomically do if ← holds id number then let asked := match Linger[.]App[.]Serve[.]impl[.]watching [(]← get[)][.]state id with [|] some [(][.]attaching [.][.][)] => true [|] _ => false discard <[|] stepShared wake [(][.]read id bytes[.]toList[)]' \
  'conn[.]atomically do if ← holds id number then let asked := match Linger[.]App[.]Serve[.]impl[.]watching [(]← get[)][.]state id with [|] some [(][.]attaching [.][.][)] => true [|] _ => false discard <[|] stepShared wake [(][.]read id shown[)]' \
  'conn[.]atomically do if ← holds id number then let asked := match Linger[.]App[.]Serve[.]impl[.]watching [(]← get[)][.]state id with [|] some [(][.]tabling [.][.][)] => true [|] _ => false discard <[|] stepShared wake [(][.]tabled id grid[)]' \
  'conn[.]atomically do if ← holds id number then let asked := match Linger[.]App[.]Serve[.]impl[.]watching [(]← get[)][.]state id with [|] some [(][.]tabling [.][.][)] => true [|] _ => false discard <[|] stepShared wake [(][.]parted id last[)]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]replied id answer[)]' \
  '[(]look conn wake id number opened[)][)] catch _ => pure [.]unknown let wasOpened ← opened[.]get conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]unwatched id found [(]← said[.]get[)][)]' \
  '[(]·[.]found[)] <[$]> Api[.]perform env request catch _ => pure [.]unknown let wasOpened ← opened[.]get conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]unwatched id found [(]← said[.]get[)][)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "an ending follow, or a connection it still holds open, can reach a later subscription under its id: $tie"
done
[ "$(code_count 'stepShared wake [(][.](watched|unwatched|read|tabled|replied) ' Linger/App/WorldCode/Serve.lean)" -eq 7 ] \
  || fail "a follow's look, read, host's answer or ending reaches the step other than while it holds its watch"
# A control's answer means what happened (`controls_reach`, `Fenced`): an attach or a table
# registers the connection its keys and size go on, its attach queued there first, before anything
# that follows it starts, so a control the step relays finds it and goes after the attach; one
# relayer writes on that connection what the steps relay on it, and the `info` a closing watch
# asks for, in the order they were queued, so the `info` after a control's frames, whose `done`
# confirms it, reaches the daemon after them (`Link.heard`), and nothing else writes on it; it
# parts once that connection ends, and lets it go once its relayer wrote what waits, and a saved
# screen's view parts as it is shown, so nothing is relayed that no connection takes
# (`Event.parted`); one whose daemon hung up on its connection, as a daemon does on a client that
# does not read, parts before the next line is stepped, and one whose relay fails to be written
# parts then, so a control that cannot reach its session is refused and one that awaits its daemon
# is answered that it did not confirm it (`Link.settle`); and input ends once no control awaits its
# daemon or its host, or `replySilenceMs` after it ended, when each attach or table that still
# awaits parts.
for tie in \
  'private def hungUp [(]fd : UInt32[)] : IO Bool := do let revents ← poll #[[]fd[]] #[[]POLLIN[]] 0 return [(]revents[[]0[]][?][.]getD 0[)] &&& [(]POLLHUP [|][|][|] POLLERR[)] != 0' \
  'for [(]key, fd[)] in [(]← get[)][.]attached do if ← hungUp fd then discard <[|] stepShared m[.]wake [(][.]parted key none[)] let performs ← stepShared m[.]wake [(][.]received read[)]' \
  'let held ← conn[.]atomically do let held ← holds id number if held then modify fun s => [{] s with attached := s[.]attached[.]filter [(]·[.]1 != id[)] [+][+] [[][(]id, fd[)][]] [}] reroom wake [(]·[.]queue [[][]] [[][(]fd, [[][.]attach mode 0 0[]][)][]][)] return held unless held do close fd return [.]detached let relaying ← IO[.]asTask [(]relayer conn wake id fd[)] [.]dedicated try onAttached let mut dec' \
  '[|] [.]relay key _ messages [|] [.]forward key _ messages => [(]shared[.]attached[.]lookup key[)][.]map fun fd => [(]fd, messages[)]' \
  'modify fun s => [{] s with state [}] reroom wake [(]·[.]queue sent relayed[)]' \
  'private def Room[.]queue [(]r : Room[)] [(]sent : List ExactJSON[.]Value[)] [(]relayed : List [(]UInt32 × List Linger[.]Session[.]Wire[.]Msg[)][)] : Room := [{] r with outbox := r[.]outbox [+][+] sent, relays := r[.]relays [+][+] relayed [}]' \
  'if let some fd := [(]← get[)][.]attached[.]lookup key then reroom wake [(]·[.]queue [[][]] [[][(]fd, [[][.]info[]][)][]][)]' \
  'let some messages := [(]← get[)][.]room[.]next fd [|] return none reroom wake [(]·[.]relayed fd[)] return some messages[)]' \
  'private def Room[.]next [(]r : Room[)] [(]fd : UInt32[)] : Option [(]List Linger[.]Session[.]Wire[.]Msg[)] := match r[.]relays[.]span [(]·[.]1 != fd[)] with [|] [(]_, [(]_, messages[)] :: _[)] => some messages [|] _ => none' \
  'private def Room[.]relayed [(]r : Room[)] [(]fd : UInt32[)] : Room := match r[.]relays[.]span [(]·[.]1 != fd[)] with [|] [(]before, _ :: after[)] => [{] r with relays := before [+][+] after [}] [|] _ => r' \
  'try for message in messages do Linger[.]Session[.]Shell[.]Client[.]sendMsg fd message catch _ => conn[.]atomically do reroom wake [(]·[.]lost fd[)] if [(]← get[)][.]attached[.]contains [(]id, fd[)] then discard <[|] stepShared wake [(][.]parted id none[)] wake[.]notifyAll' \
  'private def Room[.]lost [(]r : Room[)] [(]fd : UInt32[)] : Room := [{] r with relays := r[.]relays[.]filter [(]·[.]1 != fd[)] [}]' \
  'conn[.]atomically do if ← holds id number then discard <[|] stepShared wake [(][.]parted id none[)] modify fun s => [{] s with attached := s[.]attached[.]filter [(]· != [(]id, fd[)][)] [}] wake[.]notifyAll discard <[|] IO[.]wait relaying close fd' \
  'discard <[|] stepShared wake [(][.]read id shown[)] discard <[|] stepShared wake [(][.]parted id none[)]' \
  'private def awaits [(]s : State[)] : Bool := s[.]watches[.]any fun [(]_, w[)] => w[.]link[?][.]any [(]!·[.]settle[.]isEmpty[)]' \
  'discard <[|] nap deadline silence m[.]conn[.]atomically [(]modify fun s => [{] s with silent := true [}][)]' \
  'return s[.]room[.]inFlight == 0 && [(]!awaits s[.]state [|][|] s[.]silent[)] [|][|] s[.]room[.]broken[)] [(]do for [(]key, w[)] in [(]← get[)][.]state[.]watches do if w[.]link[?][.]any [(]!·[.]settle[.]isEmpty[)] then discard <[|] stepShared m[.]wake [(][.]parted key none[)]'; do
  flat_has "$serve_code" "$tie" \
    || fail "a control's answer can say what did not happen: $tie"
done
[ "$(code_count 'stepShared (m[.])?wake [(][.]parted' Linger/App/WorldCode/Serve.lean)" -eq 6 ] \
  && [ "$(code_count 'converseOn conn wake id number opened fd mode' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  && [ "$(code_count 'Client[.]sendMsg fd' Linger/App/WorldCode/Serve.lean)" -eq 3 ] \
  || fail "an attach or a table parts other than as its connection ends, its saved screen is shown, its daemon hung up on it, a relay on it fails or input ended, or its connection is written other than by its relayer"
# A line waits for room (`Room.free`: the requests performed and the messages and relays waiting
# fewer than `maxInFlight`, or writing failed) and hears each change that makes some: the room
# changes only through `reroom`, which wakes every thread that waits on the connection, so a relayer
# that takes what waited wakes a reader that waits, though the daemon sends nothing back and no
# request answers. The room is written in `reroom` alone, each change one of its transitions
# (`Room`), and nothing writes the shared state whole: each `modify` changes the fields it names, and
# each `set` sets another mutex's state, a table's gate's, serve-table's peer's or its waker's, as
# ties above pin.
tie='private def reroom [(]wake : Std[.]Condvar[)] [(]change : Room → Room[)] : Std[.]AtomicT Shared IO Unit := do modify fun s => [{] s with room := change s[.]room [}] wake[.]notifyAll[[:space:]]+/--'
flat_has "$serve_code" "$tie" \
  || fail "the room of serve's connection changes without waking what waits for some: $tie"
# It reads a line only while the tickets its lines wait on and the listings its subscriptions wait
# on are fewer than the spec's `maxInFlight` (`awaiting`, as `Roomy` says of the runs
# `lines_bounded` bounds), read under the lock of the step that hears the line: the wait's
# predicate and the step are one atomic section, and the executor has no cap of its own.
for tie in \
  'private def Room[.]free [(]r : Room[)] : Bool := r[.]broken [|][|] r[.]inFlight [+] r[.]outbox[.]length [+] r[.]relays[.]length < maxInFlight' \
  'private def Shared[.]free [(]s : Shared[)] : Bool := s[.]room[.]broken [|][|] s[.]room[.]free && awaiting Linger[.]App[.]Serve[.]impl[.]lines Linger[.]App[.]Serve[.]impl[.]listings s[.]state < maxInFlight' \
  'm[.]conn[.]atomicallyOnce m[.]wake [(]return [(]← get[)][.]free[)] [(]do if [(]← get[)][.]room[.]broken then return [[][]] for [(]key, fd[)] in [(]← get[)][.]attached do'; do
  flat_has "$serve_code" "$tie" \
    || fail "a line waits for other room than the requests performed and the messages and relays waiting below their cap, and the tickets and listings its lines wait on below theirs, read with the step that hears it: $tie"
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
