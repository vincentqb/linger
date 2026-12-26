# What the program writes to a terminal: every use of standard output's descriptor, each raw
# write with whose bytes it writes (the ties above and below pin each argument). Linger's own
# bytes are printers `writes_clean` (Challenge part 10) proves clean, and its titles and handback
# the sequences the terminal package's `writes_stated` states; the session's own are its output
# and the repaint of its screen. A new write joins this list, and the headline when its bytes are
# linger's own.
#   App/WorldCode: `ls` (`terminalListing`), at
#     the terminal's width; the bytes of a `capture` the API returns: a live session's reply, the
#     daemon's `screenText` or `history` in frames, or a saved session's, rendered at the plan's
#     `render` step and kept at its `write` step (tied above), once the locks are let go.
#   App/WorldCode/Serve: each JSON-RPC message, one line of JSON text (`Serve.line`), which holds no
#     control character but its newline, a piece at a time once a poll of it says it has room
#     (`emitBy`, tied below); and `serve-table`'s poll of it for no event, which writes nothing and
#     reports its reader gone.
#   Selector/WorldCode: taking the terminal (`enterAnsi`) and naming it, the window size, the frame
#     (`frame`, the first, after a resize and on the refresh key, or the `update` between the
#     `frameRows` of two frames of one size), giving the terminal back (`exitAnsi`) and clearing
#     its title.
#   Session/WorldCode/Client: a saved view's repaint (the session's), title (`Title.update`) and
#     handback; an attach's output (the session's), title, notifications of other sessions' asks
#     (`Alert.notification`) and handback, and CAN, as the handback's first byte is, inside a
#     sequence of the program's that its last connection cut.
term_writes="$(code_grep 'stdoutFd' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    'packages/*.lean' ':!packages/*/Suites/*' ':!packages/*/Proofs/*' ':!packages/*/Tests/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_term_writes='Linger/App/WorldCode.lean: let (cols, _) ← winsizeGet stdoutFd
Linger/App/WorldCode.lean: writeAll stdoutFd
Linger/App/WorldCode.lean: | .bytes bytes => writeAll stdoutFd bytes
Linger/App/WorldCode/Serve.lean: let revents ← poll #[stdoutFd] #[POLLOUT] 200
Linger/App/WorldCode/Serve.lean: next := Os.Write.next piece.size 0 (← write stdoutFd piece 0)
Linger/App/WorldCode/Serve.lean: let fds := if now.opened then #[woken, stdoutFd, stdinFd] else #[woken, stdoutFd]
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk Linger.Selector.impl.enterAnsi.toArray)
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Title.ansi "linger").toArray)
Linger/Selector/WorldCode.lean: let current ← winsizeGet stdoutFd
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk frame.toArray)
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk Linger.Selector.impl.exitAnsi.toArray)
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Title.ansi "").toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk bytes.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Title.update (.of view) title).toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Render.leaveFrom true (← lastWidth.get)).toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk #[0x18])
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk shown.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk bytes.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk alert.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk leave.toArray)
packages/os/Os/WorldCode.lean: def stdoutFd : UInt32 := 1'
[ "$term_writes" = "$expected_term_writes" ] \
  || fail "the program's terminal writes changed; name each here with whose bytes it writes:
$term_writes"
# What `serve` writes of a message is its line, piece after piece in order, each the next bytes
# after those standard output took.
tie='private def emitBy [(]gone : IO Bool[)] [(]out : ExactJSON[.]Value[)] : IO Unit := do let bytes := [(]Serve[.]line out[)][.]toUTF8'
flat_has "$serve_code" "$tie" \
  || fail "serve writes other than its messages' lines: $tie"
tie='let piece := bytes[.]extract off [(]off [+] pieceCap[)] let mut next : Os[.]Write[.]Next := [.]await if ready &&& POLLOUT != 0 then next := Os[.]Write[.]next piece[.]size 0 [(]← write stdoutFd piece 0[)] match next with [|] [.]done => off := off [+] piece[.]size stalled := none [|] [.]write to => off := off [+] to stalled := none'
flat_has "$serve_code" "$tie" \
  || fail "serve writes a line other than piece after piece, each after what standard output took: $tie"
tie='[|] [.]output payload [|] [.]infoReply payload => sink [(]ByteArray[.]mk payload[.]toArray[)]'
flat_has "$client_code" "$tie" \
  || fail "a one-shot reply is written other than as the daemon's frames: $tie"
# What an attach writes of a read is `Wire.shown` of the read's messages, the bytes a `serve` attach
# streams to its subscriber (`subscriptions_exact`).
tie='let shown := Linger[.]Session[.]Wire[.]shown msgs if !shown[.]isEmpty then writeAll stdoutFd [(]ByteArray[.]mk shown[.]toArray[)]'
flat_has "$client_code" "$tie" \
  || fail "an attach writes otherwise than Wire.shown of the messages a read brings: $tie"
# The Lean API writes nothing to standard output or standard error (`Linger.App.Api`): what a
# command says goes to its caller's `Env.say`, and what it shows is returned, which the command
# line renders (`Linger.App.Shell`); and it reads no environment variable, so it finds its
# sessions only where the caller's `Env.dirs` says. An attach on this process's terminal asks only
# whether its standard input and output are a terminal and whether TERM names one that takes escape
# sequences (`Env.escapes`). Linger.App.Suites.Api runs each operation but attach with both streams
# on pipes.
api_streams="$(code_grep '(stdoutFd|stderrFd|IO[.]e?print|getStdout|getStderr|getEnv|IO[.]Process[.](spawn|output|run))' \
    Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  | grep -v ':[[:space:]]*if interactive && [(]![(]← stdinIsTty[)] [|][|] ![(]← [(]← IO[.]getStdout[)][.]isTty[)][)] then$' \
  | grep -v ':[[:space:]]*unless Linger[.]Os[.]Env[.]escapes true [(]← IO[.]getEnv "TERM"[)] do$' \
  || true)"
[ -z "$api_streams" ] \
  || fail "the Lean API writes to a standard stream, runs a process of its own or reads the environment: $api_streams"
# No other way to write bytes to standard output: no literal descriptor, and no stream write in
# the program, whose files the os package's writers write. A stream write is a call on a value,
# `handle.write`; a match arm `| .write` names a step or a decision, and `ExactJSON.write` is
# ExactJSON's canonical text of a value, which writes nothing.
! code_grep '(writeAll|write) (Os[.]Shell[.])?[0-9]' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
  || fail "a write names a descriptor by number; use stdoutFd and list the write above"
! code_grep '[[:alnum:]_)][.]write[[:space:](]' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
  | awk '{ code = $0; gsub(/(^|[^[:alnum:]_.])ExactJSON[.]write[[:space:](]/, " ", code)
      if (code ~ /[[:alnum:]_)][.]write[[:space:](]/) { print; hits++ } }
    END { exit (hits > 0 ? 0 : 1) }' \
  || fail "a stream write could reach standard output: write files through Os.Shell.replaceFile or Os.Shell.writeFile"
# One command table: help prints the command line's lines of it (`cli.helpLines`) and then its
# footer (`cli.helpFooter`, which help_exact states), and a usage error the command line's
# complaint (`cli.complaint`) and usage line (`cli.usageLine`) of its command's row, so no usage
# text is written anywhere else. Help, the version and a usage error each go to the standard
# stream `cli.top` tells (`Entry.Top.told`, cli_orthogonal) and answer what it tells: help and the
# version to standard output, a usage error to standard error.
! code_grep '"usage: linger' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  || fail "a usage error bypasses the command table (cli.usageLine)"
printf '%s\n' "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" \
  | CG_RE='(^|[[:space:]])private def usageText [(]args : List String[)] : Option Linger[.]App[.]Commands[.]Command → String [|] some command => let why := match Linger[.]App[.]cli[.]complaint command[.]op args[.]tail with [|] some why => s!"linger: [{]why[}][\\]n" [|] none => "" why [+][+] Linger[.]App[.]cli[.]usageLine command [|] none => usage([[:space:]]|$)' \
    awk "$CODE_AWK" >/dev/null \
  || fail "a usage error no longer says the command line's complaint and usage line (cli.complaint, cli.usageLine)"
for tie in \
  '[|] [.]help, some [(]stream, answer[)] => tellOn stream [(]usage [+][+] "[\\]n" [+][+] String[.]intercalate "[\\]n" Linger[.]App[.]cli[.]helpFooter[)] return answer' \
  '[|] [.]version, some [(]stream, answer[)] => refusing versionText fun text => do tellOn stream text return answer' \
  '[|] [.]usage command, some [(]stream, answer[)] => tellOn stream [(]usageText args command[)] return answer' \
  'private def tellOn : Linger[.]App[.]Entry[.]Stream → String → IO Unit [|] [.]out, text => IO[.]println text [|] [.]err, text => IO[.]eprintln text'; do
  flat_has "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" "$tie" \
    || fail "help, the version or a usage error is written other than where cli.top tells: $tie"
done
printf '%s\n' "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" \
  | CG_RE='(^|[[:space:]])private def usage : String := String[.]intercalate "[\\]n" Linger[.]App[.]cli[.]helpLines([[:space:]]|$)' \
    awk "$CODE_AWK" >/dev/null \
  || fail "help no longer prints the command line's help lines (cli.helpLines)"
# A command asks a daemon for something only on the connection on which the daemon answered its
# `info` (`Inventory.meet`), so that nothing it asks waits in the queue of a daemon that answers
# nobody, as a stopped one, to be done once the person left: each request of a conversation
# (`Client.oneShotOn`, which takes the connection and makes none) is one of the five below, the
# first of a daemon that `reachOn` met, and each write of a send is on a connection `reachOn` met
# (`sendBy`, tied in commands.sh); and the program connects to a session's socket only to meet its
# daemon (`meet`, `lookFor`, a listing's `connectListed`), to ask whether one listens (`listens`),
# to look at a killed session's name again, whose daemon answers its `info` there first (`look`), to
# ask which process listens (`listening`), and for a takeover, to see that the daemon it stopped
# takes no connection. It waits for each answer as long as it takes, telling once that it waits
# (`Env.waits`), but a handover's, `upgradeWaitMs`, after which it meets the daemon anew, and
# `wait`'s, whose caller may give it a deadline, telling nothing while the session runs on.
for tie in \
  'def oneShotOn [(]fd : UInt32[)] [(]m : Msg[)] [(]sink : ByteArray → IO Unit[)] [(]waiting : Waiting[)] [(]untilDone : Bool := true[)] : IO Drained := do let frame := ByteArray[.]mk [(]Linger[.]Session[.]wire[.]encode m[)][.]toArray if let some [(]ended, _[)]← writeWithin fd frame waiting then return ended drainReplies fd untilDone sink waiting' \
  'let waiting ← Client[.]Waiting[.]quietly [(]some [(][(]← monotonicMs[)] [+] Linger[.]App[.]client[.]upgradeWaitMs[)][)] match ← Client[.]oneShotOn fd [(][.]upgrade env[.]exe[.]toUTF8[.]toList[)] unshown waiting with [|] [.]done => return none' \
  'match ← meet s[.]id waiting with [|] [.]gone [|] [.]left => return none [|] [.]refused why => return some [(][.]refused s!"[^"]*"[)] [|] [.]answered fd fields => let answer ← try if endedIn fields [&][&] !ended then pure none else some <[$]> Client[.]oneShotOn fd m sink [(]← env[.]waits s[.]name [(]asked := true[)][)] finally close fd' \
  'if answer matches some [(][.]lost _[)] [&][&] !lost then lost := true again else return answer' \
  'match ← meet s[.]id waiting with [|] [.]left => return [(][.]silent, ""[)] [|] [.]refused why => return [(][.]refused, s!"[^"]*"[)] [|] [.]answered fd _ => let ended ← try Client[.]oneShotOn fd m unshown [{] waiting with due := ← IO[.]mkRef none [}] [(]untilDone := false[)] finally close fd' \
  'match ← meet s[.]id [{] [(]← env[.]waits s[.]name[)] with tell := held [}] with [|] [.]answered fd info => try let ended ← Client[.]oneShotOn fd m unshown [(]← env[.]waits s[.]name [(]asked := true[)][)] return some [(]tookOf [(]startOf info[)] ended[)] finally close fd' \
  'let waiting ← Client[.]Waiting[.]quietly due match ← askInfo fd waiting with [|] [.]error _ => return [.]held [|] [.]ok info => if startOf info != some start then return [.]newer if endedIn info then return [.]ended match ← Client[.]oneShotOn fd [.]wait unshown waiting [(]untilDone := false[)] with'; do
  case "$tie" in
    'def oneShotOn'*) flat_has "$client_code" "$tie" ;;
    *) flat_has "$cli_code" "$tie" ;;
  esac || fail "a command asks a daemon for something other than on the connection on which it answered its info, waiting as it says it waits: $tie"
done
[ "$(code_count 'Client[.]oneShotOn fd' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 5 ] \
  && [ "$(code_grep 'Client[.]reach ' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' ':!Linger/*/WorldCode/Checks.lean' \
    | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')" = 'Linger/App/WorldCode/Api.lean: match ← Client.reach s.id with
Linger/App/WorldCode/Api.lean: match ← Client.reach id with
Linger/App/WorldCode/Api.lean: let .ok fd ← Client.reach listed.name | continue
Linger/Session/WorldCode/Inventory.lean: match ← Client.reach id with
Linger/Session/WorldCode/Inventory.lean: match ← Client.reach id with
Linger/Session/WorldCode/Takeover.lean: match ← Client.reach id with' ] \
  || fail "a command connects to a session's daemon, or asks it for something, other than where it meets it (Inventory.meet)"
# Each wait a clock ends is one `patient` holds to the hang bound: what an attach that leaves gives
# its daemon is the process's `replyMs`, and the wait of `start` and `resume` for their daemon's
# report, an attach's for the socket or the report of a daemon it spawned and a handover's for its
# daemon's answer are linger's client's.
flat_has "$client_code" 'def replySilenceMs : Int32 := Int32[.]ofNat Linger[.]Session[.]process[.]replyMs' \
  || fail "what an attach that leaves waits for its daemon is not the process's replyMs, which patient states"
for tie in \
  'private abbrev socketWaitCapMs : Nat := Linger[.]App[.]client[.]socketWaitCapMs' \
  'private abbrev startWaitMs : Nat := Linger[.]App[.]client[.]startWaitMs' \
  'private abbrev takenWaitMs : Nat := Linger[.]App[.]client[.]takenWaitMs' \
  'let deadline := [(]← monotonicMs[)] [+] Linger[.]App[.]client[.]upgradeWaitMs repeat let marks ←'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command waits for a daemon other than as linger's client says, which patient states: $tie"
done

# A command that must speak its session's wire, an attach in either mode, a send and a rename,
# reaches the session's daemon through the one `reachOn`, which hands the daemon over to its own
# binary, or takes its session over from a daemon too old to hand it over, exactly as
# `Handover.plan` decides of the request's transition, this binary's build and the daemon's `info`
# answer (`upgrade_continues`), and then hears the daemon that answers; it speaks to the daemon
# only once it said that it speaks this linger's wire level, and otherwise refuses it, saying why
# as linger's client words it (`Handover.Refusal.says`), or, where linger's client says so
# (`Handover.runsImage`), runs the image that started the daemon in its place, which is the one
# exec of a command. Only `reachOn` asks a daemon to replace its image or takes its session over,
# so `ls`, the chooser, `capture`, `detach`, `resize`, `wait` and `kill` never do; and a listing
# tells how this linger reaches each daemon as linger's client decides it (`Handover.Reach.of`),
# its record's `reach`. A command continues the daemon it found only when the takeover's daemon
# said it stopped it and did not say it continued it, has ended, and the daemon is still stopped
# and the session's.
for tie in \
  'match Linger[.]App[.]client[.]handover act Linger[.]App[.]cli[.]build fields with [|] [.]handOver => let kept ← try handOver env fd finally close fd if let some why := kept then say env s!"[^"]*" reconnect env s waiting [|] [.]takeOver => close fd takeOver env s fields pin waiting [|] [.]keep => spokenOn env s fd fields pin' \
  'if Linger[.]App[.]client[.]runsImage stuck then let name := [(][(]← cmdlineOf [(]← getpid[)][)][.]head[?][)][.]getD "linger" say env [(]runsImageSaid s[.]name[)] try execFd image name argv[.]toArray' \
  'if takerEnded && marks[.]contains [.]stopped && !marks[.]contains [.]resumed then' \
  'if stopped && [(]← holds s d[)] then try discard <[|] d[.]signal sigcont' \
  'match ← Client[.]oneShotOn fd [(][.]upgrade env[.]exe[.]toUTF8[.]toList[)] unshown waiting with [|] [.]done => return none' \
  'private def reachWord [(]info : List [(]String × String[)][)] : Option String := some [(]Linger[.]App[.]client[.]reach Linger[.]App[.]cli[.]build info[)][.]word'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command reaches its daemon other than as Linger.App.client's handover, reach and refusal decide: $tie"
done
[ "$(code_count '[.]upgrade env' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  && [ "$(code_count 'Msg[.]upgrade' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 0 ] \
  && [ "$(code_count 'handOver env ' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  && [ "$(code_count 'reachOn env s' Linger/App/WorldCode/Api.lean)" -eq 4 ] \
  && [ "$(code_count 'Linger[.]App[.]client[.]refusal' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 4 ] \
  && [ "$(code_count '[.]refused fields' Linger/App/WorldCode/Api.lean)" -eq 9 ] \
  && [ "$(code_count 'execFd' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 1 ] \
  && [ "$(code_count 'sigcont' Linger/App/WorldCode/Api.lean)" -eq 1 ] \
  || fail "only reachOn asks a daemon to replace its image, only a command that must speak a session's wire reaches it there, and each refusal of its daemon says what linger's client says"
