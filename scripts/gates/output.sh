# What the program writes to a terminal: every use of standard output's descriptor, each raw
# write with whose bytes it writes (the ties above and below pin each argument). Linger's own
# bytes are printers `writes_clean` (Challenge part 9) proves clean, and its titles and handback
# the sequences the terminal package's `writes_stated` states; the session's own are its output
# and the repaint of its screen. A new write joins this list, and the headline when its bytes are
# linger's own.
#   App/WorldCode: `ls` (`terminalListing`), at
#     the terminal's width; the bytes of a `capture` the API returns: a live session's reply, the
#     daemon's `screenText` or `history` in frames, or a saved session's, rendered at the plan's
#     `render` step and kept at its `write` step (tied above), once the locks are let go.
#   App/WorldCode/Serve: each JSON-RPC message, one line of JSON text (`Serve.line`), which holds no
#     control character but its newline; and `serve-table`'s poll of it for no event, which writes
#     nothing and reports its reader gone.
#   Selector/WorldCode: taking the terminal (`enterAnsi`) and naming it, the window size, the frame
#     (`frame`, the first, after a resize and on the refresh key, or the `update` between the
#     `frameRows` of two frames of one size), giving the terminal back (`exitAnsi`) and clearing
#     its title.
#   Session/WorldCode/Client: a saved view's repaint (the session's), title (`Title.update`) and
#     handback; an attach's output (the session's), title, notifications of other sessions' asks
#     (`Alert.notification`) and handback.
term_writes="$(code_grep 'stdoutFd' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    'packages/*.lean' ':!packages/*/Suites/*' ':!packages/*/Proofs/*' ':!packages/*/Tests/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_term_writes='Linger/App/WorldCode.lean: let (cols, _) ← winsizeGet stdoutFd
Linger/App/WorldCode.lean: writeAll stdoutFd
Linger/App/WorldCode.lean: | .bytes bytes => writeAll stdoutFd bytes
Linger/App/WorldCode/Serve.lean: private def emit (out : ExactJSON.Value) : IO Unit := writeAll stdoutFd (Serve.line out).toUTF8
Linger/App/WorldCode/Serve.lean: let fds := if now.opened then #[woken, stdoutFd, stdinFd] else #[woken, stdoutFd]
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk Linger.Selector.impl.enterAnsi.toArray)
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Title.ansi "linger").toArray)
Linger/Selector/WorldCode.lean: let current ← winsizeGet stdoutFd
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk frame.toArray)
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk Linger.Selector.impl.exitAnsi.toArray)
Linger/Selector/WorldCode.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Title.ansi "").toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk bytes.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk (Terminal.Title.update view title).toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk Terminal.Render.leaveAnsi.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk shown.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk bytes.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk alert.toArray)
Linger/Session/WorldCode/Client.lean: writeAll stdoutFd (ByteArray.mk Terminal.Render.leaveAnsi.toArray)
packages/os/Os/WorldCode.lean: def stdoutFd : UInt32 := 1'
[ "$term_writes" = "$expected_term_writes" ] \
  || fail "the program's terminal writes changed; name each here with whose bytes it writes:
$term_writes"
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
# sessions only where the caller's `Env.dirs` says. An attach asks only whether standard output
# is a terminal. Linger.App.Suites.Api runs each operation but attach with both streams on pipes.
api_streams="$(code_grep '(stdoutFd|stderrFd|IO[.]e?print|getStdout|getStderr|getEnv|IO[.]Process[.](spawn|output|run))' \
    Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  | grep -v ':[[:space:]]*if interactive && [(]![(]← stdinIsTty[)] [|][|] ![(]← [(]← IO[.]getStdout[)][.]isTty[)][)] then$' \
  || true)"
[ -z "$api_streams" ] \
  || fail "the Lean API writes to a standard stream, runs a process of its own or reads the environment: $api_streams"
# No other way to write bytes to standard output: no literal descriptor, and no stream write in
# the program, whose files the os package's writers write. A stream write is a call on a value,
# `handle.write`; a match arm `| .write` names a step or a decision.
! code_grep '(writeAll|write) (Os[.]Shell[.])?[0-9]' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
  || fail "a write names a descriptor by number; use stdoutFd and list the write above"
! code_grep '[[:alnum:]_)][.]write[[:space:](]' 'Linger/*.lean' \
    ':!Linger/*/Suites/*' ':!Linger/*/Proofs/*' ':!Linger/*/Tests/*' \
    ':!Linger/*/WorldCode/Checks.lean' \
  || fail "a stream write could reach standard output: write files through Os.Shell.replaceFile or Os.Shell.writeFile"
# One command table: help prints the command line's lines of it (`cli.helpLines`), and a usage
# error the command line's complaint (`cli.complaint`) and usage line (`cli.usageLine`) of its
# command's row, so no usage text is written anywhere else.
! code_grep '"usage: linger' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  || fail "a usage error bypasses the command table (cli.usageLine)"
printf '%s\n' "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" \
  | CG_RE='(^|[[:space:]])if let some why := Linger[.]App[.]cli[.]complaint command[.]op args[.]tail then IO[.]eprintln s!"linger: [{]why[}]" IO[.]eprintln [(]Linger[.]App[.]cli[.]usageLine command[)]([[:space:]]|$)' \
    awk "$CODE_AWK" >/dev/null \
  || fail "a usage error no longer says the command line's complaint and usage line (cli.complaint, cli.usageLine)"
printf '%s\n' "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode.lean)" \
  | CG_RE='(^|[[:space:]])private def usage : String := String[.]intercalate "[\\]n" Linger[.]App[.]cli[.]helpLines([[:space:]]|$)' \
    awk "$CODE_AWK" >/dev/null \
  || fail "help no longer prints the command line's help lines (cli.helpLines)"
# Every one-shot request is given up after replySilenceMs of silence; only `wait` passes its own
# budget, its deadline's, or none when it has none, since it waits for a program to end, and
# `upgrade` and an attach that hands its daemon over theirs, `upgradeWaitMs`, since the new image
# answers only once it serves.
printf '%s\n' "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Session/WorldCode/Client.lean)" \
  | CG_RE='(^|[[:space:]])def oneShot [(]name : String[)] [(]m : Msg[)] [(]sink : ByteArray → IO Unit[)] [(]untilDone : Bool := true[)] [(]silenceMs : Int32 := replySilenceMs[)] : IO [(]Option Drained[)] := do([[:space:]]|$)' \
    awk "$CODE_AWK" >/dev/null \
  || fail "a one-shot request must default to the reply silence budget"
[ "$(code_count 'silenceMs := ' 'Linger/App/*.lean' 'Linger/Session/WorldCode/*.lean')" -eq 3 ] \
  && code_grep '[(]silenceMs := upgradeWaitMs[)]' Linger/App/WorldCode/Api.lean >/dev/null \
  || fail "only wait and upgrade may choose a one-shot request's silence budget"
# Each of those waits is one `patient` holds to the hang bound: the silence budget is the
# process's `replyMs`, and `start`'s wait for its daemon's report, a command's for the socket of a
# daemon it spawned and `upgrade`'s for its daemon's answer are linger's client's.
flat_has "$client_code" 'def replySilenceMs : Int32 := Int32[.]ofNat Linger[.]Session[.]process[.]replyMs' \
  || fail "the reply silence budget is not the process's replyMs, which patient states"
for tie in \
  'private abbrev socketWaitCapMs : Nat := Linger[.]App[.]client[.]socketWaitCapMs' \
  'private abbrev startWaitMs : Nat := Linger[.]App[.]client[.]startWaitMs' \
  'private def upgradeWaitMs : Int32 := Int32[.]ofNat Linger[.]App[.]client[.]upgradeWaitMs'; do
  flat_has "$cli_code" "$tie" \
    || fail "a command waits for a daemon other than as linger's client says, which patient states: $tie"
done

# An attach hands its session's daemon over to its own binary exactly as `Handover.plan` decides of
# the attach's mode, this binary's build and the daemon's `info` answer (`upgrade_continues`), and
# asks for the upgrade as `upgrade` does; after that it attaches as any attach does. Only `upgrade`
# and the attach ask a daemon to replace its image, so `ls`, the chooser and `capture` never do.
for tie in \
  'let mirror : Watched := [{] name := s[.]name, connect := watchConnect [{] env with say := fun _ => pure [(][)] [}] s final := finalScreen s [}] let [(]heard, silent[)] ← hearInfo fd match heard with [|] [.]ok fields => if Linger[.]App[.]client[.]handover mode Linger[.]App[.]cli[.]build fields == [.]handOver then close fd if let some why[[:space:]]*← handOver env s then say env s!"kept the older daemon: [{]why[}]" match ← Client[.]connect s[.]id with [|] some fd => let [(]heard, silent[)] ← hearInfo fd attachHeard env s[.]name fd mode mirror heard silent' \
  'let request := Msg[.]upgrade env[.]exe[.]toUTF8[.]toList match ← Client[.]oneShot s[.]id request unshown [(]silenceMs := upgradeWaitMs[)] with [|] some [.]done => return none'; do
  flat_has "$cli_code" "$tie" \
    || fail "an attach hands its daemon over other than as Linger.App.client.handover decides: $tie"
done
[ "$(code_count 'Msg[.]upgrade' 'Linger/*.lean' ':!Linger/*/Suites/*')" -eq 2 ] \
  && [ "$(code_count 'attachSpoken env s fd mode' Linger/App/WorldCode/Api.lean)" -eq 3 ] \
  || fail "only upgrade and an attach, through attachSpoken, ask a daemon to replace its image"
