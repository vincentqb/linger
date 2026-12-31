[ "$(code_count '^[[:space:]]+[a-zA-Z_]+ : ByteArray' 'Linger/App/WorldCode.lean' 'Linger/App/WorldCode/Api.lean' 'packages/os/Os/WorldCode/Command.lean' 'Linger/Session/WorldCode/*')" -eq 2 ] \
  && [ "$(code_count '^  part : ByteArray := [.]empty$' 'Linger/Session/WorldCode/Daemon/Hold.lean' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 2 ] \
  || fail "a ByteArray field in a runtime shell (use Linger.Session.Buf, which is proved)"
! code_grep 'mut [a-zA-Z_]+ : ByteArray' 'Linger/App/WorldCode.lean' 'Linger/App/WorldCode/Api.lean' 'packages/os/Os/WorldCode/Command.lean' 'Linger/Session/WorldCode/*' \
  || fail "an accumulating ByteArray local in a runtime shell (use Linger.Session.Buf: it is capped)"
! code_grep '[.]extract([^[:alnum:]_]|$)' 'Linger/App/WorldCode.lean' 'Linger/App/WorldCode/Api.lean' 'packages/os/Os/WorldCode/Command.lean' 'Linger/Session/WorldCode/*' \
  || fail "buffer arithmetic in a runtime shell (Buf.bufAdvance owns it, and is proved)"
starts="$(code_grep 'asTask|mapTask|bindTask|Task[.](spawn|map|bind)|Process[.](output|run)' \
    'Linger/*.lean' 'packages/*.lean' \
    ':!Linger/*/Suites/*' ':!packages/*/Suites/*' ':!Linger/*/WorldCode/Checks.lean' \
    ':!packages/*/WorldCode/Checks.lean' ':!packages/*/WorldCode/Checks/*' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
[ "$starts" = 'packages/os/Os/WorldCode.lean: IO.asTask act Task.Priority.dedicated' ] \
  || fail "linger starts a thread other than once one can (Os.Shell.dedicated): $starts"
command_code="$(awk '{ $1 = $1; printf "%s ", $0 }' packages/os/Os/WorldCode/Command.lean)"
for tie in \
  'private def signalOf [(]pid signal : UInt32[)] [(]group : Bool[)] [(]ended : Std[.]Mutex [(]Option [(]Except IO[.]Error UInt32[)][)][)] : IO Unit := do ended[.]atomically do if [(]← get[)][.]isNone then if group then try discard <[|] Os[.]Shell[.]signalGroup pid signal catch _ => pure [(][)] try Os[.]Shell[.]kill pid signal catch _ => pure [(][)]' \
  'ended[.]atomically do if let some ended[[:space:]]*← get then return some ended let ended : Option [(]Except IO[.]Error UInt32[)] ← match ← Os[.]Shell[.]reapNohang pid with [|] [.]running => pure none [|] [.]exited code => pure [(]some [(][.]ok code[.]toUInt32[)][)] [|] [.]signaled signal => pure [(]some [(][.]ok [(]128 [+] signal[.]toUInt32[)][)][)] [|] [.]unreapable => pure [(]some [(][.]error [(]IO[.]userError s!"[{]what[}]: process [{]pid[}] cannot be reaped"[)][)][)] set ended return ended' \
  'let taken ← e[.]state[.]modifyGet fun s => match s[.]fd, s[.]closing with [|] some fd, false => [(]some fd, [{] s with users := s[.]users [+] 1 [}][)] [|] _, _ => [(]none, s[)] let some fd := taken [|] return none try return some [(]← act fd[)] finally let last ← e[.]state[.]modifyGet fun s => if s[.]closing && s[.]users == 1 then [(]s[.]fd, [{] s with fd := none, users := 0 [}][)] else [(]none, [{] s with users := s[.]users - 1 [}][)] if let some fd := last then Os[.]Shell[.]close fd' \
  'let now ← e[.]state[.]modifyGet fun s => if s[.]users == 0 then [(]s[.]fd, [{] s with fd := none, closing := true [}][)] else [(]none, [{] s with closing := true [}][)] if let some fd := now then Os[.]Shell[.]close fd'; do
  flat_has "$command_code" "$tie" \
    || fail "a process a command runs is signalled, or its pipe closed, while another may reap or use it: $tie"
done
follows="$(awk '/stepShared wake \([.][a-z]+ id( |[)])/ && !/[.]opened id/ \
      && prev !~ /if ← holds id number then$/ \
      && prev !~ /stepShared wake \([.][a-z]+ id( |[)])/ { print "  " FNR ": " $0 }
    { prev = $0 }' Linger/App/WorldCode/Serve.lean)"
[ -z "$follows" ] && [ "$(code_count 'if ← holds id number then$' Linger/App/WorldCode/Serve.lean)" -ge 8 ] \
  || fail "a follow of serve hands its connection's step an event without looking whether it still holds its watch:
$follows"
[ "$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/App/WorldCode/Serve.lean \
    | grep -o 'catch _ => pure [.]unknown unfollow conn wake id number found' | wc -l)" -eq 2 ] \
  && [ "$(code_count 'unfollow conn wake id number found [(]' Linger/App/WorldCode/Serve.lean)" -eq 2 ] \
  || fail "a follow of serve can end other than counted over (unfollow)"
! code_grep '(^|[^A-Za-z0-9_.])Leeway[.]|Name[.]sanitize' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean Linger/Session/WorldCode/Client.lean \
  || fail "noninteractive command lookup must not search for or rewrite a name"
! code_grep '^[[:space:]]*[|] [[]?"[a-z][a-z-]*"' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  || fail "a command word is matched outside the command table (Commands.lookup)"
! code_grep '"usage: linger' Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  || fail "a usage error bypasses the command table (cli.usageLine)"
! code_grep '"(resume|start)"' Linger/Import/WorldCode.lean \
  || fail "the save reader starts a program; an attach of a pane writes its checkpoint only"
! code_grep '(IO[.]FS[.](writeFile|writeBinFile|removeFile|removeDir|removeDirAll|rename|createDir|createDirAll|hardLink|withFile|Handle[.]mk)|Os[.]Shell[.](replaceFile|writeFile|makeDirs?|chmod)|setAccessRights)' Linger/Import/WorldCode.lean \
  || fail "the save reader names a call that writes, moves or deletes a file; it writes only a checkpoint (Os.Shell.createFile) and an end record (Record.save)"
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
Linger/Session/WorldCode/Client.lean: let output ← Tty.of stdoutFd
Linger/Session/WorldCode/Client.lean: let output ← Tty.of stdoutFd
packages/os/Os/WorldCode.lean: def stdoutFd : UInt32 := 1'
[ "$term_writes" = "$expected_term_writes" ] \
  || fail "the program's terminal writes changed; name each here with whose bytes it writes:
$term_writes"
tty_code='Linger/*.lean :!Linger/*/Suites/* :!Linger/*/Proofs/* :!Linger/*/Tests/* packages/*.lean :!packages/*/Suites/* :!packages/*/Proofs/* :!packages/*/Tests/*'
tty_writes="$(code_grep '(^|[^[:alnum:]_])(writeOut|writePiece|sayBack|ttyOpenAgain|stderrFd)([^[:alnum:]_]|$)' $tty_code \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_tty_writes='Linger/App/WorldCode.lean: if said.fresh then Client.sayBack (Linger.App.cli.render said)
Linger/Session/WorldCode/Client.lean: match ← ttyOpenAgain fd with
Linger/Session/WorldCode/Client.lean: private def writeOut (t : Tty) (bytes : ByteArray) (stop piece : Nat) (late : Option Nat) :
Linger/Session/WorldCode/Client.lean: match ← writePiece t.fd bytes sent most with
Linger/Session/WorldCode/Client.lean: def sayBack (text : String) : IO Unit := do
Linger/Session/WorldCode/Client.lean: let errors ← Tty.of stderrFd
Linger/Session/WorldCode/Client.lean: discard <| writeOut errors bytes bytes.size 1 (some limit)
Linger/Session/WorldCode/Client.lean: let sent ← writeOut out (Session.queue.pending s.bytes) (min s.owed Attach.readCap) pieceCap none
Linger/Session/WorldCode/Client.lean: discard <| writeOut output leave leave.size pieceCap (some limit)
Linger/Session/WorldCode/Client.lean: discard <| writeOut output leave leave.size pieceCap (some limit)
packages/os/Os/WorldCode.lean: def ttyOpenAgain (fd : UInt32) : IO (Option UInt32) := do
packages/os/Os/WorldCode.lean: let again ← Boundary.ttyOpenAgain fd
packages/os/Os/WorldCode.lean: def writePiece (fd : UInt32) (bytes : ByteArray) (off max : Nat) : IO Os.Write.Result :=
packages/os/Os/WorldCode.lean: def stderrFd : UInt32 := 2
packages/os/Os/WorldSpec.lean: private opaque ttyOpenAgain (fd : UInt32) : IO Int64'
[ "$tty_writes" = "$expected_tty_writes" ] \
  || fail "what writes an attach's terminal changed; name each write here with whose bytes it writes:
$tty_writes"
tty_gives="$(code_grep 'Tty[.]of|[.]offer |(^|[^[:alnum:]_])(t|input|output|errors)[.]fd([^[:alnum:]_]|$)' \
    Linger/Session/WorldCode/Client.lean \
  | grep -v 'Session[.]queue[.]offer ' \
  | sed -E 's/^([^:]+):[0-9]+:[[:space:]]*/\1: /')"
expected_tty_gives='Linger/Session/WorldCode/Client.lean: private def Tty.of (fd : UInt32) : IO Tty := do
Linger/Session/WorldCode/Client.lean: Os.Shell.close t.fd
Linger/Session/WorldCode/Client.lean: let found ← poll #[t.fd] #[POLLOUT] (Int32.ofNat (min wait 0x7FFFFFFF))
Linger/Session/WorldCode/Client.lean: match ← writePiece t.fd bytes sent most with
Linger/Session/WorldCode/Client.lean: throw (IO.userError s!"the terminal is gone (fd {t.fd})")
Linger/Session/WorldCode/Client.lean: let errors ← Tty.of stderrFd
Linger/Session/WorldCode/Client.lean: private def Screen.offer (s : Screen) (more : ByteArray) (own : Bool) : Screen :=
Linger/Session/WorldCode/Client.lean: screen.modify (·.offer own.toByteArray true)
Linger/Session/WorldCode/Client.lean: let input ← Tty.of stdinFd
Linger/Session/WorldCode/Client.lean: let output ← Tty.of stdoutFd
Linger/Session/WorldCode/Client.lean: #[(input.fd, typed), (fd.getD closedFd, taken),
Linger/Session/WorldCode/Client.lean: (← screen.get).waits output.fd, (ready, POLLIN)],
Linger/Session/WorldCode/Client.lean: read input.fd (USize.ofNat (← room.get))
Linger/Session/WorldCode/Client.lean: screen.modify (·.offer (ByteArray.mk shown.toArray) false)
Linger/Session/WorldCode/Client.lean: (← screen.get).waits output.fd],
Linger/Session/WorldCode/Client.lean: let held ← drained input.fd ((← monotonicMs) + Linger.Session.process.replyMs)
Linger/Session/WorldCode/Client.lean: let output ← Tty.of stdoutFd
Linger/Session/WorldCode/Client.lean: screen.modify (·.offer bytes.toByteArray false)
Linger/Session/WorldCode/Client.lean: screen.modify (·.offer (Terminal.Title.update (.of view) title).toByteArray false)
Linger/Session/WorldCode/Client.lean: let (room, events) := (← screen.get).waits output.fd'
[ "$tty_gives" = "$expected_tty_gives" ] \
  || fail "what gives an attach's terminal bytes, or uses its descriptors, changed; name each here:
$tty_gives"
api_streams="$(code_grep '(stdoutFd|stderrFd|IO[.]e?print|getStdout|getStderr|getEnv|IO[.]Process[.](spawn|output|run))' \
    Linger/App/WorldCode/Api.lean Linger/App/CoreCode/Api.lean \
  | grep -v ':[[:space:]]*if interactive && [(]![(]← stdinIsTty[)] [|][|] ![(]← [(]← IO[.]getStdout[)][.]isTty[)][)] then$' \
  | grep -v ':[[:space:]]*unless Linger[.]Os[.]Env[.]escapes true [(]← IO[.]getEnv "TERM"[)] do$' \
  || true)"
[ -z "$api_streams" ] \
  || fail "the Lean API writes to a standard stream, runs a process of its own or reads the environment: $api_streams"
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
