# The runtime keeps no byte queue of its own. `Linger/Session/CoreCode/Buf.lean` owns the
# long-lived queue of a program's input -- its cap, its drop policy, and the removal of written
# prefixes (`Linger/Session/Proofs/Buf.lean`) --, `Linger/Session/CoreCode/Outbox.lean` what the
# daemon owes each client (`Linger/Session/Proofs/Outbox.lean`), and the runtime shells
# (the session's, the CLI and command jobs) are `IO`,
# so NO theorem can see that the daemon calls those functions rather than
# open-coding the same sums. Without this grep the Buf theorems are arithmetic
# about a value nothing forces the runtime to use. A source-tree property cannot
# be a theorem, so it is a gate, in the same spirit as SHIM_CAP above: evadeable
# by deliberately writing something new, not by reverting a fix.
# On the commit before Buf landed these three found 5 hits (Conn.out, Rt.ptyIn,
# the CLI's info-reply accumulator, and two .extract compactions). `code_grep` prints
# the hits, so each regex is spelled once: two copies of a pattern is two things to
# keep in step.
# One field may hold bytes, `part`, in a session's holder and in its worker: how a word of their
# talk begins that has yet to arrive whole. The talk's own reader gives it back with the words it
# read, which `talk_exact` states, and each reads its channel into it and nothing else
# (scripts/gates/daemon.sh).
[ "$(code_count '^[[:space:]]+[a-zA-Z_]+ : ByteArray' 'Linger/App/WorldCode.lean' 'Linger/App/WorldCode/Api.lean' 'packages/os/Os/WorldCode/Command.lean' 'Linger/Session/WorldCode/*')" -eq 2 ] \
  && [ "$(code_count '^  part : ByteArray := [.]empty$' 'Linger/Session/WorldCode/Daemon/Hold.lean' 'Linger/Session/WorldCode/Daemon/Loop.lean')" -eq 2 ] \
  || fail "a ByteArray field in a runtime shell (use Linger.Session.Buf, which is proved)"
! code_grep 'mut [a-zA-Z_]+ : ByteArray' 'Linger/App/WorldCode.lean' 'Linger/App/WorldCode/Api.lean' 'packages/os/Os/WorldCode/Command.lean' 'Linger/Session/WorldCode/*' \
  || fail "an accumulating ByteArray local in a runtime shell (use Linger.Session.Buf: it is capped)"
! code_grep '[.]extract([^[:alnum:]_]|$)' 'Linger/App/WorldCode.lean' 'Linger/App/WorldCode/Api.lean' 'packages/os/Os/WorldCode/Command.lean' 'Linger/Session/WorldCode/*' \
  || fail "buffer arithmetic in a runtime shell (Buf.bufAdvance owns it, and is proved)"
# The runtime keeps its queues through the bundle `queue_exact` states, `Linger.Session.queue`,
# and calls none of its operations by the name the bundle is built of.
! code_grep '(^|[^[:alnum:]_])(Buf[.]Buf[.]empty|Buf[.]empty|bufOffer|bufAdvance|owedLen|writeFrom)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a queue operation by its name: call it through Linger.Session.queue, the queue queue_exact states"
# The runtime keeps what it owes each client through the bundle `outbox_exact` states,
# `Linger.Session.outbox`, and calls none of its operations by the name the bundle is built of, nor
# on a box, whose type reaches them by a dot: `Box.send` and `c.box.send` alike.
! code_grep '(^|[^[:alnum:]_])(Box|box)[.](owing|send|repaint|count|endsMarked|mark|skipMarks|fill|advance|pending|busy|reads|held|ofHeld|shows)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a part of a client's outbox by its name or on a box: call it through Linger.Session.outbox, the outbox outbox_exact states"
# The runtime keeps each connection's framer through the bundle `framing_exact` states,
# `Linger.Session.framer`, and calls none of its operations by the name the bundle is built of, nor
# on a framer, whose type reaches them by a dot: each call names the framing (`Session.framer.take`),
# so the patterns find `Framer.take`, `framer.take` on a local and `c.framer.take`, a field's,
# wherever `.framer` follows anything but `Session`.
! code_grep '(^|[^[:alnum:]_])Framer[.](take|release|pending|holds|fences)([^[:alnum:]_]|$)|(^|[^[:alnum:]_.])framer[.](take|release|pending|holds|fences)([^[:alnum:]_]|$)|([^n]|[^o]n|[^i]on|[^s]ion|[^s]sion|[^e]ssion|[^S]ession|[[:alnum:]_]Session)[.]framer[.](take|release|pending|holds|fences)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a part of a connection's framer by its name or on a framer: call it through Linger.Session.framer, the framing framing_exact states"
# The chooser's runtime calls its parts through the bundle the chooser's headlines state,
# `Linger.Selector.impl`, and none by the name the bundle is built of.
! code_grep '(^|[^[:alnum:]_])Picker[.](step|enter|relist|matchCount|frame|frameRows|update|fetch|enterAnsi|exitAnsi|parseSnapshot|Snapshot[.]row)([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a part of the chooser by its name: call it through Linger.Selector.impl, the chooser the headlines state"
# The commands' runtime calls what they decide as a daemon answers them through the bundle the
# headlines state, `Linger.App.client`, and none by the name the bundle is built of.
! code_grep '(^|[^[:alnum:]_])(Wait[.](heldNameMs|decide)|Kill[.]decide|Recovery[.](decide|visit|starts)|Capture[.](plan|phases|shows)|Handover[.](plan|Reach[.]of|Refusal[.](of|says))|Patience[.](summaryMs|startWaitMs|socketWaitCapMs|takenWaitMs|upgradeWaitMs))([^[:alnum:]_]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  || fail "a runtime shell calls a part of linger's client by its name: call it through Linger.App.client, the client the headlines state"
# The runtime calls serve's JSON through `Serve.json`, by no part's name, nor, in serve's executor,
# whose namespace reaches three parts bare, by a bare one.
{ ! code_grep '(^|[^[:alnum:]_])(Serve[.](readLine|result|records)|Method[.]reader|Call[.]request[?])([^[:alnum:]_?]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  && ! code_grep '([(]|:=|<[|]|[|]>|←)[[:space:]]*(readLine|result|records)[[:space:]]+[[:alnum:]_(]' 'Linger/App/WorldCode/Serve.lean'; } \
  || fail "a runtime shell calls a part of serve's JSON by its name: call it through Linger.App.Serve.json"
# The runtime calls the remote client's parts through `Serve.remote`, the screens' through
# `Serve.screen`, the peer's through `Serve.peer` and the connection's through `Serve.impl`, by no
# part's name, nor `paint` or `step` bare, which two shells' namespaces reach, nor a state's by dot.
{ ! code_grep '(^|[^[:alnum:]_])(Remote[.](call|heard|found|said|rows|relay|keys)|Screen[.](render|changes)|Line[.]of|Log[.]push|Table[.](row|render|changes)|Serve[.](paint|step)|Peer[.](start|step|State[.](readOnly|version|ended)|Control[.]reader)|State[.](init|phase|subscription|told|latest|watching|client))([^[:alnum:]_?]|$)' 'Linger/*/WorldCode.lean' 'Linger/*/WorldCode/*' \
  && ! code_grep '([(]|:=|<[|]|[|]>|←)[[:space:]]*(paint|step)[[:space:]]+[[:alnum:]_(]|state[.](phase|subscription|told|latest|watching|client)([^[:alnum:]_]|$)' 'Linger/App/WorldCode/Serve.lean' 'Linger/App/WorldCode/Remote.lean'; } \
  || fail "a runtime shell calls a part of the remote client, of serve's screens, of serve-table's peer or of serve's connection by its name: call it through Linger.App.Serve.remote, Linger.App.Serve.screen, Linger.App.Serve.peer or Linger.App.Serve.impl"
