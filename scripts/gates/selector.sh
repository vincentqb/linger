# Selector and decoder proofs concern pure values. Tie each IO consumer to the
# proved function, run the listing and the attach that `main` hands the chooser, the command
# line's own (`Linger.App.Commands.chooserList`, `chooserAttach`, cli_orthogonal), and retain an
# immutable poll snapshot. A native visit queries remote hosts only when the chooser's fetch
# (`Linger.Selector.impl`), fed every
# key and every listing it starts, says remote rows are due (views_stable): when it opens,
# and at once after the refresh key, which also clears and redraws the screen: the next paint is a
# whole frame, as after a resize. Its other listings list local rows alone and keep the last full
# listing's remote rows (withRemote_row_local, withRemote_row_remote), and the header gives their
# age (Picker.ageParts) from the start of the listing that fetched them, as of each listing, so
# no timer of its own repaints it. Each listing shows a target whose daemon did not answer it as
# the listing before it showed it, through the chooser's hold (views_stable), so that its mark
# and its place in a sort are what it last answered.
# A listing the chooser does not take (chooser_explicit), through its bundle's `takes`, ends the
# visit: it takes one that answered done, and one that asked remote hosts and answered not done,
# as `ls -r` does when a host listed nothing.
# Linger.App.Suites.Manager drives the terminal lifetime, failure paths, cadence and handoff itself.
for tie in \
  'if !Linger[.]Selector[.]impl[.]takes full result[.]exitCode then' \
  'return [.]failed result[.]exitCode result[.]stderr' \
  'let listed ← IO[.]ofExcept [(]Linger[.]Selector[.]impl[.]parseSnapshot result[.]stdout[)]' \
  'let arrived := if full then listed else listed[.]withRemote lastFull' \
  'let incoming := Linger[.]Selector[.]impl[.]hold held arrived [(][(]statusesOf arrived[)][.]getD · default[)]' \
  'held := incoming' \
  'let mut held : Linger[.]Selector[.]Picker[.]Snapshot := [{][}]' \
  'let mut state := Linger[.]Selector[.]Picker[.]init [[]] !readOnly' \
  'let mut decoder := Input[.]init' \
  'let mut remoteDue := true' \
  'remoteDue := Linger[.]Selector[.]impl[.]fetch remoteDue [(][.]key key[)]' \
  'full := remoteDue' \
  'remoteDue := Linger[.]Selector[.]impl[.]fetch remoteDue [.]list' \
  'let fds := #[[]stdinFd[]]' \
  'let events := #[[]POLLIN[]]' \
  'let ready ← poll fds events 50' \
  'writeAll stdoutFd [(]ByteArray[.]mk Linger[.]Selector[.]impl[.]enterAnsi[.]toArray[)]' \
  'writeAll stdoutFd [(]ByteArray[.]mk [(]Terminal[.]Title[.]ansi "linger"[)][.]toArray[)]' \
  'writeAll stdoutFd [(]ByteArray[.]mk Linger[.]Selector[.]impl[.]exitAnsi[.]toArray[)]' \
  'writeAll stdoutFd [(]ByteArray[.]mk [(]Terminal[.]Title[.]ansi ""[)][.]toArray[)]' \
  'discard child[.]wait' \
  'let child ← IO[.]Process[.]spawn [{] cmd := executable, args := attach target readOnly [}]'; do
  code_grep "^[[:space:]]+$tie$" Linger/Selector/WorldCode.lean >/dev/null \
    || fail "manager bypassed a proved value or fixed IO boundary: $tie"
done
picker_code="$(awk '{ $1 = $1; printf "%s ", $0 }' Linger/Selector/WorldCode.lean)"
# Pin traversal through shared row pieces, frame insertion and complete metadata
# replacement. Computing rows or refreshed state without consuming them is
# insufficient. The loop seams fix the frame, poll/decode/step, then refresh ordering.
# A completed snapshot must not replace the target underneath an unread key.
# Preserve byte order and consume both decoder results through the chooser's binding, its bundle's
# `keyOf` (chooser_explicit), before dispatch.
for tie in \
  'for byte in bytes do let [(]next, emitted[)] := Input[.]feed decoder byte decoder := next keys := keys [+][+] [(]emitted[.]filterMap Linger[.]Selector[.]impl[.]keyOf[)][.]toArray else if Input[.]pending decoder && [(]← monotonicMs[)] - lastInput ≥ escapeMs then let [(]next, emitted[)] := Input[.]flush decoder decoder := next keys := [(]emitted[.]filterMap Linger[.]Selector[.]impl[.]keyOf[)][.]toArray for key in keys do' \
  'let incomingStatuses := statusesOf incoming let ordered := Linger[.]Display[.]listing[.]sort [(]incomingStatuses[.]getD · default[)] incoming[.]candidates let next := if loaded then Linger[.]Selector[.]impl[.]relist state sorting ordered incoming[.]descriptions else Linger[.]Selector[.]impl[.]enter state left focus ordered incoming[.]descriptions let atHome := [(]incoming[.]atHome home[)][.]keepColumns [(]if loaded && !sorting then snapshot[.]layout else none[)] let now ← monotonicMs let age := fetched[.]map fun start => [(]now - start[)] / 1000 dirty := dirty [|][|] !loaded [|][|] next != state [|][|] atHome != snapshot [|][|] age != remoteAge state := next snapshot := atHome statuses := incomingStatuses remoteAge := age loaded := true nextListing := [(]← monotonicMs[)] [+] 1000' \
  'while true do if ← sizes[.]came then shown := none dirty := true let current ← winsizeGet stdoutFd if dirty [|][|] !sizes[.]heard && current != size then let rows := Linger[.]Selector[.]impl[.]frameRows state snapshot [(]statuses[.]getD · default[)] loaded paint false remoteAge current[.]1[.]toNat current[.]2[.]toNat let frame := match shown with [|] some before => if current == size then Linger[.]Selector[.]impl[.]update before rows else Linger[.]Selector[.]impl[.]frame state snapshot [(]statuses[.]getD · default[)] loaded paint false remoteAge current[.]1[.]toNat current[.]2[.]toNat [|] none => Linger[.]Selector[.]impl[.]frame state snapshot [(]statuses[.]getD · default[)] loaded paint false remoteAge current[.]1[.]toNat current[.]2[.]toNat if !frame[.]isEmpty then writeAll stdoutFd [(]ByteArray[.]mk frame[.]toArray[)] shown := some rows size := current dirty := false let ready ← poll fds events 50' \
  'for key in keys do remoteDue := Linger[.]Selector[.]impl[.]fetch remoteDue [(][.]key key[)] if key == [.]refresh then shown := none dirty := true state := Linger[.]Selector[.]impl[.]relist state true [(]Linger[.]Display[.]listing[.]sort [(]statuses[.]getD · default[)] state[.]candidates[)] state[.]descriptions snapshot := snapshot[.]keepColumns none sortNext := true if !loaded && key == [.]accept then continue match Linger[.]Selector[.]impl[.]step state key with [|] [.]stay next => dirty := dirty [|][|] next != state state := next [|] [.]attach target [|] [.]create target => return [.]attach target [{] snapshot with candidates := state[.]candidates [}] [|] [.]cancel => return [.]cancel if let some result[[:space:]]*← Os[.]Shell[.]Command[.]poll pending then' \
  'if full then lastFull := listed fetched := some started let arrived := if full then listed else listed[.]withRemote lastFull let incoming := Linger[.]Selector[.]impl[.]hold held arrived [(][(]statusesOf arrived[)][.]getD · default[)] held := incoming' \
  'nextListing := [(]← monotonicMs[)] [+] 1000 if [(]← pending[.]get[)][.]isNone && [(]remoteDue [|][|] [(]← monotonicMs[)] ≥ nextListing[)] then full := remoteDue remoteDue := Linger[.]Selector[.]impl[.]fetch remoteDue [.]list let args := list full started ← monotonicMs sorting := sortNext sortNext := false pending[.]set [(]some [(]← Os[.]Shell[.]Command[.]start executable args[)][)] return [.]cancel finally' \
  'finally Os[.]Shell[.]Command[.]stop pending 1000' \
  'let mut focus ← [(]Linger[.]Os[.]Env[.]inSession [(]← IO[.]getEnv "LINGER_SESSION"[)][)][.]bindM nameOf' \
  'match ← choose executable list [(]readOnly := readOnly[)] [(]heard := stops[.]came[)] [(]left := left[)] [(]focus := focus[)] with' \
  '[|] [.]attach target displayed => left := displayed[.]candidates focus := some target let child' \
  'let ready ← poll fds events 50 if let some signal[[:space:]]*← heard then return [.]stopped signal' \
  'IO Linger[.]Os[.]Answer := watching handbackSignals Linger[.]Os[.]Answer[.]stopped fun stops => do let mut left : List String := [[][]] let mut focus ← [(]Linger[.]Os[.]Env[.]inSession [(]← IO[.]getEnv "LINGER_SESSION"[)][)][.]bindM nameOf while true do' \
  'discard child[.]wait if let some signal[[:space:]]*← stops[.]came then return [.]stopped signal return [.]done'; do
  flat_has "$picker_code" "$tie" \
    || fail "manager lost its selection, refresh, process ownership or attach contract: $tie"
done
# The chooser spells no command line of its own: it runs the ones `main` hands it.
[ -z "$(code_grep '"(ls|attach|-r|--porcelain|--read-only|--)"' Linger/Selector/WorldCode.lean)" ] \
  || fail "the chooser spells a command line of its own: run the listing and the attach main hands it (Linger.App.Commands.chooserList, chooserAttach)"
# The keys a person presses request actions only as the chooser's bundle binds them
# (`Linger.Selector.impl.keyOf`), which chooser_explicit holds to the spec's `Key.ofInput`: the
# program names the spec's bindings only in the bundle.
[ -z "$(code_grep '(^|[^[:alnum:]_])Key[.]ofInput([^[:alnum:]_]|$)' \
      'Linger/*/CoreCode.lean' 'Linger/*/CoreCode/*.lean' 'Linger/*/WorldCode.lean' \
      'Linger/*/WorldCode/*.lean' ':!Linger/Selector/CoreCode/Picker.lean')" ] \
  || fail "the program binds a key outside Linger.Selector.impl, whose keyOf chooser_explicit states"
# Work follows events (views_stable): no clock decides a remote query. Whether a listing
# queries remote hosts is set only where it starts and only from what the chooser's fetch says of
# the events since the chooser opened.
[ -z "$(code_grep '(^|[^[:alnum:]_.])(full|remoteDue)[[:space:]]*:=' Linger/Selector/WorldCode.lean \
    | grep -v -F -e 'let mut full := true' -e 'full := remoteDue' \
      -e 'let mut remoteDue := true' -e 'remoteDue := Linger.Selector.impl.fetch remoteDue ')" ] \
  || fail "the chooser decides a remote query outside Linger.Selector.impl.fetch, which only its opening and the refresh key make due"
