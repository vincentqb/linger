module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Linger.App.CoreSpec.Wrong.Serve
public import Linger.Os.CoreSpec.Wrong

public section

/-! # The command line's wrong parts

The wrong parts the kills put in place of linger's: the command line, its command table and its
route, `kill`'s rule, the handover's plans and the client's policies, each with what it gets
wrong, and the parts they are built from, over `Linger.App.CoreSpec`, which imports what the
command line is stated in, `Linger.App.CoreSpec.Commands`, and over `serve`'s wrong parts,
`Linger.App.CoreSpec.Wrong.Serve`, whose answer `Cli.doneAnyway` gives. `Challenge.lean` imports
this module for its kills. Bodies are exposed: each definition here is its own specification. -/

namespace Linger.App.Commands

/-- The command table before commands were one to one with operations, a wrong part: each of a
command's spellings its own row, and `info` and `get` readers of what `ls` reports. Every
operation has a command in it, but some have several. -/
@[expose]
def aliased : List Command :=
  [("attach", .attach), ("a", .attach), ("ls", .list), ("list", .list), ("l", .list),
        ("start", .start), ("resume", .resume), ("send", .send), ("s", .send), ("detach", .detach),
        ("d", .detach), ("kill", .kill), ("k", .kill), ("info", .list), ("i", .list),
        ("capture", .capture), ("c", .capture), ("resize", .resize), ("wait", .wait), ("w", .wait),
        ("get", .list), ("g", .list), ("rename", .rename)].map
    fun (word, op) => { word, op, options := [], named := .all, operands := "", summary := "" }

/-- A command's row with no options, no operands and no summary, a part of a wrong table: its word,
its operation and how many names it reads alone. -/
@[expose]
def Command.wordOnly (command : Command) : Command :=
  { command with
    options := [], operands := "", summary := "" }

end Linger.App.Commands

namespace Linger.App.Api

/-- A wrong part: a route on which `detach` takes `kill`'s transition, and every other request
its own. -/
@[expose]
def Request.crossed : Request → Act
  | .detach target => (Request.kill target).act
  | request => request.act

end Linger.App.Api

namespace Linger.App.Kill

/-- The rule before the one `kill` follows, a wrong part, with its patience `patience`: only a name
no process holds was an ending, so a newer session that took the name read as the session not
ended, and so did a process `kill` cannot tell from the daemon it asked, once `patience` had
passed since the daemon took the request at `taken`. -/
@[expose]
def byLock (patience taken now : Nat) : Heard → Next
  | .free => .answer .done
  | _ => if taken + patience ≤ now then .answer .refused else .again

end Linger.App.Kill

namespace Linger.App.Handover

/-- A wrong plan, which a kill names: hand over every daemon that can hand its session to this
binary, whatever its build, so a command would hand a daemon over to an equal or a lower build. -/
@[expose]
def anyBuild (act : Api.Act) (_ : Nat) (fields : List (String × String)) : Plan :=
  if act.needsWire = true ∧ (Daemon.ofInfo fields).hands = true then .handOver else .keep

/-- A wrong plan, which a kill names: hand an older daemon over before a writable attach alone, as
linger did before every command that must speak the session's wire handed one over, so that a
send, a pipe, a rename and a read-only attach refuse a daemon they could have handed over. -/
@[expose]
def keepsSend (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  match act with
  | .attach .writable _ =>
    if (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then .handOver
    else .keep
  | _ => .keep

/-- A wrong plan, which a kill names: hand an older daemon over before a listing too, whose `info`
every wire level answers alike, so that `ls` would replace a daemon's image. -/
@[expose]
def handsListing (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if
      (act.needsWire || act matches .list _) = true ∧
        (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then
    .handOver
  else .keep

/-- A wrong plan, which a kill names: hand an older daemon over when it can, and otherwise keep it,
as linger did before it took a session over, so that a command refuses a daemon that hands nothing
over and the session stays unreachable. -/
@[expose]
def strands (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if
      act.needsWire = true ∧
        (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then
    .handOver
  else .keep

/-- A wrong plan, which a kill names: take the session over before a listing too, so that `ls`
would end a daemon. -/
@[expose]
def takesListing (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if
      act.needsWire = true ∧
        (Daemon.ofInfo fields).hands = true ∧ (Daemon.ofInfo fields).older b = true then
    .handOver
  else
    if (act.needsWire || act matches .list _) = true ∧ Reach.of b fields = .older then .takeOver
    else .keep

/-- A wrong plan, which a kill names: take the session over from every daemon that speaks an older
wire, or none, one that could hand its session over included, whose handoff carries what a
takeover loses: its screen as it is, its clients and its program's end. -/
@[expose]
def takesHanding (act : Api.Act) (b : Nat) (fields : List (String × String)) : Plan :=
  if act.needsWire = true ∧ (Reach.of b fields = .older ∨ Reach.of b fields = .handover) then
    .takeOver
  else .keep

/-- A wrong policy, which a kill names: run the image of an older daemon whatever the words, so
that a command that linger before names reads otherwise, a rename it did not have or a read-only
attach it read as a session named `--read-only`, would act on another session, or create one. -/
@[expose]
def runsAnyWords (s : Stranded) : Bool :=
  s.images && s.verified && !s.self && s.argv.isSome && (s.reach == .older || s.reach == .newer)

/-- A wrong policy, which a kill names: run the daemon's image even when it is the command's own
binary, which would run itself again without end. -/
@[expose]
def runsItself (s : Stranded) : Bool := runsImage { s with self := false }

/-- A wrong policy, which a kill names: run the image of the process that answered on the
session's socket without proving that it is the session's daemon. -/
@[expose]
def runsUnverified (s : Stranded) : Bool := runsImage { s with verified := true }

/-- A wrong policy, which a kill names: run an older daemon's image where it reads the
environment's directories otherwise, an empty `XDG_RUNTIME_DIR` as the directory `/linger`, so
that it would look for the session where it is not, and create one there. -/
@[expose]
def runsMisread (s : Stranded) : Bool := runsImage { s with misread := false }

/-- A wrong policy, which a kill names: never run a daemon's image, so that a command refuses a
session wherever the takeover fails, as on a system that lets no process take another's
descriptors. -/
@[expose]
def runsNothing (_ : Stranded) : Bool := false

end Linger.App.Handover

namespace Linger.App

/-- A wrong client: one whose `wait` answers that it could not find out, whatever a look heard. -/
@[expose]
def Client.waitFails {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with wait := fun _ _ _ _ => .answer .unknown }

/-- A wrong client: one that looks at a held name only for `drainMs`, an ending daemon's drain,
and not for its program's stop too, and declares that patience: its `wait` gives up on a name
held `drainMs` from the look that first found it so, its `kill` on a daemon that still answers as
itself, or a process it cannot tell from it, `drainMs` after the daemon took its request, and both
otherwise decide as `K`'s do, so that it is consistent with itself. -/
@[expose]
def Client.drainOnly {V : Type} (K : Client.Policy V) (drainMs : Nat) : Client.Policy V :=
  { K with
    heldNameMs := drainMs
    wait := fun deadline heldSince now heard =>
      match heard, heldSince with
      | .held, some since =>
        if since + drainMs ≤ now then .answer .unknown else K.wait deadline heldSince now .held
      | heard, _ => K.wait deadline heldSince now heard
    kill := fun taken now heard =>
      match heard with
      | .asked => if taken + drainMs ≤ now then .answer .refused else K.kill taken now .asked
      | .held => if taken + drainMs ≤ now then .answer .unknown else K.kill taken now .held
      | heard => K.kill taken now heard }

/-- A wrong client: `K`, declaring a patience, `patienceMs`, that its `wait` and its `kill` do not
read. -/
@[expose]
def Client.unreadPatience {V : Type} (K : Client.Policy V) (patienceMs : Nat) : Client.Policy V :=
  { K with heldNameMs := patienceMs }

/-- A wrong client: one whose `wait` looks again at a name whose end record says that a signal
stopped its daemon, which saved the session, as a wait for its program's own end would, so that it
waits for a resume nobody may make, where linger's answers that the session was saved, and by which
signal; it otherwise decides as `K`'s does. The headline that what linger says of an ending is what
happened rejects it. -/
@[expose]
def Client.waitsOnSaved {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .recorded (some (.saved _)) => .again none
      | heard => K.wait deadline heldSince now heard }

/-- A wrong client: one whose `wait` decides as `K`'s does only on an ending, from the daemon or
the end record, and on a held name, and looks again at everything else, a refusal, an older
daemon's status, a name no session took and silence past its deadline, so that a wait on a name
no session took looks for ever, where linger's answers that no session has it. The headline that
what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.looksOn {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .ended _ | .recorded (some _) | .held => K.wait deadline heldSince now heard
      | _ => .again none }

/-- A wrong client: one whose `wait` counts a held name's time from its latest look, not from the
first that found it held, so that a name held across looks closer together than `K.heldNameMs`
never fails, and the wait goes on until its deadline, or for ever; it otherwise decides as `K`'s
does. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.restartsHold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match K.wait deadline heldSince now heard with
      | .again (some _) => .again (some now)
      | next => next }

/-- A wrong client: one whose `wait` takes a name a daemon of another runtime directory holds
(`Wait.Heard.elsewhere`) for one held while a daemon starts or ends (`Wait.Heard.held`), so that
it gives up on a session that runs there once `K.heldNameMs` has passed, where linger's looks again
until that session ends; it otherwise decides as `K`'s does. The headline that what linger says of
an ending is what happened rejects it. -/
@[expose]
def Client.daemonAsHeld {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .elsewhere => K.wait deadline heldSince now .held
      | heard => K.wait deadline heldSince now heard }

/-- A wrong client: one whose `kill` follows the rule before linger's (`Kill.byLock`), with its own
patience. -/
@[expose]
def Client.byLock {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kill := Kill.byLock K.heldNameMs }

/-- A wrong client: one whose `kill` answers that it timed out, as `timeout` does, of a look that
hears `stuck` once `K.heldNameMs` has passed since the daemon it asked took its request, where
linger's answers that the session did not end, when `stuck` is that daemon, or that it could not
find out, when it is a process it cannot tell from that daemon; it otherwise decides as `K`'s does.
The headline that what linger says of an ending is what happened rejects it, for `.asked` and for
`.held`. -/
@[expose]
def Client.killsLate {V : Type} (K : Client.Policy V) (stuck : Kill.Heard) : Client.Policy V :=
  { K with
    kill := fun taken now heard =>
      if heard = stuck ∧ taken + K.heldNameMs ≤ now then .answer .late else K.kill taken now heard }

/-- A wrong client: one whose `kill` looks at the name once: where `K`'s looks again, it answers
that it timed out, as `timeout` does, so that a session still ending reads as a kill that ran out
of time. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.looksOnce {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kill := fun taken now heard =>
      match K.kill taken now heard with
      | .again => .answer .late
      | next => next }

/-- A wrong client: one whose attach resumes a saved session, or shows it to a watcher, whatever
its end record says, so that an ended session's record is never told or discarded. -/
@[expose]
def Client.alwaysResumes {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with visit := fun viewer _ => if viewer == .watcher then [.show] else [.resume] }

/-- A wrong client: one whose attach begins a daemon at every look that finds no session at its
name, as linger's did when a daemon it began hung up before it said what it is, so that a session
whose program cannot start was begun again and again. The headline that an attach begins one
daemon at most rejects it. -/
@[expose]
def Client.restarts {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with starts := fun _ => true }

/-- A wrong client: one whose attach begins no daemon, so that a name with no session gets none.
The headline that an attach begins one daemon at most rejects it. -/
@[expose]
def Client.neverStarts {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with starts := fun _ => false }

/-- A wrong client: one whose attach reads a saved session, whose end record says that a signal
stopped its daemon, which saved the session, as an ending that signal gave its program, which it
tells, and discards the session, whoever attaches, which a resume would run again. The headline
that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.savedAsKilled {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.saved signal) => [.show, .tell (.signaled signal), .discard]
      | _ => K.visit viewer record }

/-- A wrong client: one whose attach reads what a name with a checkpoint keeps as `wait` answers
it (`K.kept`, `Kept.answer`): it tells and discards a session whose record reads as its program's
end, as `wait` reads a checkpoint whose record does not say how its program ended, that of a
session whose daemon died while its program ran, which a resume would run again from its last
save. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.visitsAsWaits {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match (K.kept record true false false).answer with
      | some (.program outcome) => [.show, .tell outcome, .discard]
      | _ => if viewer == .watcher then [.show] else [.resume] }

/-- A wrong client: one that reads whatever a name keeps as an end record alone of an ending linger
did not see, as a reader that never decoded the record would. The headline that what linger says
of an ending is what happened rejects it. -/
@[expose]
def Client.unknowing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kept := fun _ _ _ _ => .ending .unknown }

/-- A wrong client: one whose attach takes a saved session whose name has no end record for one
that ended in a way linger did not see: it tells that ending and discards the session, which a
resume would run again. The headline that what linger says of an ending is what happened rejects
it. -/
@[expose]
def Client.missingEnded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record with
      | none => [.show, .tell .unknown, .discard]
      | some bytes => K.visit viewer (some bytes) }

/-- A wrong client: one whose attach takes no step at a name whose end record holds bytes no
record has, as a damaged record's or a newer linger's, or a dismissal's record, and otherwise does
what `K`'s does, so that the attach returns at once, as if detached, where linger's resumes the
session. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.visitsKnown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.map Session.Record.decode with
      | some none | some (some .dismissed) => []
      | _ => K.visit viewer record }

/-- A wrong client: one whose read-only attach discards a session whose program ended, once it
showed it and told how it ended, as a typist's does, so that a look that cannot type ends the
session a typist would come back to. The headline that what linger says of an ending is what
happened rejects it. -/
@[expose]
def Client.watcherDiscards {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended outcome) =>
        if viewer == .watcher then [.show, .tell outcome, .discard] else K.visit viewer record
      | _ => K.visit viewer record }

/-- A wrong client: one whose writable attach on a terminal a program gives discards a session
whose program exited, once it showed it and told how it ended, as a typist's does, so that a
program that attaches for a person, as `serve`'s `session/attach` does, ends a result that the
person never saw. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.agentDiscards {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended outcome) =>
        if viewer == .agent && !outcome.interrupts then [.show, .tell outcome, .discard]
        else K.visit viewer record
      | _ => K.visit viewer record }

/-- A wrong client: one whose writable attach shows a session whose program a signal ended, tells
that ending and discards the session, as an exit's, so that a signal linger did not send, as the
system's stop at shutdown sends it, ends a session that nobody ended. The headline that what linger
says of an ending is what happened rejects it. -/
@[expose]
def Client.interruptedShown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended (.signaled signal)) =>
        if viewer == .watcher then K.visit viewer record
        else [.show, .tell (.signaled signal), .discard]
      | _ => K.visit viewer record }

/-- A wrong client: one whose writable attach shows a session whose end linger did not see, as of
a program it took over, tells that ending and discards the session, as an exit's, so that a session
whose daemon could not see its program's end is ended for it. The headline that what linger says
of an ending is what happened rejects it. -/
@[expose]
def Client.unknownShown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun viewer record =>
      match record.bind Session.Record.decode with
      | some (.ended .unknown) =>
        if viewer == .watcher then K.visit viewer record else [.show, .tell .unknown, .discard]
      | _ => K.visit viewer record }

/-- A wrong client: one that runs every step of a plan in one hold of the name's locks. -/
@[expose]
def Client.heldThrough {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with phases := fun steps => [.locked steps] }

/-- A wrong client: one whose capture writes what it rendered before it lets the locks go. -/
@[expose]
def Client.writesInside {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .write, .release] }

/-- A wrong client: one whose capture loads and renders under the locks and lets them go, but never
writes what it rendered, so that it prints nothing. -/
@[expose]
def Client.writesNothing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.acquire, .load, .render, .release] }

/-- A wrong client: one whose capture reads the checkpoint holding none of the name's locks, as a
reader that trusted the atomic rename would, while a resume or a kill of the name may be under
way. -/
@[expose]
def Client.readsUnlocked {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with capture := [.load, .render, .write] }

/-- A wrong client: one whose commands keep every daemon as it is. -/
@[expose]
def Client.keeps {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := fun _ _ _ => .keep }

/-- A wrong client: one whose commands hand a daemon over whatever its build
(`Handover.anyBuild`). -/
@[expose]
def Client.anyBuild {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.anyBuild }

/-- A wrong client: one that hands an older daemon over before a writable attach alone
(`Handover.keepsSend`). -/
@[expose]
def Client.keepsSend {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.keepsSend }

/-- A wrong client: one that hands an older daemon over before a listing too
(`Handover.handsListing`). -/
@[expose]
def Client.handsListing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.handsListing }

/-- A wrong client: one that takes every daemon for one it reaches at this linger's wire level, so
that a listing never says it does not reach one and a command speaks this linger's wire to a daemon
of another level. -/
@[expose]
def Client.unreaching {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with reach := fun _ _ => .this }

/-- A wrong client: one that says nothing when it refuses a daemon for its wire level. -/
@[expose]
def Client.mute {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with refusal := fun _ _ => "" }

/-- A wrong client: one that never takes a session over (`Handover.strands`). -/
@[expose]
def Client.strands {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.strands }

/-- A wrong client: one that takes a session over before a listing too (`Handover.takesListing`).
-/
@[expose]
def Client.takesListing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.takesListing }

/-- A wrong client: one that takes a session over from a daemon that could hand it over
(`Handover.takesHanding`). -/
@[expose]
def Client.takesHanding {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with handover := Handover.takesHanding }

/-- A wrong client: one that runs an older daemon's image whatever the words
(`Handover.runsAnyWords`). -/
@[expose]
def Client.runsAnyWords {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with runsImage := Handover.runsAnyWords }

/-- A wrong client: one that runs a daemon's image that is its own binary
(`Handover.runsItself`). -/
@[expose]
def Client.runsItself {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with runsImage := Handover.runsItself }

/-- A wrong client: one that runs the image of a process it has not proved to be the session's
daemon (`Handover.runsUnverified`). -/
@[expose]
def Client.runsUnverified {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with runsImage := Handover.runsUnverified }

/-- A wrong client: one that runs an older daemon's image where it reads the environment's
directories otherwise (`Handover.runsMisread`). -/
@[expose]
def Client.runsMisread {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with runsImage := Handover.runsMisread }

/-- A wrong client: one that never runs a daemon's image (`Handover.runsNothing`). -/
@[expose]
def Client.runsNothing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with runsImage := Handover.runsNothing }

/-- A wrong client: one that takes a checkpoint that does not load, as `store` reads it, for no
checkpoint, and so starts a new session over it when it may. -/
@[expose]
def Client.damagedAsMissing {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    recover := fun create file =>
      match file with
      | .found bytes =>
        ((store.load bytes).map Recovery.resume).getD (if create then .fresh else .refuse .notFound)
      | file => K.recover create file }

/-- A wrong client: one that takes a checkpoint it could not read for no checkpoint, as one that
read every failure of a look as no file did, and so starts a new session over it when it may. -/
@[expose]
def Client.unreadAsMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    recover := fun create file =>
      match file with
      | .failed _ => K.recover create .missing
      | file => K.recover create file }

/-- A wrong client: one that says of every file of a name's it loads no session from that it is
damaged and that `linger kill` discards it, as linger said of every checkpoint that did not decode,
so that a person told to discard a checkpoint a newer linger wrote, or one a read could not read,
loses a session another linger or a later read would resume. -/
@[expose]
def Client.suggestsKill {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    unloaded := fun file name path _ =>
      s!"session '{name}': its {file.noun} {path} is damaged and does not decode, so it stays as \
        it is; linger kill {name} discards it" }

/-- A wrong client: one that says of bytes a newer linger wrote what it says of damaged ones, so
that a person is not told that the linger that wrote them reads them. -/
@[expose]
def Client.newerAsDamaged {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    unloaded := fun file name path read =>
      match read with
      | .found _ => K.unloaded file name path (.found ByteArray.empty)
      | read => K.unloaded file name path read }

/-- A wrong client: one whose capture shows a final screen before the checkpoint it read. -/
@[expose]
def Client.finalFirst {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    shows := fun saved final =>
      match final with
      | .missing => K.shows saved .missing
      | final => K.shows final .missing }

/-- A wrong client: one whose capture reads only a checkpoint, never a final screen. -/
@[expose]
def Client.checkpointOnly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with shows := fun saved _ => K.shows saved .missing }

/-- A wrong client: one whose capture takes a checkpoint it could not read for no checkpoint, as
one that read every failure of a look as no file did, and so shows the final screen, or that no
session holds the name, of a name whose checkpoint a later read would resume. -/
@[expose]
def Client.unreadAsNoCheckpoint {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    shows := fun saved final =>
      match saved with
      | .failed _ => K.shows .missing final
      | saved => K.shows saved final }

/-- A wrong client: one that says of a name a read of the names directory tells nothing of that no
session holds it, as one that took every entry it could not read for none did, so that a person
told so starts a new session under a name whose entry a crash left without its ID. -/
@[expose]
def Client.unresolvedAsMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unresolved := fun name _ _ => (.notFound, s!"no session '{name}'") }

/-- A wrong client: one that starts a new session over every name no live session holds, whatever
its checkpoint holds. -/
@[expose]
def Client.alwaysFresh {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with recover := fun _ _ => .fresh }

/-- A wrong client: one whose `send` answers done once it wrote its frames, whatever its daemon
answered, as `send` did before it asked for the `info` after them. -/
@[expose]
def Client.unconfirmed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with send := fun _ => .done }

/-- A wrong client: one whose `send` answers done once its daemon confirmed all it wrote, whatever
the daemon told it that it dropped, as `send` did before a daemon told it. -/
@[expose]
def Client.confirmsDrops {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun
      | .confirmed _ => .done
      | heard => K.send heard }

/-- A wrong client: one whose `send` answers that it could not find out when its daemon answered
nothing in time, so that nothing was sent, as one that wrote before it heard the daemon's wire level
would have to. -/
@[expose]
def Client.unsentUnknown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun
      | .unanswered => .unknown
      | heard => K.send heard }

/-- A wrong client: one whose `send` says nothing of what it heard, neither the bytes its daemon
dropped nor why it sent nothing, or not all. -/
@[expose]
def Client.untold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with sendSays := fun _ _ _ => [] }

/-- A wrong client: one that answers that no session holds the name of a session whose daemon took
none of its connections, its queue full, as one that took a full queue for a socket no daemon
listens on would, though that daemon lives and its session runs. The headline that what linger says
is what happened rejects it. -/
@[expose]
def Client.unconnectedMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unconnected := .missing }

/-- A wrong client: one that says nothing of a daemon that took none of its connections, so that a
command answers late with no word of why. The headline that what linger says is what happened
rejects it. -/
@[expose]
def Client.unconnectedUntold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unconnectedSays := fun _ => "" }

/-- A wrong client: one that says nothing of the bytes typed for a session that an attach left
holding and its daemon did not take, so that a person who leaves a daemon that reads nothing is
not told that what they typed was not sent. The headline that what linger says is what happened
rejects it. -/
@[expose]
def Client.unsentUntold {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unsentSays := fun _ _ => "" }

/-- A wrong client: one that tells of the bytes an attach left holding as none, whatever their
number. The headline that what linger says is what happened rejects it. -/
@[expose]
def Client.unsentUncounted {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with unsentSays := fun name _ => Attach.says name 0 }

/-- A wrong client: `K`, but `ls --summary` waits a quarter of a second for the daemons it asks,
as it did, and counts nothing of one a loaded host made later. The headline that no verdict rests
on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.summarizesBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with summaryMs := 250 }

/-- A wrong client: `K`, but `start` and `resume` wait a second for their daemon's report. The
headline that no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.startsBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with startWaitMs := 1000 }

/-- A wrong client: `K`, but an attach waits at most a second for the socket or the report of a
daemon it spawned. The headline that no verdict rests on a wait shorter than the hang bound rejects
it. -/
@[expose]
def Client.listensBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with socketWaitCapMs := 1000 }

/-- A wrong client: `K`, but a command that hands its daemon over waits a second for the daemon's
answer. The headline that no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.upgradesBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with upgradeWaitMs := 1000 }

/-- A wrong client: `K`, but a command looks for a second at a name another process holds, as an
offline reader holds it while it reads, before it answers that the name is held. The headline that
no verdict rests on a wait shorter than the hang bound rejects it. -/
@[expose]
def Client.looksBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := 1000 }

/-- A wrong client: `K`, but `ls --summary` waits an hour for the daemons it asks, so that a
summary that asks a hung daemon prints an hour later. The headline that each wait is the one linger
states rejects it. -/
@[expose]
def Client.summarizesForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with summaryMs := 3600000 }

/-- A wrong client: `K`, but `start` and `resume` wait an hour for their daemon's report, so that
one whose daemon hung before it took the request says so an hour later. The headline that each wait
is the one linger states rejects it. -/
@[expose]
def Client.startsForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with startWaitMs := 3600000 }

/-- A wrong client: `K`, but an attach waits up to an hour for the socket or the report of a daemon
it spawned, so that one whose daemon hung before it took the request says so an hour later. The
headline that each wait is the one linger states rejects it. -/
@[expose]
def Client.listensForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with socketWaitCapMs := 3600000 }

/-- A wrong client: `K`, but a command whose daemon took its request waits an hour more for that
daemon to say whether the program started, so that one whose daemon hung past its commit point, as
one a signal stopped does, says so an hour later. The headline that each wait is the one linger
states rejects it. -/
@[expose]
def Client.waitsOnTakerForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with takenWaitMs := 3600000 }

/-- A wrong client: `K`, but a command that hands its daemon over waits an hour for the daemon's
answer, so that a command whose daemon hung in the upgrade says so an hour later. The headline that
each wait is the one linger states rejects it. -/
@[expose]
def Client.upgradesForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with upgradeWaitMs := 3600000 }

/-- A wrong client: `K`, but a command looks for an hour at a name another process holds, so that
one whose daemon hung as its session ended says so an hour later. The headline that each wait is
the one linger states rejects it. -/
@[expose]
def Client.looksForAnHour {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := 3600000 }

/-- A wrong client: `K`, but it looks at a name held while its session ends for as long as the stop
sequence's waits alone, which a program that outlasts each of them takes whole, so that it gives up
on a daemon as that daemon begins to answer. The headline that what a clock decides of a daemon's
disk fits every client's patience rejects it. -/
@[expose]
def Client.holdsForTheStop {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := (Session.Stop.ending.map (·.wait)).sum }

/-- A wrong client: `K`, but a command whose daemon took its request waits a second more for that
daemon to say whether the program started, less than a loaded host takes to start one. The headline
that what a clock decides of a daemon's disk fits every client's patience rejects it. -/
@[expose]
def Client.waitsOnTakerBriefly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with takenWaitMs := 1000 }

/-- A wrong client: one whose `kill` takes the daemon it asked, saying that its session ended, for
one whose session runs (`Kill.Heard.asked`), so that a kill of a session that holds its name for its
last writes answers that the session did not end, where linger's answers that it is done; it
otherwise decides as `K`'s does. The headline that what linger says of an ending is what happened
rejects it. -/
@[expose]
def Client.killsUnended {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kill := fun taken now heard => K.kill taken now (if heard = .ended then .asked else heard) }

/-- A wrong client: one whose `send` answers a daemon that says its session ended as one that cut
what it sent, a refusal, where linger's answers that no session has the name, as it does when no
daemon answers; it otherwise answers as `K`'s does. The headline that what linger says of an ending
is what happened rejects it. -/
@[expose]
def Client.sendsEndedAsCut {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun
      | .ended => K.send (.cut 0 "its session ended")
      | heard => K.send heard }

/-- A wrong client: one whose `send` answers a daemon that says its session ended as one that
confirmed all it was sent, where linger's answers that no session has the name, as it does when no
daemon answers; it otherwise answers as `K`'s does. The headline that what linger says of an ending
is what happened rejects it. -/
@[expose]
def Client.sendsEndedAsDone {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    send := fun
      | .ended => K.send (.confirmed 0)
      | heard => K.send heard }

/-- A wrong client: one whose `send` says of a daemon that says its session ended what it says of
one that confirmed all it was sent, nothing, where linger's says that no session has the name; it
otherwise says what `K`'s does. The headline that what linger says of an ending is what happened
rejects it. -/
@[expose]
def Client.saysEndedAsSent {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    sendSays := fun name total heard =>
      match heard with
      | .ended => K.sendSays name total (.confirmed 0)
      | heard => K.sendSays name total heard }

/-- A wrong client: one whose `ls NAME` lists a session whose program ended and of which no
checkpoint is kept by its name and how its program ended alone, with no status, which reads
`(busy)`, as linger's did, and otherwise does as `K`'s does. The headline that `ls NAME` shows each
local name as the listing of every session does rejects it. -/
@[expose]
def Client.bareEndings {V : Type} (K : Client.Policy V)
    (outcomeFields : Session.Outcome → List (String × String)) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.program outcome)) => .lists (("name", name) :: outcomeFields outcome)
      | heard => K.named name heard }

/-- A wrong client: one whose `ls NAME` finds no session of a session whose program ended and of
which no checkpoint is kept, as if only the listing of every session told how sessions end, so that
neither `ls --porcelain` nor `sessions/list` tells how a killed session ended, and otherwise does
as `K`'s does. The headline that `ls NAME` shows each local name as the listing of every session
does rejects it. -/
@[expose]
def Client.unlistedEndings {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.program _)) => .answer .missing
      | heard => K.named name heard }

/-- A wrong client: one whose `ls NAME` lists a session whose program ended and of which no
checkpoint is kept as the listing of every session, of the listings `L` and the statuses `S`, lists
a saved one whose ending nobody saw, given the fields a program's ending gives (`outcomeFields`):
saved, with news, though nothing is saved and no session is left to look at; it otherwise does as
`K`'s does. The headline that `ls NAME` shows each local name as the listing of every session does
rejects it. -/
@[expose]
def Client.unseenEndings {V : Type} (K : Client.Policy V) (L : Display.Listings)
    (S : Display.Statuses) (outcomeFields : Session.Outcome → List (String × String)) :
    Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.program outcome)) =>
        .lists
          (L.rowFields name
            (("state", "resumable") ::
              ("status", S.name (L.rowStatus (.ended outcome.status.toNat)).state) ::
              ("attention",
                S.attentionName (L.rowStatus (.ended outcome.status.toNat)).attention) ::
              outcomeFields outcome))
      | heard => K.named name heard }

/-- A wrong client: one whose `ls NAME` lists a name whose end record says that a signal to its
daemon saved a session whose checkpoint is gone, as a kill leaves one, by the signal that saved
it, though nothing is saved and `resume` finds no session; it otherwise does as `K`'s does. The
headline that `ls NAME` shows each local name as the listing of every session does rejects it. -/
@[expose]
def Client.listsDiscarded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some (.saved signal)) =>
        .lists [("name", name), ("saved", toString signal.toNat)]
      | heard => K.named name heard }

/-- A wrong client: one whose `ls NAME` lists a name whose end record says that a kill discarded
what it kept by its name, though no session has it and `wait` finds none; it otherwise does as
`K`'s does. The headline that `ls NAME` shows each local name as the listing of every session does
rejects it. -/
@[expose]
def Client.listsDismissed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .recorded (some .dismissed) => .lists [("name", name)]
      | heard => K.named name heard }

/-- A wrong client: one whose `ls NAME` finds no session of a name another process held throughout,
as a daemon holds it while its session starts or ends, though a session may have it; it otherwise
does as `K`'s does. The headline that `ls NAME` shows each local name as the listing of every
session does rejects it. -/
@[expose]
def Client.heldMissing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .held => .answer .missing
      | heard => K.named name heard }

/-- A wrong client: one whose `ls NAME` lists a name the listing of every session lists without its
attention, so that the two listings disagree on it; it otherwise does as `K`'s does. The headline
that `ls NAME` shows each local name as the listing of every session does rejects it. -/
@[expose]
def Client.editsListed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    named := fun name heard =>
      match heard with
      | .listed row => .lists (row.filter (·.1 != "attention"))
      | heard => K.named name heard }

/-- A wrong client: one that reads a name whose end record says that a signal to its daemon saved
a session whose checkpoint is gone, as a kill of an older linger left it, as that save, so that
`wait` says that `resume` runs it again where `resume` finds no session; it otherwise reads as
`K`'s does. The headline that every command reads what a name keeps alike rejects it. -/
@[expose]
def Client.savedOutlivesSave {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kept := fun record checkpoint final pane =>
      match record.bind Session.Record.decode with
      | some (.saved signal) => .save (some signal)
      | _ => K.kept record checkpoint final pane }

/-- A wrong client: one that reads the checkpoint of a session whose program ended unseen as a save
whose daemon died, so that a kill discards how the program ended with its screen, and `wait` no
longer tells it; it otherwise reads as `K`'s does. The headline that every command reads what a
name keeps alike rejects it. -/
@[expose]
def Client.unseenAsSave {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    kept := fun record checkpoint final pane =>
      match K.kept record checkpoint final pane with
      | .unseen _ => .save none
      | kept => kept }

/-- A wrong client: one that reads a name by its checkpoint and its end record alone, never its
final screen, so that a kill takes the screen `capture` shows for how a program ended alone, and
leaves both behind it; it otherwise reads as `K`'s does. The headline that every command reads what
a name keeps alike rejects it. -/
@[expose]
def Client.finalUnread {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with kept := fun record checkpoint _ pane => K.kept record checkpoint false pane }

/-- A wrong client: one whose `kill` of a save discards its checkpoint and leaves its end record,
as linger's did, so that the record still says that a signal saved a session nothing keeps; it
otherwise discards as `K`'s does. The headline that every command reads what a name keeps alike
rejects it. -/
@[expose]
def Client.keepsSaveRecord {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .save _ => .screen
      | kept => K.discard kept }

/-- A wrong client: one whose `kill` of the checkpoint of a session whose program ended unseen
discards how the program ended with it, leaving `dismissed`, so that `wait` and `ls NAME` no longer
tell it; it otherwise discards as `K`'s does. The headline that every command reads what a name
keeps alike rejects it. -/
@[expose]
def Client.dismissesUnseen {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .unseen _ => .save
      | kept => K.discard kept }

/-- A wrong client: one whose `kill` of a final screen discards how the program ended with it,
leaving `dismissed`, so that `wait` and `ls NAME` no longer tell it; it otherwise discards as `K`'s
does. The headline that every command reads what a name keeps alike rejects it. -/
@[expose]
def Client.dismissesScreen {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .screen _ => .save
      | kept => K.discard kept }

/-- A wrong client: one whose `kill` finds no session of a name that keeps only how its program
ended, as linger's did, though `ls NAME` lists the name's row; it otherwise discards as `K`'s
does. The headline that every command reads what a name keeps alike rejects it. -/
@[expose]
def Client.keepsEnding {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .ending _ => .nothing
      | kept => K.discard kept }

/-- A wrong client: one whose `kill` finds no session of a name whose pane the latest tmux-resurrect
save has, which `ls` lists and `resume` runs, so that no kill hides it; it otherwise discards as
`K`'s does. The headline that every command reads what a name keeps alike rejects it. -/
@[expose]
def Client.keepsPane {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .pane => .nothing
      | kept => K.discard kept }

/-- A wrong client: one whose `kill` of a name that keeps nothing leaves `dismissed` and answers
`done`, as if it had discarded how a program ended; it otherwise discards as `K`'s does. The
headline that every command reads what a name keeps alike rejects it. -/
@[expose]
def Client.dismissesNothing {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    discard := fun kept =>
      match kept with
      | .nothing _ => .ending
      | kept => K.discard kept }

/-- A wrong client: one whose `wait` looks again at a name a kill discarded, as if a session might
yet end there, so that it waits for ever where linger's answers that no session has the name; it
otherwise decides as `K`'s does. The headline that every command reads what a name keeps alike
rejects it. -/
@[expose]
def Client.waitsOnDismissed {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    wait := fun deadline heldSince now heard =>
      match heard with
      | .recorded (some .dismissed) => .again none
      | heard => K.wait deadline heldSince now heard }

end Linger.App

namespace Linger.App

/-- A wrong command line: one that sends every command line to the session CLI, `attach` alone
too, so that no command line opens the selector. -/
@[expose]
def Cli.noSelector (C : Cli) : Cli := { C with route := fun args => .session args }

/-- A wrong command line: one on which `detach` takes `kill`'s transition
(`Api.Request.crossed`). -/
@[expose]
def Cli.crossed (C : Cli) : Cli := { C with plan := Api.Request.crossed }

/-- A wrong command line: one that answers that its time ran out, whatever a command found. -/
@[expose]
def Cli.timesOut (C : Cli) : Cli := { C with answer := fun _ => .timedOut }

/-- A wrong command line: one that writes what a command says bare, with no `linger: ` and no
line of its own. -/
@[expose]
def Cli.bare (C : Cli) : Cli := { C with render := fun said => said.text ++ "\n" }

/-- A wrong command line: one that writes what a command says as it is, so that a bidirectional
control or an escape a typed name holds reaches the terminal. -/
@[expose]
def Cli.raw (C : Cli) : Cli :=
  { C with
    render := fun said => (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text ++ "\n" }

/-- A wrong command line: one whose words name the commands of `Commands.aliased`, a command's
spellings each its own row. -/
@[expose]
def Cli.aliased (C : Cli) : Cli :=
  { C with lookup := fun word => Commands.aliased.find? fun command => command.word == word }

/-- A wrong command line: one whose version line, for linger's version `versionNumber`, writes its
build by hand, 241. -/
@[expose]
def Cli.hardcoded (C : Cli) (versionNumber : String) : Cli :=
  { C with
    versionLine :=
      "linger " ++ versionNumber ++ " build " ++ toString (241 : Nat) ++ " serve " ++
        Serve.protocolVersion }

/-- A wrong command line: one that reads a line whose words no command parses as an attach of the
session its first word names, as a command line that took a bare name for `attach` would, so that
a word that names no command still runs one. -/
@[expose]
def Cli.attachByName (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      (C.parse argv).orElse fun _ => some (.attach false (argv.headD "") (argv.drop 1)) }

/-- A wrong command line: one whose table, and its help with it, leaves out its last command, which
its words still name. -/
@[expose]
def Cli.hidden (C : Cli) : Cli :=
  { C with
    table := C.table.dropLast, helpLines := C.table.dropLast.map C.helpLine }

/-- A wrong command line: one whose help leaves out its last command's line, as a help written by
hand before that command was added would. -/
@[expose]
def Cli.staleHelp (C : Cli) : Cli := { C with helpLines := C.helpLines.dropLast }

/-- A wrong command line: one whose words name each command with no arguments, whatever arguments
its table gives it. -/
@[expose]
def Cli.argless (C : Cli) : Cli :=
  { C with
    lookup := fun word =>
      (C.lookup word).map fun command =>
        { command with
          options := [], operands := "" } }

/-- A wrong command line: one whose help indents each command's line by two spaces, so that the line
does not begin with the command's word. -/
@[expose]
def Cli.indented (C : Cli) : Cli :=
  { C with
    helpLine := fun command => "  " ++ C.helpLine command
    helpLines := C.helpLines.map ("  " ++ ·) }

/-- A wrong command line: one whose help gives each command its word and a space alone, with no
arguments and no summary, a line that still begins with the word. -/
@[expose]
def Cli.bareHelp (C : Cli) : Cli :=
  { C with
    helpLine := fun command => command.word ++ " "
    helpLines := C.table.map fun command => command.word ++ " " }

/-- A wrong command line: one whose rows give each command no arguments and no summary
(`Commands.Command.wordOnly`), which its words name and its help lists, each line as linger lays
it out. -/
@[expose]
def Cli.summaryless (C : Cli) : Cli :=
  { C with
    table := C.table.map Commands.Command.wordOnly
    lookup := fun word => (C.lookup word).map Commands.Command.wordOnly
    helpLines := (C.table.map Commands.Command.wordOnly).map C.helpLine }

/-- A wrong command line: one whose usage errors quote each command's word alone, without the
arguments its row gives. -/
@[expose]
def Cli.bareUsage (C : Cli) : Cli :=
  { C with usageLine := fun command => "usage: linger " ++ command.word }

/-- A wrong command line: one that never says why a command's words make no request, so that a
read-only attach given a command is told only its usage line. -/
@[expose]
def Cli.uncomplaining (C : Cli) : Cli := { C with complaint := fun _ _ => none }

/-- A wrong command line: one that refuses every command line of one word, as no call of `serve`'s
is, so that `linger ls` and `linger serve` are usage errors, while every line a call is parses as it
would. -/
@[expose]
def Cli.refusesOneWord (C : Cli) : Cli :=
  { C with parse := fun argv => if argv.length ≤ 1 then none else C.parse argv }

/-- A wrong command line: one that also reads `kill` of a name that starts with `-` with no `--`
before it, as linger did before every command took `--`, so that `kill -x` names a session where
it reads as an option. -/
@[expose]
def Cli.dashless (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      (C.parse argv).orElse fun _ =>
        match argv with
        | ["kill", target] => some (.kill target)
        | _ => none }

/-- A wrong command line: one that also reads a size as `String.toNat?` reads it, as linger did, so
that `resize x 080 24` and `resize x 80 24` spell one request. -/
@[expose]
def Cli.padded (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      (C.parse argv).orElse fun _ =>
        match argv with
        | ["resize", target, cols, rows] =>
          match cols.toNat?, rows.toNat? with
          | some cols, some rows =>
            if Terminal.Vt.clampDim cols = cols ∧ Terminal.Vt.clampDim rows = rows then
              some (.resize target cols rows)
            else none
          | _, _ => none
        | _ => none }

/-- A wrong command line: one that refuses `--` before a first operand that does not start with
`-`, as linger's `kill`, `resume` and `wait` did, so that a line ended as POSIX lets every command
line end its options makes no request. -/
@[expose]
def Cli.unended (C : Cli) : Cli :=
  { C with
    parse := fun argv =>
      if argv.getD 1 "" = "--" ∧ (argv.getD 2 "").startsWith "-" = false then none
      else C.parse argv }

/-- A wrong command line: one that also reads a line whose words repeat as the line with each word
once, as linger's `ls` read an option given twice, so that `ls --porcelain --porcelain` lists as
`ls --porcelain` does. -/
@[expose]
def Cli.repeats (C : Cli) : Cli :=
  { C with parse := fun argv => (C.parse argv).orElse fun _ => C.parse argv.eraseDups }

/-- A wrong command line: one on which `capture --history` takes `capture`'s transition, reading the
screen, so that two command lines do one thing. -/
@[expose]
def Cli.historyIgnored (C : Cli) : Cli :=
  { C with
    plan := fun request =>
      match request with
      | .capture _ target => C.plan (.capture false target)
      | request => C.plan request }

/-- A wrong command line: one on which `serve-table` takes an attach's transition with no command,
as linger's did, so that a pane's attach and a terminal's are one transition. -/
@[expose]
def Cli.tableAsAttach (C : Cli) : Cli :=
  { C with
    plan := fun request =>
      match request with
      | .serveTable readOnly target => C.plan (.attach readOnly target [])
      | request => C.plan request }

/-- A wrong command line: one whose table gives `kill` an option no line of it gives, `--force`,
which help would show and nothing reads. -/
@[expose]
def Cli.deadOption (C : Cli) : Cli :=
  { C with
    table :=
      C.table.map fun command =>
        if command.op = .kill then { command with options := command.options ++ ["--force"] }
        else command }

/-- A wrong command line: one whose table leaves `--resurrect` out of `ls`'s options, which its
lines still give, so that help does not show it. -/
@[expose]
def Cli.undocumented (C : Cli) : Cli :=
  { C with
    table :=
      C.table.map fun command =>
        if command.op = .list then { command with options := command.options.erase "--resurrect" }
        else command }

/-- A wrong command line: one that reads `--help` as a usage error, which writes on standard error
and answers usage. -/
@[expose]
def Cli.helpAsUsage (C : Cli) : Cli :=
  { C with top := fun args => if args = ["--help"] then .usage none else C.top args }

/-- A wrong command line: one that answers a line that makes no request with help, as a command
line that printed its help for any mistake would, so that a usage error writes on standard output
and answers done. -/
@[expose]
def Cli.unparsedHelp (C : Cli) : Cli :=
  { C with
    top := fun args =>
      match C.top args with
      | .usage _ => .help
      | top => top }

/-- A wrong command line: one whose help stops after the line that says which marks titles and
`ls --summary` count, and so leaves out the exit statuses every command shares and the status of
each of linger's own answers, as a help written before linger listed them would. -/
@[expose]
def Cli.exitsDropped (C : Cli) : Cli :=
  { C with helpFooter := C.helpFooter.take (C.helpFooter.length - (Os.Answer.listed.length + 3)) }

/-- A wrong command line: one whose help says titles and `ls --summary` count `?` too, the icon of a
session that gave no answer, after the marks they count: the line that says which marks they count,
the one before the exit statuses' blank line, their two lines and a line for each of linger's own
answers, names it last. -/
@[expose]
def Cli.glyphAdded (C : Cli) : Cli :=
  { C with
    helpFooter :=
      C.helpFooter.modify (C.helpFooter.length - (Os.Answer.listed.length + 4)) (· ++ " ?") }

/-- A wrong command line: one whose build is the one after this binary's. -/
@[expose]
def Cli.offBuild (C : Cli) : Cli := { C with build := C.build + 1 }

/-- A wrong command line: one that answers `done`, whatever a command found
(`Serve.doneAnyway`). -/
@[expose]
def Cli.doneAnyway (C : Cli) : Cli := { C with answer := Serve.doneAnyway }

/-- A wrong command line: one whose record's description is the user's too, through `rename`, and
says what the user calls the session, as the name does, so that `rename` writes two fields. -/
@[expose]
def Cli.namedTwice (C : Cli) : Cli :=
  { C with
    fields :=
      C.fields.map fun f =>
        if f.key = "description" then
          { f with
            owner := .user .rename, role := "what the user calls the session" }
        else f }

/-- A wrong command line: one whose record's fields leave out `status`, what the session is, a
key a human row reads. -/
@[expose]
def Cli.unlisted (C : Cli) : Cli := { C with fields := C.fields.filter (·.key != "status") }

/-- A wrong command line: one whose record gives `clients`, who watches the session, to the user,
through `detach`, which ends every attachment but writes no field of the record: linger reports
who watches from what it sees. -/
@[expose]
def Cli.detachOwnsClients (C : Cli) : Cli :=
  { C with
    fields :=
      C.fields.map fun f => if f.key = "clients" then { f with owner := .user .detach } else f }

/-- A wrong command line: one whose record lists `pid`, the program's process, twice. -/
@[expose]
def Cli.listedTwice (C : Cli) : Cli :=
  { C with fields := C.fields ++ C.fields.filter (·.key == "pid") }

/-- A wrong command line: one whose record marks `pid`, which no human row prints, a human
field. -/
@[expose]
def Cli.humanPid (C : Cli) : Cli :=
  { C with fields := C.fields.map fun f => if f.key = "pid" then { f with kind := .human } else f }

/-- A wrong command line: one whose record marks `status`, which a human row prints, a machine
field. -/
@[expose]
def Cli.machineStatus (C : Cli) : Cli :=
  { C with
    fields := C.fields.map fun f => if f.key = "status" then { f with kind := .machine } else f }

/-- A wrong command line: one whose record gives every field to linger, with no role, under
linger's keys and kinds, so that the program owns no field and the user none. -/
@[expose]
def Cli.noOwners (C : Cli) : Cli :=
  { C with
    fields :=
      C.fields.map fun f =>
        { f with
          owner := .linger, role := "" } }

/-- A wrong command line: one whose every answer exits 0. -/
@[expose]
def Cli.zero (C : Cli) : Cli := { C with code := fun _ => 0 }

/-- A wrong command line: one whose answers' codes are those linger gave before a status said
which signal it stood for (`Os.Answer.lumped`). -/
@[expose]
def Cli.lumped (C : Cli) : Cli := { C with code := Os.Answer.lumped }

/-- A wrong command line: one whose command of several requests answers its first request's
finding, and so, folding from done, exits 0 whatever its later requests found. -/
@[expose]
def Cli.firstFound (C : Cli) : Cli := { C with worse := fun a _ => a }

/-- A wrong command line: one whose command of several requests answers its last request's
finding, whatever an earlier one found. -/
@[expose]
def Cli.lastFound (C : Cli) : Cli := { C with worse := fun _ b => b }

/-- A wrong command line: one that reads every status back as a program's, linger's own answers'
too, whose code is still the status. -/
@[expose]
def Cli.programStatuses (C : Cli) : Cli := { C with ofCode := .program }

/-- A wrong command line: one that reads a status of 129 to 255 back as the signal whose status it
is, which `main` would raise, where a program that signal ended gave the status. -/
@[expose]
def Cli.signalStatuses (C : Cli) : Cli :=
  { C with
    ofCode := fun status =>
      if 128 < status ∧ status < 256 then .stopped (status - 128).toUInt8
      else Os.Answer.ofCode status }

/-- A wrong command line: one that answers an error no command catches `notDone`, the 1 of a
command that refused or failed and said why, where linger itself failed. -/
@[expose]
def Cli.uncaughtRefused (C : Cli) : Cli := { C with uncaught := .notDone }

/-- A wrong command line: one that answers a command, an attach or a call of `serve` for which no
thread can start `refused`, the 1 of a command that refused or failed and said why, where linger
itself failed. -/
@[expose]
def Cli.threadRefused (C : Cli) : Cli := { C with noThread := .refused }

/-- A wrong command line: one that answers a command, an attach or a call of `serve` for which no
thread can start `late`, the 124 of a wait that ran out, where nothing waited and linger itself
failed. -/
@[expose]
def Cli.threadLate (C : Cli) : Cli := { C with noThread := .late }

end Linger.App
