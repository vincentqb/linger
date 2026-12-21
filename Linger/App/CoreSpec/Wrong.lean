module

public import Linger.App.CoreSpec
public import Linger.App.CoreSpec.JsonRpc
public import Linger.Os.CoreSpec.Wrong

public section

/-! # The command line's wrong parts

The wrong parts the kills put in place of linger's: `serve`'s connections, JSON, screeners, remote
clients and serve-table 1 peers, the command line, its command table and its route, `kill`'s
rule, the handover's plans and the client's policies, each with what it gets wrong, and the parts
they are built from, over `Linger.App.CoreSpec`, which imports what the command line is stated in,
`Linger.App.CoreSpec.Commands`, and what `serve` shows of a terminal, `Linger.App.CoreSpec.Screen`.
`Challenge.lean` imports this module for its kills. Bodies are exposed: each definition here is
its own specification. -/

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

/-- A wrong client: one whose attach resumes a saved session, or shows it when read-only, whatever
its end record says, so that an ended session's record is never told or discarded. -/
@[expose]
def Client.alwaysResumes {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with visit := fun readOnly _ => if readOnly then [.show] else [.resume] }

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
stopped its daemon, which saved the session, as one whose program that signal killed: it tells
that ending and discards the session, which a resume would run again. The headline that what
linger says of an ending is what happened rejects it. -/
@[expose]
def Client.savedAsKilled {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match store.readRecord record with
      | some (.saved signal) => [.show, .tell (.signaled signal), .discard]
      | _ => K.visit readOnly record }

/-- A wrong client: one whose attach reads a name's end record as `wait` reads it
(`store.readRecord`): it tells and discards a session whose record reads as its program's end, as
linger's store reads the record of a session whose daemon died while its program ran, which a
resume would run again from its last save. The headline that what linger says of an ending is
what happened rejects it. -/
@[expose]
def Client.visitsAsWaits {V : Type} (K : Client.Policy V) (store : Session.Checkpoint.Store V) :
    Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match store.readRecord record with
      | some (.program outcome) => [.show, .tell outcome, .discard]
      | _ => if readOnly then [.show] else [.resume] }

/-- A wrong client: one whose attach takes a saved session whose name has no end record for one
that ended in a way linger did not see: it tells that ending and discards the session, which a
resume would run again. The headline that what linger says of an ending is what happened rejects
it. -/
@[expose]
def Client.missingEnded {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match record with
      | none => [.show, .tell .unknown, .discard]
      | some bytes => K.visit readOnly (some bytes) }

/-- A wrong client: one whose attach takes no step at a name whose end record holds bytes no
record has, as a damaged record's or a newer linger's, or a dismissal's record, and otherwise does
what `K`'s does, so that the attach returns at once, as if detached, where linger's resumes the
session. The headline that what linger says of an ending is what happened rejects it. -/
@[expose]
def Client.visitsKnown {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with
    visit := fun readOnly record =>
      match record.map Session.Record.decode with
      | some none | some (some .dismissed) => []
      | _ => K.visit readOnly record }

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
      ((file.bind store.load).map Recovery.resume).getD
        (if create then .fresh else .refuse .notFound) }

/-- A wrong client: one whose capture shows a final screen before the checkpoint it read. -/
@[expose]
def Client.finalFirst {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with shows := fun saved final => K.shows (final.or saved) none }

/-- A wrong client: one whose capture reads only a checkpoint, never a final screen. -/
@[expose]
def Client.checkpointOnly {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with shows := fun saved _ => K.shows saved none }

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
one whose first save waits on a FIFO does, says so an hour later. The headline that each wait is
the one linger states rejects it. -/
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

/-- A wrong client: `K`, but it looks at a name held while its session ends for as long as linger
did before its daemon waited for its disk, the drain and the stop sequence's waits, which a late
write at a fence outlasts. The headline that a fence's waits fit every client's patience rejects
it. -/
@[expose]
def Client.holdsForTheStop {V : Type} (K : Client.Policy V) : Client.Policy V :=
  { K with heldNameMs := Session.drainTimeoutMs + (Session.Stop.ending.map (·.wait)).sum }

/-- A wrong client: `K`, but a command whose daemon took its request waits a second more for that
daemon to say whether the program started, less than a late first save's fence. The headline that
a fence's waits fit every client's patience rejects it. -/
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

namespace Linger.App.Serve

/-- A wrong part: a log that keeps every entry, whatever its cap. -/
@[expose]
def Log.keepAll {α : Type} (_ : Nat) (log : Log α) (entry : α) : Log α :=
  { log with tail := log.tail ++ [entry] }

/-- A wrong part: a log that keeps its last entries, at most its cap, but counts none it dropped. -/
@[expose]
def Log.uncounted {α : Type} (cap : Nat) (log : Log α) (entry : α) : Log α :=
  { tail := (log.tail ++ [entry]).drop ((log.tail ++ [entry]).length - cap), dropped := 0 }

/-- A wrong part: an update that carries every line of the latest screen, changed or not, and its
cursor and title. -/
@[expose]
def Screen.everyLine (_ latest : Screen) : Screen.Update :=
  { lines := latest.lines.zipIdx.map fun (line, y) => (y, line), removed := [],
    cursor := some latest.cursor, title := some latest.title }

/-- A wrong part: an update that carries only the first line that changed. -/
@[expose]
def Screen.firstChange (told latest : Screen) : Screen.Update :=
  {
    lines :=
      ((latest.lines.zipIdx.filter fun (line, y) => told.lines[y]? != some line).map
            fun (line, y) => (y, line)).take
        1,
    removed := [], cursor := if told.cursor = latest.cursor then none else some latest.cursor,
    title := if told.title = latest.title then none else some latest.title }

/-- A wrong part: a second renderer of a terminal's screen, of the rows `rows` reads from it, which
writes each cell's character as it is, keeping trailing blanks, and draws no pens. -/
@[expose]
def Screen.untrimmed {V : Type} (rows : V → List Terminal.Vt.Row) (v : V) : Screen :=
  {
    lines :=
      (rows v).map fun row =>
        { text := row.toList.flatMap fun c => String.utf8EncodeChar c.base, spans := [] },
    cursor := { x := 0, y := 0, visible := true }, title := "" }

/-- A wrong part: a screen as `render` renders it, without its last line. -/
@[expose]
def Screen.bottomless {V : Type} (render : V → Screen) (v : V) : Screen :=
  { render v with lines := (render v).lines.dropLast }

/-- A wrong part: a screen as `render` renders it, its cursor's column and row counted from 1. -/
@[expose]
def Screen.oneBased {V : Type} (render : V → Screen) (v : V) : Screen :=
  { render v with
    cursor :=
      { (render v).cursor with
        x := (render v).cursor.x + 1, y := (render v).cursor.y + 1 } }

/-- A wrong part: a screen as `render` renders it, with no window title. -/
@[expose]
def Screen.untitled {V : Type} (render : V → Screen) (v : V) : Screen :=
  { render v with title := "" }

/-- A wrong part: a row's line as `line` gives it, its text ended with a line feed. -/
@[expose]
def Line.newlined (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with text := (line row).text ++ [0x0A] }

/-- A wrong part: a row's line as `line` gives it, its runs carried on over the blanks drawn with
the default pen that end the row, in one more run of the default pen. -/
@[expose]
def Line.trailingPens (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with
    spans :=
      (line row).spans ++
        if (row.toList.flatMap cellPens).length ≤ (Span.expand (line row).spans).length then []
        else [⟨(row.toList.flatMap cellPens).length - (Span.expand (line row).spans).length, {}⟩] }

/-- A wrong part: a row's line as `line` gives it, its runs led by one of no characters. -/
@[expose]
def Line.emptyRun (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with spans := ⟨0, {}⟩ :: (line row).spans }

/-- A wrong part: a row's line as `line` gives it, with a run of each character, never one run of
neighbours drawn with one pen. -/
@[expose]
def Line.unmerged (line : Terminal.Vt.Row → Line) (row : Terminal.Vt.Row) : Line :=
  { line row with spans := (line row).spans.flatMap fun s => List.replicate s.length ⟨1, s.pen⟩ }

/-- A wrong part: an update as `changes` gives it, which carries each line that changed twice. -/
@[expose]
def Screen.addedTwice (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update :=
  { changes told latest with lines := (changes told latest).lines ++ (changes told latest).lines }

/-- A wrong part: an update as `changes` gives it, which never names a line that went. -/
@[expose]
def Screen.neverRemoves (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update := { changes told latest with removed := [] }

/-- A wrong part: an update as `changes` gives it, which names each line that went twice. -/
@[expose]
def Screen.removedTwice (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update :=
  { changes told latest with
    removed := (changes told latest).removed ++ (changes told latest).removed }

/-- A wrong part: an update as `changes` gives it, which carries the cursor whether or not it
moved. -/
@[expose]
def Screen.alwaysCursor (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update := { changes told latest with cursor := some latest.cursor }

/-- A wrong part: an update as `changes` gives it, which carries the title whether or not it
changed. -/
@[expose]
def Screen.alwaysTitle (changes : Screen → Screen → Screen.Update) (told latest : Screen) :
    Screen.Update := { changes told latest with title := some latest.title }

namespace Table

/-- A wrong part: a frame that carries every row of the latest grid, changed or not. -/
@[expose]
def everyRow (version : Nat) (_ : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed := latest.lines.zipIdx.map fun (line, i) => (i, line), cursor := latest.cursor,
    title := latest.title }

/-- A wrong part: a frame that carries only the first row that changed. -/
@[expose]
def firstRow (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      ((latest.lines.zipIdx.filter fun (line, i) =>
                decide ((Grid.base told latest.rows latest.cols)[i]? ≠ some line)).map
            fun (line, i) => (i, line)).take
        1,
    cursor := latest.cursor, title := latest.title }

/-- A wrong part: a frame that carries the rows that differ from the grid's, as though a frame of
another size kept the grid's rows. -/
@[expose]
def keepsRows (version : Nat) (told : Option Grid) (latest : Grid) : Frame :=
  { version, rows := latest.rows, cols := latest.cols,
    changed :=
      (latest.lines.zipIdx.filter fun (line, i) =>
            decide (((told.map (·.lines)).getD [])[i]? ≠ some line)).map
        fun (line, i) => (i, line),
    cursor := latest.cursor, title := latest.title }

/-- A wrong part: runs of a row that drop each cell's marks. -/
@[expose]
def unmarked (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := if c.width = 0 then [] else [scalar c.base] }] }

/-- A wrong part: runs of a row that spell the right half of a wide character with the blank it
holds. -/
@[expose]
def spelledShadow (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c =>
    { pen := Pen.of c.pen,
      cells := [{ width := c.width, scalars := scalar c.base :: c.marks.map scalar }] }

/-- A wrong part: a terminal's grid as `grid` gives it, its rows and its columns swapped. -/
@[expose]
def transposed {V : Type} (grid : V → Grid) (v : V) : Grid :=
  { grid v with
    rows := (grid v).cols, cols := (grid v).rows }

/-- A wrong part: runs of a row that draw all its cells in one run, with the default pen. -/
@[expose]
def penless (row : Terminal.Vt.Row) : List Span :=
  [{ pen := Pen.of {}, cells := row.toList.map Cell.of }]

/-- A wrong part: runs of a row as `runs` draws them, led by one of no cells. -/
@[expose]
def emptySpan (runs : Terminal.Vt.Row → List Span) (row : Terminal.Vt.Row) : List Span :=
  { pen := Pen.of {}, cells := [] } :: runs row

/-- A wrong part: runs of a row, one of each cell, never one run of neighbours drawn with one
pen. -/
@[expose]
def cellRuns (row : Terminal.Vt.Row) : List Span :=
  row.toList.map fun c => { pen := Pen.of c.pen, cells := [Cell.of c] }

/-- The frame `f`, with each run of each row it carries as `g` makes it. -/
@[expose]
def Frame.mapSpans (g : Span → Span) (f : Frame) : Frame :=
  { f with changed := f.changed.map fun r => (r.1, r.2.map g) }

/-- A wrong part: a frame as `frames` gives it, of the size of the grid a pane holds, when it holds
one. -/
@[expose]
def heldSize (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with
    rows := (told.map (·.rows)).getD (frames version told latest).rows,
    cols := (told.map (·.cols)).getD (frames version told latest).cols }

/-- A wrong part: a frame as `frames` gives it, with one more column, for a cursor past the last. -/
@[expose]
def cursorRoom (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with cols := (frames version told latest).cols + 1 }

/-- A wrong part: a frame as `frames` gives it, which also blanks each row of the grid a pane holds
below the frame's last. -/
@[expose]
def clearsBelow (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with
    changed :=
      (frames version told latest).changed ++
        ((List.range ((told.map (·.rows)).getD 0)).drop (frames version told latest).rows).map
          fun i => (i, []) }

/-- A wrong part: a frame as `frames` gives it, each pen's attributes a bit up, bold as 2 and
strike as 64. -/
@[expose]
def shiftedBits (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  Frame.mapSpans (fun s => { s with pen := { s.pen with attrs := s.pen.attrs * 2 } })
    (frames version told latest)

/-- A wrong part: a frame as `frames` gives it, which writes a blank cell with no scalar. -/
@[expose]
def bareBlanks (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  Frame.mapSpans
    (fun s =>
      { s with
        cells := s.cells.map fun c => if c.scalars = [' '] then { c with scalars := [] } else c })
    (frames version told latest)

/-- A wrong part: a frame as `frames` gives it, numbered one less than asked. -/
@[expose]
def zeroBased (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame := { frames version told latest with version := version - 1 }

/-- A wrong part: a frame as `frames` gives it, with no window title. -/
@[expose]
def untitled (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame := { frames version told latest with title := "" }

/-- A wrong part: a frame as `frames` gives it, which carries each row it replaces twice. -/
@[expose]
def rowsTwice (frames : Nat → Option Grid → Grid → Frame) (version : Nat) (told : Option Grid)
    (latest : Grid) : Frame :=
  { frames version told latest with
    changed := (frames version told latest).changed ++ (frames version told latest).changed }

end Table

open ExactJSON (Value ToValue FromValue toValue write)

/-- A wrong part: a reader of calls that reads `session/detach` of a session by name as
`session/kill` of it, and any other call as `reader` reads it. -/
@[expose, instance_reducible]
def Method.crossed (reader : FromValue Method) : FromValue Method where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«session/detach» (some name) none) => .ok (.«session/kill» name)
    | read => read
  view := reader.view

/-- A wrong part: a call that is `session/detach` of a session by name taken as `session/kill` of
that session, and any other call as it is. -/
@[expose]
def Call.crossed : Call → Call
  | .detach params => .kill params
  | call => call

/-- A wrong JSON: one that takes a call that is `session/detach` of a session by name for
`session/kill` of that session (`Call.crossed`). -/
@[expose]
def Json.crossedCalls (J : Json) : Json :=
  { J with request? := fun call => J.request? call.crossed }

/-- A wrong JSON: one whose results say a request did what was asked, `done` with code 0, whatever
it found. -/
@[expose]
def Json.outside (J : Json) : Json :=
  { J with result := fun _ shows => Result.json { toShows := shows, answer := "done", code := 0 } }

/-- A wrong JSON: one whose reader of calls reads `session/detach` of a session by name as
`session/kill` of it (`Method.crossed`). -/
@[expose]
def Json.crossedMethods (J : Json) : Json := { J with reader := Method.crossed J.reader }

/-- A wrong JSON: one that reads a line only in its canonical spelling, nested at most
`Listing.depth` deep (`Value.readCanonical`). -/
@[expose]
def Json.strict (J : Json) : Json :=
  { J with
    readLine := fun bytes => ExactJSON.Value.readCanonical Linger.Display.Listing.depth bytes }

/-- A wrong JSON: one whose records hold a listing's rows as they are, each key and value as the
row holds it rather than as a listing shows it. The headlines that linger writes clean text and
that each listing shows exactly its records' fields reject it. -/
@[expose]
def Json.raw (J : Json) : Json :=
  { J with records := fun rows => rows.map Linger.Display.Listing.Record.ofRow }

/-- A wrong part: a reader of calls that reads a `session/attach` that leaves `readOnly` out as one
that sets it false, and views it so, with a member its text does not hold, and reads and views any
other call as `reader` does. -/
@[expose, instance_reducible]
def Method.defaulted (reader : FromValue Method) : FromValue Method where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«session/attach» command? name none) =>
      .ok (.«session/attach» command? name (some false))
    | read => read
  view value :=
    match reader.fromValue? value with
    | .ok (.«session/attach» command? name none) =>
      Method.json (.«session/attach» command? name (some false))
    | _ => reader.view value

/-- A wrong part: a reader of calls that reads every call as `reader` does but views a table of two
members or more that it refuses as the empty table, which keeps none of a call the table holds. -/
@[expose, instance_reducible]
def Method.blindToMany (reader : FromValue Method) : FromValue Method where
  fromValue? := reader.fromValue?
  view value :=
    match reader.fromValue? value, value with
    | .error _, .table members => if 2 ≤ members.size then .table #[] else reader.view value
    | _, _ => reader.view value

/-- A wrong JSON: one whose reader of calls reads a `session/attach` that leaves `readOnly` out as a
writable one, and views it so (`Method.defaulted`). -/
@[expose]
def Json.defaulted (J : Json) : Json := { J with reader := Method.defaulted J.reader }

/-- A wrong JSON: one whose reader of calls views a table of two members or more that it refuses as
the empty table (`Method.blindToMany`). -/
@[expose]
def Json.blindToMany (J : Json) : Json := { J with reader := Method.blindToMany J.reader }

/-- A wrong part: a reader of calls that reads a value as the call `reader` reads it only when the
value is that call's object (`Method.json`), and sees all of a value: an exact codec, which refuses
a call's object with any other member. -/
@[expose, instance_reducible]
def Method.exact (reader : FromValue Method) : FromValue Method where
  fromValue? w :=
    match reader.fromValue? w with
    | .ok a => if Method.json a = w then .ok a else .error "no call's object"
    | .error e => .error e
  view w := w

/-- A wrong part: a reader of calls that reads each value as `reader` does but sees nothing of a
call by position, an object of one member that holds an array, which it takes for a call of a
method `serve` does not answer, and of any other value what `reader` sees. -/
@[expose, instance_reducible]
def Method.blindToArrays (reader : FromValue Method) : FromValue Method where
  fromValue? := reader.fromValue?
  view
    | .table ⟨[(_, .array _)]⟩ => .table #[]
    | w => reader.view w

/-- A call's object as a wrong reader takes it: each member of its params that a call may leave
out, as `Method.params` lists them, left out when its value does not read, and any other value as
it is. -/
@[expose]
def Method.forgive : Value → Value
  | .table ⟨[(method, .table ⟨ms⟩)]⟩ =>
    .table
      ⟨[(method,
            .table
              ⟨ms.filter fun m =>
                  match ((Method.params.lookup method).getD []).find? (·.key == m.1) with
                  | some p => !(p.optional && (p.why m.2).isSome)
                  | none => true⟩)]⟩
  | w => w

/-- A wrong part: a reader of calls that reads and sees a call's object as `reader` does once it
left out each member a call may leave out whose value does not read (`Method.forgive`), and any
other value as `reader` does. -/
@[expose, instance_reducible]
def Method.forgiving (reader : FromValue Method) : FromValue Method where
  fromValue? w := reader.fromValue? (Method.forgive w)
  view w := reader.view (Method.forgive w)

/-- A wrong part: a reader of calls that reads and sees each value as `reader` does but refuses one
saying `why`, whatever `reader` says. -/
@[expose, instance_reducible]
def Method.saying (why : String) (reader : FromValue Method) : FromValue Method where
  fromValue? w := (reader.fromValue? w).mapError fun _ => why
  view := reader.view

/-- A wrong JSON: one whose reader of calls is an exact codec (`Method.exact`). -/
@[expose]
def Json.exactCalls (J : Json) : Json := { J with reader := Method.exact J.reader }

/-- A wrong JSON: one whose reader of calls sees nothing of a call by position
(`Method.blindToArrays`). -/
@[expose]
def Json.blindToArrays (J : Json) : Json := { J with reader := Method.blindToArrays J.reader }

/-- A wrong JSON: one whose reader of calls leaves out each member a call may leave out whose value
does not read (`Method.forgiving`). -/
@[expose]
def Json.forgiving (J : Json) : Json := { J with reader := Method.forgiving J.reader }

/-- A wrong JSON: one whose reader of calls refuses a call saying `why`, whatever it lacks
(`Method.saying`). -/
@[expose]
def Json.saying (why : String) (J : Json) : Json := { J with reader := Method.saying why J.reader }

/-- A wrong part's reading of lines, which holds the bytes of the line it is reading: the bytes
after the last newline of `bytes` after `held`, the bytes of a line they continue, and the lines
they end, in order, each read by `as` of its bytes, its newline aside. -/
@[expose]
def Received.cut (as : List UInt8 → Received) : List UInt8 → List UInt8 → List UInt8 × List Received
  | held, [] => (held, [])
  | held, b :: bytes =>
    if b = 10 then ((Received.cut as [] bytes).1, as held :: (Received.cut as [] bytes).2)
    else Received.cut as (held ++ [b]) bytes

/-- A wrong part's reading of lines that, once a line passed `lineCap`, `over`, reads every line
after it as overlong: whether a line passed `lineCap` and the bytes after the last newline of
`bytes` after `held`, the bytes of a line they continue, and the lines they end, in order. -/
@[expose]
def Received.cutStuck : Bool → List UInt8 → List UInt8 → (Bool × List UInt8) × List Received
  | over, held, [] => ((over, held), [])
  | over, held, b :: bytes =>
    if b = 10 then
      ((Received.cutStuck (over || decide (lineCap < held.length)) [] bytes).1,
        (if over || decide (lineCap < held.length) then .overlong else .text held) ::
          (Received.cutStuck (over || decide (lineCap < held.length)) [] bytes).2)
    else Received.cutStuck over (held ++ [b]) bytes

/-- A wrong JSON: one that reads no line of its input, holding nothing. -/
@[expose]
def Json.unlined (J : Json) : Json :=
  { J with
    L := Unit, start := Unit.unit, feed := fun _ _ => (Unit.unit, []) }

/-- A wrong JSON: one that takes the end of each chunk of its input for a line's end. -/
@[expose]
def Json.hasty (J : Json) : Json :=
  { J with
    L := List UInt8, start := [],
    feed := fun held bytes => ([], (Received.cut Received.ofLine held (bytes ++ [10])).2) }

/-- A wrong JSON: one that forgets, at each chunk of its input, the line it was reading. -/
@[expose]
def Json.forgetful (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := fun _ bytes => Received.cut Received.ofLine [] bytes }

/-- A wrong JSON: one whose lines keep their newline. -/
@[expose]
def Json.withNewline (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := Received.cut fun line => Received.ofLine (line ++ [10]) }

/-- A wrong JSON: one that reads a line of any length as its bytes. -/
@[expose]
def Json.uncapped (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := Received.cut .text }

/-- A wrong JSON: one that reads a line of `lineCap` bytes, the longest it takes, as overlong. -/
@[expose]
def Json.capShort (J : Json) : Json :=
  { J with
    L := List UInt8, start := [],
    feed := Received.cut fun line => if line.length < lineCap then .text line else .overlong }

/-- A wrong JSON: one that, once a line passed `lineCap`, reads every line after it as overlong. -/
@[expose]
def Json.stuckOver (J : Json) : Json :=
  { J with
    L := Bool × List UInt8, start := (false, []),
    feed := fun held bytes => Received.cutStuck held.1 held.2 bytes }

/-- A wrong JSON: one that reads the lines `serve` reads but holds every byte of the line it is
reading, however long, where `serve` holds of a longer line than `lineCap` no more than tells it is
longer. -/
@[expose]
def Json.hoarding (J : Json) : Json :=
  { J with
    L := List UInt8, start := [], feed := Received.cut Received.ofLine }

/-- A wrong JSON: one that refuses a call it does not perform with no reason. -/
@[expose]
def Json.whyless (J : Json) : Json :=
  { J with
    request? := fun call =>
      match J.request? call with
      | .error _ => .error ""
      | read => read }

/-- A wrong part: a connection that answers every request object at once with an empty result,
whatever its handshake says, and otherwise steps as `step` does. -/
@[expose]
def eager {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, _, _) => (s, [.respond (ExactJSON.RPC.response id (.ok .null))])
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that performs every request as the command line, `cli`, whatever
name its client gave, and otherwise steps as `step` does. -/
@[expose]
def asCli {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.map fun
      | .perform asker method request input _ => .perform asker method request input "cli"
      | e => e)

/-- A wrong part: a connection that performs a line's requests as the command line, `cli`, as
`asCli` does, and otherwise steps as `step` does. -/
@[expose]
def linesAsCli {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received read => asCli step s (.received read)
  | ev => step s ev

/-- A wrong part: a connection that writes what `step` writes but never leaves its state, so that
its handshake never negotiates a version. -/
@[expose]
def frozen {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect := (s, (step s ev).2)

/-- A wrong part: a connection that sends an update each time the writer is free, whether or not
a subscription is open or anything changed, and otherwise steps as `step` does. -/
@[expose]
def chatty {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => ((step s .writable).1, [.notify "sessions/changed" (.table #[])])
  | ev => step s ev

/-- A wrong part: a connection that queues each listing's records as an update when it comes,
whether or not the writer is free, and otherwise steps as `step` does. -/
@[expose]
def queued {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .sampled records =>
    ((step s (.sampled records)).1,
      (step s (.sampled records)).2 ++
        [.notify "sessions/changed"
            (.table #[("records", .array (records.map Record.json).toArray)])])
  | ev => step s ev

/-- A wrong part: a connection that answers a line that is no JSON text with JSON-RPC's parse
error without its data, where reading stopped and why, and otherwise steps as `step` does. -/
@[expose]
def dataless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.error e) =>
    (s,
      [.respond
          (ExactJSON.RPC.response .null
            (.error { ExactJSON.RPC.parseError e with data? := none }))])
  | ev => step s ev

/-- A wrong part: a connection that answers each value of a batch as a line of its own, and
otherwise steps as `step` does. -/
@[expose]
def oneByOne {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok (.array items)) =>
    items.toList.foldl
      (fun (acc : σ × List Effect) item =>
        ((step acc.1 (.received (.ok item))).1, acc.2 ++ (step acc.1 (.received (.ok item))).2))
      (s, [])
  | ev => step s ev

/-- A wrong part: a connection that forgets how many lines a watch's look dropped, and otherwise
steps as `step` does. -/
@[expose]
def uncounted {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .watched id screen left => step s (.watched id screen { left with dropped := 0 })
  | ev => step s ev

/-- A wrong part: a step that parts a table as if its session's program left no grid, whatever its
parting carries, and otherwise steps as `step` does. -/
@[expose]
def Table.gridless {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id _ => step s (.parted id none)
  | ev => step s ev

/-- A wrong part: a step that hands no attach's or table's connection anything, and otherwise
steps as `step` does. -/
@[expose]
def unrelayed {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect := ((step s ev).1,
    (step s ev).2.filter fun
      | .relay .. => false
      | _ => true)

/-- A wrong part: a step that hands the connection of the attach or the table a `session/input`
names its keys whatever the attach or the table, a read-only one included, and otherwise steps as
`step` does. -/
@[expose]
def typesAlways {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (_, "session/input", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of?,
        member? "data" params with
      | some key, some (.string data) =>
        match Base64.decode data.toList with
        | some bytes =>
          ((step s (.received (.ok v))).1,
            .relay key none [.input bytes] :: (step s (.received (.ok v))).2)
        | none => step s (.received (.ok v))
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a step that writes on a host's bridge each message it forwards, as it hands a
local session's connection a control's messages, and answers the control `done` at once, its results
`result`, as `serve` answered before it awaited a host's answers, taking nothing the host answers
then, and otherwise steps as `step` does. -/
@[expose]
def hasty {σ : Type} (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect)
    (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.flatMap fun
      | .forward key asker messages =>
        .relay key none messages ::
          (asker.map fun n =>
              Effect.respond (ExactJSON.RPC.response n (.ok (result .done {})))).toList
      | .reply .. => []
      | e => [e])

/-- A wrong part: a step that answers a control of an attach or a table of this host's session
`done`, its results `result`, as it hands its connection the control's messages, before its daemon
confirmed them, and otherwise steps as `step` does. -/
@[expose]
def written {σ : Type} (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect)
    (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.flatMap fun
      | .relay key (some n) messages =>
        [.relay key none messages, .respond (ExactJSON.RPC.response n (.ok (result .done {})))]
      | e => [e])

/-- A wrong part: a step, of states read as `watching`, that answers `done` every control an
`info` in flight covers at any read of its connection, whatever it holds, and otherwise steps as
`step` does. -/
@[expose]
def early {σ D : Type} (watching : σ → Id → Option (Watch D)) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match (watching s id).bind Watch.near? with
    | some near =>
      ((step s (.read id bytes said)).1,
        near.fenced.map (fun control => .reply control.asker (.ok done)) ++
          (step s (.read id bytes said)).2)
    | none => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a step, of states read as `watching`, that answers `done` each control an `info`
in flight covers that a read of its connection answers, whatever its daemon told it dropped, as
`serve` did before it heard what its daemon drops, and otherwise steps as `step` does. -/
@[expose]
def dropsConfirmed {σ D : Type} (watching : σ → Id → Option (Watch D)) (done : Value)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match (watching s id).bind Watch.near? with
    | some near =>
      ((step s (.read id bytes said)).1,
        (step s (.read id bytes said)).2.map fun
          | .reply n answer => .reply n (if n ∈ near.fenced.map (·.asker) then .ok done else answer)
          | e => e)
    | none => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a step, of states read as `watching`, that answers each control of no keys an
`info` in flight covers that a read of its connection answers, as a size, that its daemon dropped
keys (`droppedKeys`) when the read takes the count its daemon told it dropped past the one of its
last answer, as `serve` would that answered a drop to every control its answer covers, and
otherwise steps as `step` does. -/
@[expose]
def keylessDropped {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match (watching s id).bind Watch.near?,
      (watching (step s (.read id bytes said)).1 id).bind Watch.near? with
    | some near, some after =>
      ((step s (.read id bytes said)).1,
        (step s (.read id bytes said)).2.map fun
          | .reply n answer =>
            .reply n
              (if
                  near.answered < after.answered ∧
                    n ∈ (near.fenced.filter (!·.keys)).map (·.asker) then
                .error (droppedKeys near.answered after.answered)
              else answer)
          | e => e)
    | _, _ => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a step that takes each answer of a host as `done`, its results `result`, whatever
the host answered, and otherwise steps as `step` does. -/
@[expose]
def agreeable {σ : Type} (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .replied key _ => step s (.replied key (.ok (result .done {})))
  | ev => step s ev

/-- A wrong part: a shown screen read as its bytes, unframed, which an attach client's decoder
reads as frames. -/
@[expose]
def unframed (screen : List UInt8) : List UInt8 := screen

/-- A wrong part: the answer `done`, whatever an attach found. -/
@[expose]
def doneAnyway (_ : Api.Found) : Os.Answer := .done

/-- A wrong part: a connection whose attach drops what its first read took, the bytes that open
the daemon's repaint, and otherwise steps as `step` does. -/
@[expose]
def unpainted {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match watching s id with
    | some (.attaching _ _) => step s (.read id [] said)
    | _ => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a connection that takes an `initialize` request once its handshake has begun as
the first message of a fresh connection, `init`, and otherwise steps as `step` does. -/
@[expose]
def reinitialized {σ : Type} (init : σ) (phase : σ → Phase) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match phase s, ExactJSON.RPC.request? v with
    | .fresh, _ => step s (.received (.ok v))
    | _, some (some _, "initialize", _) => step init (.received (.ok v))
    | _, _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that refuses a fresh `initialize` of a version it speaks that its
step leaves fresh, one whose client name is not clean, as an invalid request (`refused unclean`)
rather than as invalid params, and otherwise steps as `step` does. -/
@[expose]
def miscoded {σ : Type} (reader : FromValue Method) (phase : σ → Phase)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "initialize", params) =>
      match phase s, reader.fromValue? (.table #[("initialize", params)]),
        phase (step s (.received (.ok v))).1 with
      | .fresh, .ok (.initialize _ _ version), .fresh =>
        if version ∈ versions then
          (s, [.respond (ExactJSON.RPC.response id (.error (refused unclean)))])
        else step s (.received (.ok v))
      | _, _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that welcomes a fresh `initialize` of a version it does not speak,
under that version, linger's version `linger` and the build `build`, and otherwise steps as `step`
does. -/
@[expose]
def anyVersion {σ : Type} (reader : FromValue Method) (linger : String) (build : Nat)
    (phase : σ → Phase) (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "initialize", params) =>
      match phase s, reader.fromValue? (.table #[("initialize", params)]) with
      | .fresh, .ok (.initialize _ _ version) =>
        if version ∈ versions then step s (.received (.ok v))
        else
          ((step s (.received (.ok v))).1,
            [.respond (ExactJSON.RPC.response id (.ok (welcome version linger build)))])
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that takes a fresh `initialize` of a version it does not speak as one
of its own version, `protocolVersion`, so that it welcomes a version no request asked for, and
otherwise steps as `step` does. -/
@[expose]
def ownVersion {σ : Type} (reader : FromValue Method) (phase : σ → Phase)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "initialize", params) =>
      match phase s, reader.fromValue? (.table #[("initialize", params)]) with
      | .fresh, .ok (.initialize capabilities? clientInfo version) =>
        if version ∈ versions then step s (.received (.ok v))
        else
          step s
            (.received
              (.ok
                (request id "initialize"
                  ({ capabilities?, clientInfo, protocolVersion := protocolVersion } :
                      Initialize).json)))
      | _, _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that, at the step that negotiates its handshake, takes the client's
`initialized` as heard too, so that it is ready before the client says it is, and otherwise steps
as `step` does. -/
@[expose]
def selfReady {σ : Type} (phase : σ → Phase) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  match phase s, phase (step s ev).1 with
  | .fresh, .negotiated _ =>
    ((step (step s ev).1 (.received (.ok (notification "initialized" (.table #[]))))).1,
      (step s ev).2 ++
        (step (step s ev).1 (.received (.ok (notification "initialized" (.table #[]))))).2)
  | _, _ => step s ev

/-- A wrong part: a connection that takes a notification of `method`, which has no id, as a request
of it whose id is `null`, and otherwise steps as `step` does. -/
@[expose]
def nullId {σ : Type} (method : String) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (none, called, params) =>
      if called = method then step s (.received (.ok (request .null called params)))
      else step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that answers `sessions/subscribe` as it answers `sessions/list`,
listing the sessions once and opening no subscription, and otherwise steps as `step` does. -/
@[expose]
def listOnce {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "sessions/subscribe", _) =>
      step s (.received (.ok (request id "sessions/list" (.table #[]))))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection whose states read as `subscription` and `watching` that answers
`sessions/unsubscribe` of its subscription to the sessions with the result `done` and leaves the
subscription open, and otherwise steps as `step` does. -/
@[expose]
def unclosed {σ D : Type} (subscription : σ → Option Id) (watching : σ → Id → Option (Watch D))
    (done : Value) (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some n, "sessions/unsubscribe", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? with
      | some key =>
        if subscription s = some key ∧ (watching s key).isNone then
          (s, [.respond (ExactJSON.RPC.response n (.ok done))])
        else step s (.received (.ok v))
      | none => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection whose states read as `subscription` and `watching` that answers
`sessions/unsubscribe` of an attach, a table or a watch of a screen or a history with the result
`done` and keeps it, and otherwise steps as `step` does. -/
@[expose]
def kept {σ D : Type} (subscription : σ → Option Id) (watching : σ → Id → Option (Watch D))
    (done : Value) (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some n, "sessions/unsubscribe", params) =>
      match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? with
      | some key =>
        if (watching s key).isSome ∧ subscription s ≠ some key then
          (s, [.respond (ExactJSON.RPC.response n (.ok done))])
        else step s (.received (.ok v))
      | none => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection that relays each control that awaits its daemon's confirmation
under the id of the attach or the table it controls rather than the request's, so that nothing
answers the request, and otherwise steps as `step` does. -/
@[expose]
def misasked {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect :=
  ((step s ev).1,
    (step s ev).2.map fun
      | .relay key (some _) messages => .relay key (some key) messages
      | e => e)

/-- A wrong part: a connection that performs no request under a ticket: a line whose step would
perform one keeps the state and answers each of its calls, read by `reader`, refused as one past
the requests a line performs, and otherwise steps as `step` does. -/
@[expose]
def asksNone {σ : Type} (reader : FromValue Method) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received read =>
    if tickets (step s (.received read)).2 = [] then step s (.received read)
    else
      (s,
        (respondIn reader read
              ((Calls reader read).map fun _ =>
                .error (refused "a line performs at most 64 requests"))).toList.map
          Effect.respond)
  | ev => step s ev

/-- A wrong part: a connection whose states read as `watching` that opens no watch: a request alone
whose step would open a watch under its id keeps the state and is answered `refused`, its result
`result`, as a request past `maxWatches` watches is, and otherwise steps as `step` does. -/
@[expose]
def watchesNone {σ D : Type} (result : Api.Found → Shows → Value)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, _, _) =>
      if (watching s id).isNone && (watching (step s (.received (.ok v))).1 id).isSome then
        (s, [.respond (ExactJSON.RPC.response id (.ok (result .refused {})))])
      else step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection whose states read as `phase` that is never ready: a step that would
make a connection that negotiated its handshake ready, as the client's `initialized` does, keeps
the state, and otherwise it steps as `step` does. -/
@[expose]
def neverReady {σ : Type} (phase : σ → Phase) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  match phase s, phase (step s ev).1 with
  | .negotiated _, .ready _ => (s, (step s ev).2)
  | _, _ => step s ev

/-- A wrong part: a connection whose states read as `watching` that ends nothing on a detach: a
request alone on its line that `reader` reads as `session/detach` of the subscription of a watch it
holds writes what `step` writes of it but keeps the state, so that an attach or a table stays open,
and otherwise it steps as `step` does. -/
@[expose]
def detachKept {σ D : Type} (reader : FromValue Method) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match reader.fromValue? (.table #[(method, params)]) with
      | .ok (.«session/detach» none (some key)) =>
        if (watching s key).isSome then (s, (step s (.received (.ok v))).2)
        else step s (.received (.ok v))
      | _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a connection whose states read as `watching` that ends no watch on an
unsubscribe: a request alone on its line that `reader` reads as `sessions/unsubscribe` of a watch it
holds writes what `step` writes of it but keeps the state, so that the watch stays, and otherwise it
steps as `step` does. -/
@[expose]
def unsubscribeKept {σ D : Type} (reader : FromValue Method) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match reader.fromValue? (.table #[(method, params)]) with
      | .ok (.«sessions/unsubscribe» key) =>
        if (watching s key).isSome then (s, (step s (.received (.ok v))).2)
        else step s (.received (.ok v))
      | _ => step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- Whether a line is a request object of `session/detach`. -/
@[expose]
def detaches : Except ExactJSON.ReadError Value → Bool
  | .ok v => (ExactJSON.RPC.request? v).any fun r => r.2.1 == "session/detach"
  | .error _ => false

/-- Whether an effect is no answer to a subscription's request. -/
@[expose]
def Effect.notAnswer : Effect → Bool
  | .answer .. => false
  | _ => true

/-- Whether an effect is no answer to a control a watch's link awaits. -/
@[expose]
def Effect.notReply : Effect → Bool
  | .reply .. => false
  | _ => true

/-- A wrong part: a connection that answers no subscription's request at a line but a detach, so
that an unsubscribe of a watch asked for and not answered yet leaves its request unanswered, and
otherwise steps as `step` does. -/
@[expose]
def unsubscribedUnanswered {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received read =>
    ((step s (.received read)).1,
      (step s (.received read)).2.filter fun e => e.notAnswer || detaches read)
  | ev => step s ev

/-- A wrong part: a connection that answers no control a watch's link awaits at a line but a detach,
so that an unsubscribe of an attach or a table open leaves the controls its link awaits unanswered,
and otherwise steps as `step` does. -/
@[expose]
def unsubscribedUnsettled {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received read =>
    ((step s (.received read)).1,
      (step s (.received read)).2.filter fun e => e.notReply || detaches read)
  | ev => step s ev

/-- A wrong part: a connection that never answers a subscription's request: the reply of a request
performed for a subscription writes nothing and keeps the state, and otherwise it steps as `step`
does. -/
@[expose]
def unanswered {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .answered (.stream _) _ _ => (s, [])
  | ev => step s ev

/-- A wrong part: a connection whose sessions table never opens: a subscription's first listing
writes nothing and keeps the state, and otherwise it steps as `step` does. -/
@[expose]
def unopened {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .opened _ _ => (s, [])
  | ev => step s ev

/-- Whether an effect is no relay and no forward that awaits no confirmation. -/
@[expose]
def Effect.prompted : Effect → Bool
  | .relay _ none _ | .forward _ none _ => false
  | _ => true

/-- A wrong part: a connection that relays and forwards nothing that awaits no confirmation, so
that a notification of keys or a size reaches no session, and otherwise steps as `step` does. -/
@[expose]
def unnoted {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received read =>
    ((step s (.received read)).1, (step s (.received read)).2.filter Effect.prompted)
  | ev => step s ev

/-! ## Wrong watches

The wrong parts of a watch's request, looks, flushes, reads, controls, partings, host's answers
and end, and of the sessions table's listings and writes. A family of them picks the watches it
steps wrong by kind (`Watch.Kind`) and the events by occasion (`Watch.Occasion`). -/

/-- A kind of watch, by which a wrong connection picks the watches it steps wrong. -/
inductive Watch.Kind where
  /-- Asked for, of a screen or a history, and not answered yet (`Watch.asked`). -/
  | asked
  /-- Open on a screen (`Watch.screen`). -/
  | screen
  /-- Open on a history (`Watch.history`). -/
  | history
  /-- An attach asked for and not answered yet (`Watch.attaching`). -/
  | attaching
  /-- An attach open (`Watch.stream`). -/
  | stream
  /-- A table asked for and not answered yet (`Watch.tabling`). -/
  | tabling
  /-- A table open (`Watch.table`). -/
  | table
  deriving DecidableEq

/-- The kind of a watch. -/
@[expose]
def Watch.kind {D : Type} : Watch D → Watch.Kind
  | .asked _ => .asked
  | .screen .. => .screen
  | .history _ => .history
  | .attaching .. => .attaching
  | .stream .. => .stream
  | .tabling .. => .tabling
  | .table .. => .table

/-- An occasion of a watch, by which a wrong connection picks the events it steps wrong. -/
inductive Watch.Occasion where
  /-- A look at its session's terminal (`Event.watched`, `Event.tabled`). -/
  | look
  /-- The writer's flush of it (`Event.flush`). -/
  | flush
  /-- A read of its connection (`Event.read`). -/
  | read
  /-- Its end (`Event.unwatched`). -/
  | ending
  /-- The parting of its connection (`Event.parted`). -/
  | parting
  /-- Its host's answer (`Event.replied`). -/
  | reply
  /-- Its keys: `session/input` naming it by its subscription (`typing`). -/
  | input
  /-- Its terminal's size: `session/resize` naming it by its subscription (`sizing`). -/
  | resize
  deriving DecidableEq

/-- The control of a watch a line's request object is, with the id of the watch it names by its
subscription: `session/input` its keys and `session/resize` its size; none for any other line. -/
@[expose]
def Watch.Occasion.control? (v : Value) : Option (Watch.Occasion × Id) :=
  match ExactJSON.RPC.request? v with
  | some (_, method, params) =>
    match (member? "subscription" params).bind ExactJSON.RPC.RequestId.of? with
    | some key =>
      if method = "session/input" then some (.input, key)
      else if method = "session/resize" then some (.resize, key) else none
    | none => none
  | none => none

/-- The occasion of a watch an event is, with the watch's id; none for an event of no watch. A line
is one only as a control (`Watch.Occasion.control?`). -/
@[expose]
def Event.occasion? : Event → Option (Watch.Occasion × Id)
  | .watched id _ _ | .tabled id _ => some (.look, id)
  | .flush id => some (.flush, id)
  | .read id _ _ => some (.read, id)
  | .unwatched id _ _ => some (.ending, id)
  | .parted id _ => some (.parting, id)
  | .replied id _ => some (.reply, id)
  | .received (.ok v) => Watch.Occasion.control? v
  | _ => none

/-- A wrong part: a connection, of states read as `watching`, that on the occasion `o` of a watch of
the kind `k` sends what `step` sends but keeps the state it had, and otherwise steps as `step`
does. -/
@[expose]
def keepsOn {σ D : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (o', id) =>
    if o' = o ∧ (watching s id).map Watch.kind = some k then (s, (step s ev).2) else step s ev
  | none => step s ev

/-- A wrong part: a connection, of states read as `watching`, that sends at a look at a watch of the
kind `k` what a free writer would send of the watch after it, as well as what the look sends, and
holds the state the look leaves, as if it had sent nothing, and otherwise steps as `step` does. -/
@[expose]
def lookSends {σ D : Type} (k : Watch.Kind) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (.look, id) =>
    if (watching s id).map Watch.kind = some k then
      ((step s ev).1, (step s ev).2 ++ (step (step s ev).1 (.flush id)).2)
    else step s ev
  | _ => step s ev

/-- A wrong part: a connection, of states read as `watching`, that holds after a look at a watch of
the kind `k` the state a free writer would leave after it, as if it had sent what it would, while
sending only what the look sends, and otherwise steps as `step` does. -/
@[expose]
def lookFlushes {σ D : Type} (k : Watch.Kind) (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (.look, id) =>
    if (watching s id).map Watch.kind = some k then
      ((step (step s ev).1 (.flush id)).1, (step s ev).2)
    else step s ev
  | _ => step s ev

/-- A wrong part: a connection, of states read as `watching`, that on the occasion `o` of a watch of
the kind `k` holds the state `step` leaves but sends nothing, and otherwise steps as `step`
does. -/
@[expose]
def mutesOn {σ D : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (o', id) =>
    if o' = o ∧ (watching s id).map Watch.kind = some k then ((step s ev).1, []) else step s ev
  | none => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose results are `result`, that on
the occasion `o` of a watch of the kind `k` answers the watch's request `done` after what `step`
sends, holding the state `step` leaves, and otherwise steps as `step` does. -/
@[expose]
def answersOn {σ D : Type} (o : Watch.Occasion) (k : Watch.Kind)
    (watching : σ → Id → Option (Watch D)) (result : Api.Found → Shows → Value)
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  match ev.occasion? with
  | some (o', id) =>
    if o' = o ∧ (watching s id).map Watch.kind = some k then
      ((step s ev).1, (step s ev).2 ++ [.answer id (result .done {})])
    else step s ev
  | none => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose results are `result`, that
answers a history's first look with what the result of a screen's shows of the screen it found,
and otherwise steps as `step` does. -/
@[expose]
def historyShown {σ D : Type} (watching : σ → Id → Option (Watch D))
    (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .watched id screen left =>
    match watching s id with
    | some (.asked true) =>
      ((step s (.watched id screen left)).1, [.answer id (result .done screen.shows)])
    | _ => step s (.watched id screen left)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose results are `result`, that
answers a screen's first look with a result that shows nothing, as a history's does, and otherwise
steps as `step` does. -/
@[expose]
def screenUnshown {σ D : Type} (watching : σ → Id → Option (Watch D))
    (result : Api.Found → Shows → Value) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .watched id screen left =>
    match watching s id with
    | some (.asked false) => ((step s (.watched id screen left)).1, [.answer id (result .done {})])
    | _ => step s (.watched id screen left)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose free writer sends a history
nothing while no line waits for it, even when it dropped lines since its last update, and otherwise
steps as `step` does. -/
@[expose]
def dropsUnsent {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.history pending) =>
      if pending.tail.isEmpty then ((step s (.flush id)).1, []) else step s (.flush id)
    | _ => step s (.flush id)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, that sends the subscriber of an attach
that never opened, when it ends, an update of no bytes, as if it were open, rather than answering
its request, and otherwise steps as `step` does. -/
@[expose]
def unopenedUpdate {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id found said =>
    match watching s id with
    | some (.attaching ..) =>
      ((step s (.unwatched id found said)).1,
        [.notify "session/output" (Output.json { data := "", subscription := id })])
    | _ => step s (.unwatched id found said)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose attaches decode their
connections as `feed` does, which `failed` says broke, that takes a read of an open attach's
connection that breaks its framing as a read of no bytes, and otherwise steps as `step` does. -/
@[expose]
def framingIgnored {σ D : Type} (watching : σ → Id → Option (Watch D))
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match watching s id with
    | some (.stream _ dec _ _) =>
      if failed (feed dec bytes).1 then step s (.read id [] said) else step s (.read id bytes said)
    | _ => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a step that sends no notification of a read of an attach's or a table's
connection, a last update among them, and otherwise steps as `step` does. -/
@[expose]
def silentReads {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    ((step s (.read id bytes said)).1,
      (step s (.read id bytes said)).2.filter fun
        | .notify .. => false
        | _ => true)
  | ev => step s ev

/-- A wrong part: a step that sends the notifications of a read of an attach's or a table's
connection, a last update among them, before the answers to the controls the read confirms, and
otherwise steps as `step` does. -/
@[expose]
def notifiesFirst {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    ((step s (.read id bytes said)).1,
      (step s (.read id bytes said)).2.filter
          (fun
            | .notify .. => true
            | _ => false) ++
        (step s (.read id bytes said)).2.filter fun
          | .notify .. => false
          | _ => true)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, that drops a read of an open attach's
connection while bytes wait for its subscriber, and otherwise steps as `step` does. -/
@[expose]
def lossy {σ D : Type} (watching : σ → Id → Option (Watch D)) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match watching s id with
    | some (.stream _ _ (_ :: _) _) => (s, [])
    | _ => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose free writer sends an open
attach's subscriber an update of no bytes when none wait, and otherwise steps as `step` does. -/
@[expose]
def emptyOutput {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.stream _ _ [] _) =>
      ((step s (.flush id)).1,
        [.notify "session/output" (Output.json { data := "", subscription := id })])
    | _ => step s (.flush id)
  | ev => step s ev

/-- A wrong part: a step whose free writer sends nothing and keeps every watch as it was, and
otherwise steps as `step` does. -/
@[expose]
def holdsUpdates {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .flush _ => (s, [])
  | ev => step s ev

/-- A wrong part: a step that ends each watch as though its request had said nothing, and otherwise
steps as `step` does. -/
@[expose]
def unsaid {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id found _ => step s (.unwatched id found {})
  | ev => step s ev

/-- A wrong part: a step that ends each watch whose session ended as though it had heard the answer
of that ending (`Api.Found.heard`), which leaves out how the session ended, and otherwise steps as
`step` does. -/
@[expose]
def unrecorded {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .unwatched id (.ended ending) said => step s (.unwatched id (.heard ending.answer) said)
  | ev => step s ev

/-- A value with the member `key` of an object as `f` makes it, and any other value as it is. -/
@[expose]
def Remote.withMember (key : String) (f : Value → Value) : Value → Value
  | .table members =>
    .table (members.toList.map fun m => if m.1 = key then (m.1, f m.2) else m).toArray
  | v => v

/-- A wrong part: a step whose stream updates at a read of an attach's connection, a last one among
them, say that the attach ended as `refusal` says, whatever it found, and otherwise steps as `step`
does. -/
@[expose]
def endsRefused {σ : Type} (refusal : Value) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .read id bytes said =>
    ((step s (.read id bytes said)).1,
      (step s (.read id bytes said)).2.map fun
        | .notify method params =>
          .notify method
            (if method = "session/output" then Remote.withMember "closed" (fun _ => refusal) params
            else params)
        | e => e)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose free writer sends a screen's
subscriber an update of no change when the latest screen is the one it was told, and otherwise
steps as `step` does. -/
@[expose]
def chattyScreen {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .flush id =>
    match watching s id with
    | some (.screen told latest) =>
      if told = latest then
        ((step s (.flush id)).1,
          [.notify "session/screen/changed"
              (Screen.update id { lines := [], removed := [], cursor := none, title := none })])
      else step s (.flush id)
    | _ => step s (.flush id)
  | ev => step s ev

/-- A wrong part: a step that takes `session/table` for `session/attach` of the same params, so
that it attaches to the session rather than watching its table, and otherwise steps as `step`
does. -/
@[expose]
def tableAsAttach {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, "session/table", params) =>
      step s (.received (.ok (request id "session/attach" params)))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- A wrong part: a step that takes the parting of a connection that carries a grid as a look at
the grid, so that a table its connection left stays writable, and otherwise steps as `step`
does. -/
@[expose]
def partedLook {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id (some grid) => step s (.tabled id grid)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose tables decode their connections
as `feed` does, which `failed` says broke, that answers none of the controls an open table's link
awaits when a read of its connection breaks its framing, holding the state `step` leaves, and
otherwise steps as `step` does. -/
@[expose]
def breakUnsettled {σ D : Type} (watching : σ → Id → Option (Watch D))
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match watching s id with
    | some (.table _ _ _ _ dec _) =>
      if failed (feed dec bytes).1 then ((step s (.read id bytes said)).1, [])
      else step s (.read id bytes said)
    | _ => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, whose tables decode their connections
as `feed` does, which `failed` says broke, that takes a read of an open table's connection that
breaks its framing as a read of no bytes, and otherwise steps as `step` does. -/
@[expose]
def tableFramingIgnored {σ D : Type} (watching : σ → Id → Option (Watch D))
    (feed : D → List UInt8 → D × List Session.Wire.Msg) (failed : D → Bool)
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .read id bytes said =>
    match watching s id with
    | some (.table _ _ _ _ dec _) =>
      if failed (feed dec bytes).1 then step s (.read id [] said) else step s (.read id bytes said)
    | _ => step s (.read id bytes said)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `watching`, that takes the parting of an open
table's connection that carries no grid as one that carries the grid the table's subscriber holds,
when it holds one, rather than keeping the latest, and otherwise steps as `step` does. -/
@[expose]
def partedToTold {σ D : Type} (watching : σ → Id → Option (Watch D))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id none =>
    match watching s id with
    | some (.table _ _ (some told) _ _ _) => step s (.parted id (some told))
    | _ => step s (.parted id none)
  | ev => step s ev

/-- A wrong part: a connection that takes the parting of a watch's connection that carries no grid
for the watch's end, as if its session had ended having done what was asked, and otherwise steps as
`step` does. -/
@[expose]
def partedEnds {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .parted id none => step s (.unwatched id .done {})
  | ev => step s ev

/-- A request that asks for a watch of a session its target names, of this host or of a host's
(`targetHost`), by which a wrong connection picks the requests it steps wrong. -/
inductive Watch.Opener where
  /-- `session/attach`. -/
  | attach
  /-- `session/table`. -/
  | table
  deriving DecidableEq

/-- The method of a request that asks for a watch. -/
@[expose]
def Watch.Opener.method : Watch.Opener → String
  | .attach => "session/attach"
  | .table => "session/table"

/-- The session a target names, what precedes its first `@`: all of it when it names no host. -/
@[expose]
def targetSession (target : String) : String := (target.splitOn "@").headD target

/-- A request's params with the target its `name` holds taken for the session it names
(`targetSession`), and its other members as they are. -/
@[expose]
def hostlessParams : Value → Value
  | .table members =>
    .table
      (members.map fun (key, value) =>
        match key, value with
        | "name", .string target => (key, .string (targetSession target))
        | _, _ => (key, value))
  | params => params

/-- A wrong part: a connection that takes the target of a request the opener `a` picks, a request
object with an id, for the session of this host it names before any `@` (`hostlessParams`), so that
it asks for a watch of that session, and otherwise steps as `step` does. -/
@[expose]
def hostless {σ : Type} (a : Watch.Opener) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some n, method, params) =>
      if method = a.method then step s (.received (.ok (request n method (hostlessParams params))))
      else step s (.received (.ok v))
    | _ => step s (.received (.ok v))
  | ev => step s ev

/-- The line of `sessions/unsubscribe` of the subscription `key`, as the request `key`. -/
@[expose]
def unsubscribeLine (key : Id) : Event :=
  .received (.ok (request key "sessions/unsubscribe" (Subscription.json { subscription := key })))

/-- A wrong part: a connection, of states read as `subscription`, whose free writer, once it told
the subscriber, closes the subscription, as `sessions/unsubscribe` of it does (`unsubscribeLine`),
sending what telling sends, and otherwise steps as `step` does. -/
@[expose]
def tellsOnce {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .writable =>
    match subscription s with
    | some key => ((step (step s .writable).1 (unsubscribeLine key)).1, (step s .writable).2)
    | none => step s .writable
  | ev => step s ev

/-- A wrong part: a step whose free writer sends the sessions table's subscriber what it would but
keeps the state it had, as if it had told the subscriber nothing, and otherwise steps as `step`
does. -/
@[expose]
def retells {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => (s, (step s .writable).2)
  | ev => step s ev

/-- A wrong part: a step whose free writer, once it told the sessions table's subscriber, holds the
state a listing that found no records leaves, and otherwise steps as `step` does. -/
@[expose]
def forgetsLatest {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .writable => ((step (step s .writable).1 (.sampled [])).1, (step s .writable).2)
  | ev => step s ev

/-- A wrong part: a step that sends the subscriber of the sessions table its records as an update
when the table opens, as well as telling them, and otherwise steps as `step` does. -/
@[expose]
def openingNotifies {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .opened id records =>
    ((step s (.opened id records)).1,
      (step s (.opened id records)).2 ++ [.notify "sessions/changed" (update id records [])])
  | ev => step s ev

/-- A wrong part: a connection, of states read as `told`, that takes no opening of the sessions
table once it told its subscriber records, and otherwise steps as `step` does. -/
@[expose]
def opensOnce {σ : Type} (told : σ → Option (List Record)) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .opened id records => if (told s).isSome then (s, []) else step s (.opened id records)
  | ev => step s ev

/-- A wrong part: a step that holds, once the sessions table opens, the state a listing that found
no records leaves, and otherwise steps as `step` does. -/
@[expose]
def openedEmpty {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .opened id records =>
    ((step (step s (.opened id records)).1 (.sampled [])).1, (step s (.opened id records)).2)
  | ev => step s ev

/-- A wrong part: a connection, of states read as `subscription`, that closes the subscription, as
`sessions/unsubscribe` of it does (`unsubscribeLine`), when a listing finds no records, and
otherwise steps as `step` does. -/
@[expose]
def closesWhenEmpty {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .sampled [] =>
    match subscription s with
    | some key =>
      ((step (step s (.sampled [])).1 (unsubscribeLine key)).1, (step s (.sampled [])).2)
    | none => step s (.sampled [])
  | ev => step s ev

/-- A wrong part: a connection, of states read as `subscription`, that, each time a request
performed for a line's call answers, holds the state the opening of its subscription's listing that
found no records leaves (`Event.opened`), sending what the answer sends, and otherwise steps as
`step` does. -/
@[expose]
def forgetsOnAnswer {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .answered (.call ticket) found shows =>
    match subscription s with
    | some key =>
      ((step (step s (.answered (.call ticket) found shows)).1 (.opened key [])).1,
        (step s (.answered (.call ticket) found shows)).2)
    | none => step s (.answered (.call ticket) found shows)
  | ev => step s ev

/-- A wrong part: a step that takes a listing's records as told to the subscriber, holding the state
a free writer leaves after the listing, while sending what the listing sends, and otherwise steps as
`step` does. -/
@[expose]
def sampledTold {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .sampled records =>
    ((step (step s (.sampled records)).1 .writable).1, (step s (.sampled records)).2)
  | ev => step s ev

/-- A wrong part: a step that takes no listing after the sessions table's opening, and otherwise
steps as `step` does. -/
@[expose]
def firstListingOnly {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .sampled _ => (s, [])
  | ev => step s ev

/-- The line of `sessions/subscribe`, as the request `key`. -/
@[expose]
def subscribeRequest (key : Id) : Event :=
  .received (.ok (request key "sessions/subscribe" (.table #[])))

/-- The line of `session/screen` of the session `a`, as the request `key`. -/
@[expose]
def screenRequest (key : Id) : Event :=
  .received (.ok (request key "session/screen" (.table #[("name", .string "a")])))

/-- A wrong part: a connection, of states read as `phase`, that, at the event that makes it ready,
also holds the state `extra` leaves after it, sending what the event sends and nothing of `extra`,
and otherwise steps as `step` does. -/
@[expose]
def atReady {σ : Type} (phase : σ → Phase) (extra : Event) (step : σ → Event → σ × List Effect)
    (s : σ) (ev : Event) : σ × List Effect :=
  match phase s, phase (step s ev).1 with
  | .ready _, _ => step s ev
  | _, .ready _ => ((step (step s ev).1 extra).1, (step s ev).2)
  | _, _ => step s ev

/-- A wrong part: a connection, of states read as `subscription`, that, when a line opens a
subscription while none is open, also holds the state the new one's listing's opening of no records
leaves (`Event.opened`), before its listing has come, sending nothing of it, and otherwise steps as
`step` does. -/
@[expose]
def toldOnOpen {σ : Type} (subscription : σ → Option Id) (step : σ → Event → σ × List Effect)
    (s : σ) : Event → σ × List Effect
  | .received read =>
    match subscription s, subscription (step s (.received read)).1 with
    | none, some new =>
      ((step (step s (.received read)).1 (.opened new [])).1, (step s (.received read)).2)
    | _, _ => step s (.received read)
  | ev => step s ev

/-- A wrong part: a connection that, each time a request performed for a line's call answers, also
holds the state the end of the watch 2 leaves (`Event.unwatched`), sending what the answer sends
and nothing of the end, and otherwise steps as `step` does. -/
@[expose]
def dropsOnAnswer {σ : Type} (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .answered (.call ticket) found shows =>
    ((step (step s (.answered (.call ticket) found shows)).1 (.unwatched (.integer 2) .done {})).1,
      (step s (.answered (.call ticket) found shows)).2)
  | ev => step s ev

/-- A part of wrong parts: what `step` does at `s` hearing `ev`, and also, in a ready connection of
states read as `phase` that told its subscriber nothing (`told`), the effects `extra` gives of the
state and the event, after those. -/
@[expose]
def untold {σ : Type} (phase : σ → Phase) (told : σ → Option (List Record))
    (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) :
    σ × List Effect :=
  match phase s, told s with
  | .ready _, none => ((step s ev).1, (step s ev).2 ++ extra s ev)
  | _, _ => step s ev

/-- A wrong part: a connection that, at the writer's being free and at a listing, in a ready
connection that told its subscriber nothing, also writes the effects `extra` gives of its state and
the event (`untold`), and otherwise steps as `step` does. -/
@[expose]
def addsUntold {σ : Type} (phase : σ → Phase) (told : σ → Option (List Record))
    (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .writable => untold phase told extra step s .writable
  | .sampled rows => untold phase told extra step s (.sampled rows)
  | ev => step s ev

/-- A wrong part's effects, of states read as `subscription`: an empty `sessions/changed` of the
subscription open, when the writer is free. -/
@[expose]
def writesUntold {σ : Type} (subscription : σ → Option Id) (s : σ) : Event → List Effect
  | .writable =>
    match subscription s with
    | some id => [.notify "sessions/changed" (update id [] [])]
    | none => []
  | _ => []

/-- A wrong part's effects, of states read as `subscription`: a listing's records as
`sessions/changed` of the subscription open, at the listing. -/
@[expose]
def samplesLoud {σ : Type} (subscription : σ → Option Id) (s : σ) : Event → List Effect
  | .sampled rows =>
    match subscription s with
    | some id => [.notify "sessions/changed" (update id rows [])]
    | none => []
  | _ => []

/-- A wrong part's effects: an answer `null` to the request 0, when the writer is free. -/
@[expose]
def answersFree : Event → List Effect
  | .writable => [.answer (.integer 0) .null]
  | _ => []

/-- A wrong part's effects, of states whose client is `client`: `kill` of the name `""`, performed
under the ticket 0 as the client, when the writer is free. -/
@[expose]
def performsFree {σ : Type} (client : σ → String) (s : σ) : Event → List Effect
  | .writable => [.perform (.call 0) "session/kill" (.kill "") [] (client s)]
  | _ => []

/-- A screen whole, as an update of a subscriber that holds none of it: each of its lines under its
number, none gone, its cursor and its title. -/
@[expose]
def Screen.whole (screen : Screen) : Screen.Update :=
  { lines := screen.lines.zipIdx.map fun (line, y) => (y, line), removed := [],
    cursor := some screen.cursor, title := some screen.title }

/-- A wrong part's effects, of states read as `watching`: the latest look of the screen watch 2,
whole (`Screen.whole`), as `session/screen/changed`, when the writer is free. -/
@[expose]
def screensFree {σ D : Type} (watching : σ → Id → Option (Watch D)) (s : σ) : Event → List Effect
  | .writable =>
    match watching s (.integer 2) with
    | some (.screen _ latest) =>
      [.notify "session/screen/changed" (Screen.update (.integer 2) (Screen.whole latest))]
    | _ => []
  | _ => []

/-- A wrong part's effects: the line `null`, when the writer is free. -/
@[expose]
def respondsFree : Event → List Effect
  | .writable => [.respond .null]
  | _ => []

/-- A wrong part's effects, of states read as `watching`: the answer of every control the link of
the watch 2 awaits, that its daemon did not confirm it or that its host gave no answer
(`Link.settle`), when the writer is free. -/
@[expose]
def repliesFree {σ D : Type} (watching : σ → Id → Option (Watch D)) (s : σ) : Event → List Effect
  | .writable => (((watching s (.integer 2)).bind Watch.link?).map Link.settle).getD []
  | _ => []

/-- A wrong part's effects, of states read as `watching`: a size of 80 columns by 24 rows relayed
to the watch 2 for no control, when it is an attach or a table open and writable, when the writer
is free. -/
@[expose]
def relaysFree {σ D : Type} (watching : σ → Id → Option (Watch D)) (s : σ) : Event → List Effect
  | .writable =>
    if (watching s (.integer 2)).bind Watch.converses = some false then
      [.relay (.integer 2) none [.resize 80 24]]
    else []
  | _ => []

/-- A part of wrong parts: what `step` does at `s` hearing `ev`, and also the effects `extra` gives
of the state and the event, after those. -/
@[expose]
def addsAt {σ : Type} (extra : σ → Event → List Effect) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect := ((step s ev).1, (step s ev).2 ++ extra s ev)

/-- A wrong part's effects, of states read as `phase` and `watching`: an open screen's answer
`null` at its end, in a ready connection. -/
@[expose]
def answersEnd {σ D : Type} (phase : σ → Phase) (watching : σ → Id → Option (Watch D)) (s : σ) :
    Event → List Effect
  | .unwatched id _ _ =>
    match phase s, watching s id with
    | .ready _, some (.screen ..) => [.answer id .null]
    | _, _ => []
  | _ => []

/-- A wrong part's effects, of states read as `phase` and `watching`: an attach's answer `null`,
asked for, at a screen's look, in a ready connection. -/
@[expose]
def answersLook {σ D : Type} (phase : σ → Phase) (watching : σ → Id → Option (Watch D)) (s : σ) :
    Event → List Effect
  | .watched id _ _ =>
    match phase s, watching s id with
    | .ready _, some (.attaching ..) => [.answer id .null]
    | _, _ => []
  | _ => []

/-- A wrong part's effects, of states read as `phase` and `watching`: an open history's update, of
the lines that wait, at a read, in a ready connection. -/
@[expose]
def notifiesRead {σ D : Type} (phase : σ → Phase) (watching : σ → Id → Option (Watch D)) (s : σ) :
    Event → List Effect
  | .read id _ _ =>
    match phase s, watching s id with
    | .ready _, some (.history pending) =>
      [.notify "session/history/changed" (Log.update id pending)]
    | _, _ => []
  | _ => []

/-- A wrong part's effects, of calls `reader` reads and states read as `phase` and `watching`: a
screen's or a history's answer `null`, asked for, at a request alone on its line that is
`session/detach` of it, in a ready connection. -/
@[expose]
def answersDetach {σ D : Type} (reader : FromValue Method) (phase : σ → Phase)
    (watching : σ → Id → Option (Watch D)) (s : σ) : Event → List Effect
  | .received (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match reader.fromValue? (.table #[(method, params)]) with
      | .ok (.«session/detach» none (some key)) =>
        match phase s, watching s key with
        | .ready _, some (.asked _) => [.answer key .null]
        | _, _ => []
      | _ => []
    | _ => []
  | _ => []

/-- A part of wrong parts: what `step` does at `s` hearing `ev`, and again the first of its
effects `pick` picks. -/
@[expose]
def twice {σ : Type} (pick : σ → Event → Effect → Bool) (step : σ → Event → σ × List Effect) (s : σ)
    (ev : Event) : σ × List Effect :=
  ((step s ev).1, (step s ev).2 ++ ((step s ev).2.filter (pick s ev)).take 1)

/-- Whether an event is a line that is `sessions/unsubscribe`, a message of its own. -/
@[expose]
def unsubscribing : Event → Bool
  | .received (.ok v) => (ExactJSON.RPC.request? v).any fun r => r.2.1 == "sessions/unsubscribe"
  | _ => false

/-- A pick of `twice`: messages relayed for no control, at a line. -/
@[expose]
def relayedAlone {σ : Type} (_ : σ) : Event → Effect → Bool
  | .received _, .relay _ none _ => true
  | _, _ => false

/-- A pick of `twice`: an answer to a subscription's request, at `sessions/unsubscribe`. -/
@[expose]
def answeredUnsubscribing {σ : Type} (_ : σ) (ev : Event) : Effect → Bool
  | .answer .. => unsubscribing ev
  | _ => false

/-- A pick of `twice`: a control's answer, at `sessions/unsubscribe`. -/
@[expose]
def repliedUnsubscribing {σ : Type} (_ : σ) (ev : Event) : Effect → Bool
  | .reply .. => unsubscribing ev
  | _ => false

/-- A pick of `twice`, of states read as `watching`: an answer to a subscription's request, at the
end of a watch asked for. -/
@[expose]
def answeredAsked {σ D : Type} (watching : σ → Id → Option (Watch D)) (s : σ) :
    Event → Effect → Bool
  | .unwatched id .., .answer .. =>
    match watching s id with
    | some (.asked _) => true
    | _ => false
  | _, _ => false

/-- A pick of `twice`, of states read as `watching`: a notification, at the end of a screen or a
history open. -/
@[expose]
def closedOpen {σ D : Type} (watching : σ → Id → Option (Watch D)) (s : σ) : Event → Effect → Bool
  | .unwatched id .., .notify .. =>
    match watching s id with
    | some (.screen ..) | some (.history _) => true
    | _ => false
  | _, _ => false

/-- A pick of `twice`: `sessions/subscribe` performed, at a line. -/
@[expose]
def subscribedAgain {σ : Type} (_ : σ) : Event → Effect → Bool
  | .received _, .perform (.stream _) method .. => method == "sessions/subscribe"
  | _, _ => false

/-- Whether every message of a batch is a notification: a request object without an id. -/
@[expose]
def notifies (items : List Value) : Bool :=
  items.all fun item =>
    match ExactJSON.RPC.request? item with
    | some (none, _, _) => true
    | _ => false

/-- A pick of `twice`, of the transition `step` whose calls `reader` reads: `session/send`
performed for a line's call, at a batch of notifications whose calls outnumber the requests the
line performs. -/
@[expose]
def sentAgain {σ : Type} (reader : FromValue Method) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → Effect → Bool
  | .received (.ok (.array items)), .perform (.call _) method .. =>
    method == "session/send" && notifies items.toList &&
      decide
        ((tickets (step s (.received (.ok (.array items)))).2).length <
          (Calls reader (.ok (.array items))).length)
  | _, _ => false

/-- An effect, with `request` as the request it performs, when it performs one. -/
@[expose]
def retarget (request : Api.Request) : Effect → Effect
  | .perform asker method _ input client => .perform asker method request input client
  | e => e

/-- A wrong part: what `step` does, but at a batch each request it performs is `request`
(`retarget`). -/
@[expose]
def performsAs {σ : Type} (request : Api.Request) (step : σ → Event → σ × List Effect) (s : σ) :
    Event → σ × List Effect
  | .received (.ok (.array items)) =>
    ((step s (.received (.ok (.array items)))).1,
      (step s (.received (.ok (.array items)))).2.map (retarget request))
  | ev => step s ev

/-- Whether a call is `sessions/unsubscribe`. -/
@[expose]
def Method.unsubscribes : Method → Bool
  | .«sessions/unsubscribe» _ => true
  | _ => false

/-- Whether a call is a control of an attach or a table (`Method.control?`). -/
@[expose]
def Method.controls (m : Method) : Bool := m.control?.isSome

/-- Whether a call is a subscription's request (`Call.subscribes`). -/
@[expose]
def Method.subscribes (m : Method) : Bool := m.call?.any Call.subscribes

/-- A part of wrong parts: what `step` does, but at a line whose one effect is its response, the
response JSON-RPC gives the line, whose calls `reader` reads, with the answers `answers` gives at
`s`, when it gives some. -/
@[expose]
def reanswered {σ : Type} (reader : FromValue Method)
    (answers :
      σ → Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value)))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received read =>
    match (step s (.received read)).2, (answers s read).bind (respondIn reader read) with
    | [.respond _], some response => ((step s (.received read)).1, [.respond response])
    | _, _ => step s (.received read)
  | ev => step s ev

/-- A part of wrong parts, of the calls `reader` reads and of states read as `phase`: `answer` for
each call of a batch at a ready connection, when each is one `each` picks. -/
@[expose]
def batchAnswered {σ : Type} (reader : FromValue Method) (phase : σ → Phase) (each : Method → Bool)
    (answer : Except ExactJSON.RPC.Error Value) (s : σ) :
    Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value))
  | .ok (.array items) =>
    match phase s, Calls reader (.ok (.array items)) with
    | .ready _, m :: ms => if (m :: ms).all each then some ((m :: ms).map fun _ => answer) else none
    | _, _ => none
  | _ => none

/-- A part of wrong parts, of what `serve` reads and writes as JSON, `J`, and of states read as
`phase`, `subscription` and `watching`: the answers of a batch's calls at a ready connection, each
as the calls before it left the connection (`Line.calls`), the first two traded, when it has two. -/
@[expose]
def traded {σ D : Type} (J : Json) (phase : σ → Phase) (subscription : σ → Option Id)
    (watching : σ → Id → Option (Watch D)) (s : σ) :
    Except ExactJSON.ReadError Value → Option (List (Except ExactJSON.RPC.Error Value))
  | .ok (.array items) =>
    match phase s,
      Line.answers J.result (fun _ => (.done, {}))
        (Line.calls J (phase s) none
          { subscription := subscription s, watching := watching s, performed := 0 }
          (Calls J.reader (.ok (.array items))))
        [] with
    | .ready _, first :: second :: rest => some (second :: first :: rest)
    | _, _ => none
  | _ => none

/-- Whether a line is `initialize`, a request of its own. -/
@[expose]
def initializing : Except ExactJSON.ReadError Value → Bool
  | .ok v => (ExactJSON.RPC.request? v).any fun r => r.1.isSome && r.2.1 == "initialize"
  | .error _ => false

/-- A part of wrong parts, of the calls `reader` reads and of states read as `phase`: `unsupported`
for `initialize`, a request of its own, at a ready connection. -/
@[expose]
def initializedAgain {σ : Type} (reader : FromValue Method) (phase : σ → Phase) (s : σ)
    (read : Except ExactJSON.ReadError Value) : Option (List (Except ExactJSON.RPC.Error Value)) :=
  match phase s with
  | .ready _ =>
    if initializing read then some ((Calls reader read).map fun _ => .error unsupported) else none
  | _ => none

/-! ## Wrong openings

The wrong parts of what a subscription's request opens and of what a connection holds: a request
performed where `serve` refuses it and refused where it performs it, a watch of another kind or
mode than its call asks for, and a connection that holds more than it takes. -/

/-- **The request alone on a line**, of what `J` reads: its id, its call, and the command line's
request and standard input the call reads as, when the line is a request with an id whose method
and params `J` reads as a call of the command line; none for any other line. -/
@[expose]
def loneCall? (J : Json) (v : Value) : Option (Id × Call × Api.Request × List UInt8) :=
  match ExactJSON.RPC.request? v with
  | some (some id, method, params) =>
    match J.reader.fromValue? (.table #[(method, params)]) with
    | .ok m =>
      match m.call? with
      | some c =>
        match J.request? c with
        | .ok (request, bytes) => some (id, c, request, bytes)
        | .error _ => none
      | none => none
    | .error _ => none
  | _ => none

/-- A part of wrong parts: what `step` does at `s` hearing `ev`, writing instead what `alt` gives
there, when it gives something. -/
@[expose]
def rewrites {σ : Type} (alt : σ → Event → Option (List Effect))
    (step : σ → Event → σ × List Effect) (s : σ) (ev : Event) : σ × List Effect :=
  ((step s ev).1, (alt s ev).getD (step s ev).2)

/-- A part of wrong parts, of a connection whose calls `J` reads and whose states read as
`phase`: `sessions/subscribe` alone on its line in a ready connection, answered `refused`, its
results `J.result`. -/
@[expose]
def unaskedAt (J : Json) {σ : Type} (phase : σ → Phase) (s : σ) : Event → Option (List Effect)
  | .received (.ok v) =>
    match phase s, loneCall? J v with
    | .ready _, some (id, .subscribe _, _, _) =>
      some [.respond (ExactJSON.RPC.response id (.ok (J.result .refused {})))]
    | _, _ => none
  | _ => none

/-- A part of wrong parts, of a connection whose calls `J` reads, whose states read as `phase` and
whose client is `client`: a request alone on its line in a ready connection, of a call `asks`
picks, performed under its id as its client, when `held` holds of the state and the id. -/
@[expose]
def performedAt (J : Json) {σ : Type} (phase : σ → Phase) (client : σ → String) (asks : Call → Bool)
    (held : σ → Id → Bool) (s : σ) : Event → Option (List Effect)
  | .received (.ok v) =>
    match phase s, loneCall? J v with
    | .ready _, some (id, c, request, bytes) =>
      if asks c && held s id then some [.perform (.stream id) c.method request bytes (client s)]
      else none
    | _, _ => none
  | _ => none

/-- A part of wrong parts, of a connection whose calls `J` reads: hearing a request alone on its
line whose call `alter` rewrites as a method and its params, it holds the state `step` holds of
that request, under the same id, and writes what `step` writes of the line it heard; it steps any
other event as `step` does. -/
@[expose]
def retold (J : Json) {σ : Type} (alter : Call → Option (String × Value))
    (step : σ → Event → σ × List Effect) (s : σ) : Event → σ × List Effect
  | .received (.ok v) =>
    match loneCall? J v with
    | some (id, c, _, _) =>
      match alter c with
      | some (method, params) =>
        ((step s (.received (.ok (request id method params)))).1, (step s (.received (.ok v))).2)
      | none => step s (.received (.ok v))
    | none => step s (.received (.ok v))
  | ev => step s ev

/-- A rewrite of `retold`: `session/screen` as `session/history` of the same session. -/
@[expose]
def Call.historyOfScreen : Call → Option (String × Value)
  | .screen p => some ("session/history", p.json)
  | _ => none

/-- A rewrite of `retold`: a read-only `session/attach` as a writable one of the same session and
command. -/
@[expose]
def Call.writableOfReadOnly : Call → Option (String × Value)
  | .attach p =>
    if p.readOnly?.getD false then
      some ("session/attach", Attaching.json { p with readOnly? := none })
    else none
  | _ => none

/-- A rewrite of `retold`: a writable `session/attach` as a read-only one of the same session and
command. -/
@[expose]
def Call.readOnlyOfWritable : Call → Option (String × Value)
  | .attach p =>
    if p.readOnly?.getD false then none
    else some ("session/attach", Attaching.json { p with readOnly? := some true })
  | _ => none

/-- A part of wrong parts: the watch `w` with its link, when it has one, one whose daemon has yet to
confirm one control more than a link takes, `awaitCap`, each of the request 0. -/
@[expose]
def Watch.overdue {D : Type} (w : Watch D) : Watch D :=
  w.withLink
    (.near { waiting := List.replicate (awaitCap + 1) { asker := .integer 0, keys := false } })

/-! ## Wrong connections

Each kill of a headline over `serve`'s connection changes its transition to a wrong part above. -/

section

variable {W : Session.Wire.Codec}

/-- A wrong connection: one that answers every request object at once with an empty result
(`eager`). -/
@[expose]
def Machine.eager (M : Machine W) : Machine W := { M with step := Serve.eager M.step }

/-- A wrong connection: one that performs every request as the command line (`asCli`). -/
@[expose]
def Machine.asCli (M : Machine W) : Machine W := { M with step := Serve.asCli M.step }

/-- A wrong connection: one whose client is the command line, `cli`, whatever name its client
gave, and that performs a line's requests as it (`linesAsCli`). -/
@[expose]
def Machine.cliNamed (M : Machine W) : Machine W :=
  { M with
    client := fun _ => "cli", step := Serve.linesAsCli M.step }

/-- A wrong connection: one that never leaves its first state (`frozen`). -/
@[expose]
def Machine.frozen (M : Machine W) : Machine W := { M with step := Serve.frozen M.step }

/-- A wrong connection: one that sends an update each time the writer is free (`chatty`). -/
@[expose]
def Machine.chatty (M : Machine W) : Machine W := { M with step := Serve.chatty M.step }

/-- A wrong connection: one that queues each listing's records as an update when it comes
(`queued`). -/
@[expose]
def Machine.queued (M : Machine W) : Machine W := { M with step := Serve.queued M.step }

/-- A wrong connection: one that answers a line that is no JSON text with JSON-RPC's parse error
without its data (`dataless`). -/
@[expose]
def Machine.dataless (M : Machine W) : Machine W := { M with step := Serve.dataless M.step }

/-- A wrong connection: one that answers each value of a batch as a line of its own
(`oneByOne`). -/
@[expose]
def Machine.oneByOne (M : Machine W) : Machine W := { M with step := Serve.oneByOne M.step }

/-- A wrong connection: one that forgets how many lines a watch's look dropped (`uncounted`). -/
@[expose]
def Machine.uncounted (M : Machine W) : Machine W := { M with step := Serve.uncounted M.step }

/-- A wrong connection: one that parts a table as if its session's program left no grid
(`Table.gridless`). -/
@[expose]
def Machine.gridless (M : Machine W) : Machine W := { M with step := Table.gridless M.step }

/-- A wrong connection: one that hands no attach's or table's connection anything
(`unrelayed`). -/
@[expose]
def Machine.unrelayed (M : Machine W) : Machine W := { M with step := Serve.unrelayed M.step }

/-- A wrong connection: one that hands an attach's or a table's connection the keys a
`session/input` names, a read-only one's included (`typesAlways`). -/
@[expose]
def Machine.typesAlways (M : Machine W) : Machine W := { M with step := Serve.typesAlways M.step }

/-- A wrong connection: one whose attach drops what its first read took (`unpainted`). -/
@[expose]
def Machine.unpainted (M : Machine W) : Machine W :=
  { M with step := Serve.unpainted M.watching M.step }

/-- A wrong connection: one that answers each control it forwards to a host `done` at once, its
results `result`, whatever the host answers (`hasty`). -/
@[expose]
def Machine.hasty (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.hasty result M.step }

/-- A wrong connection: one that takes each answer of a host as `done`, its results `result`
(`agreeable`). -/
@[expose]
def Machine.agreeable (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.agreeable result M.step }

/-- A wrong connection: one that answers a local control `done` as it hands it on, its results
`result` (`written`). -/
@[expose]
def Machine.written (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.written result M.step }

/-- A wrong connection: one that answers the controls an `info` in flight covers `done` at any
read, its results `result` (`early`). -/
@[expose]
def Machine.early (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.early M.watching (result .done {}) M.step }

/-- A wrong connection: one that answers `done` the controls an `info` in flight covers that a read
answers, whatever its daemon told it dropped, its results `result` (`dropsConfirmed`). -/
@[expose]
def Machine.dropsConfirmed (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.dropsConfirmed M.watching (result .done {}) M.step }

/-- A wrong connection: one that answers each control of no keys a read answers that its daemon
dropped keys when its daemon told it dropped more since its last answer (`keylessDropped`). -/
@[expose]
def Machine.keylessDropped (M : Machine W) : Machine W :=
  { M with step := Serve.keylessDropped M.watching M.step }

/-- A wrong connection: one that takes an `initialize` once its handshake has begun as a fresh
connection's (`reinitialized`). -/
@[expose]
def Machine.reinitialized (M : Machine W) : Machine W :=
  { M with step := Serve.reinitialized M.init M.phase M.step }

/-- A wrong connection: one that refuses an `initialize` of an unclean client name, read by
`reader`, as an invalid request (`miscoded`). -/
@[expose]
def Machine.miscoded (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.miscoded reader M.phase M.step }

/-- A wrong connection: one that starts as `M` stands once leanvim shook hands, ready before any
client spoke. -/
@[expose]
def Machine.handshakeless (M : Machine W) : Machine W :=
  { M with
    init :=
      reach M.init M.step
        [.received
            (.ok
              (request (.integer 1) "initialize"
                ({ capabilities? := none, clientInfo := { name := "leanvim", version? := none },
                   protocolVersion := protocolVersion } :
                    Initialize).json)),
          .received (.ok (notification "initialized" (.table #[])))] }

/-- A wrong connection: one that welcomes an `initialize` of a version it does not speak, read by
`reader`, under linger's version `linger` and the build `build` (`anyVersion`). -/
@[expose]
def Machine.anyVersion (M : Machine W) (reader : FromValue Method) (linger : String)
    (build : Nat) : Machine W :=
  { M with step := Serve.anyVersion reader linger build M.phase M.step }

/-- A wrong connection: one that takes an `initialize` of a version it does not speak, read by
`reader`, as one of its own version (`ownVersion`). -/
@[expose]
def Machine.ownVersion (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.ownVersion reader M.phase M.step }

/-- A wrong connection: one that is ready as soon as it negotiates its handshake (`selfReady`). -/
@[expose]
def Machine.selfReady (M : Machine W) : Machine W :=
  { M with step := Serve.selfReady M.phase M.step }

/-- A wrong connection: one that takes a notification of `method` as a request of it whose id is
`null` (`nullId`). -/
@[expose]
def Machine.nullId (M : Machine W) (method : String) : Machine W :=
  { M with step := Serve.nullId method M.step }

/-- A wrong connection: one that answers `sessions/subscribe` as `sessions/list` (`listOnce`). -/
@[expose]
def Machine.listOnce (M : Machine W) : Machine W := { M with step := Serve.listOnce M.step }

/-- A wrong connection: one that answers `sessions/unsubscribe` of its subscription to the sessions
`done`, its results `result`, and leaves the subscription open (`unclosed`). -/
@[expose]
def Machine.unclosed (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.unclosed M.subscription M.watching (result .done {}) M.step }

/-- A wrong connection: one that answers `sessions/unsubscribe` of an attach, a table or a watch
`done`, its results `result`, and keeps it (`kept`). -/
@[expose]
def Machine.kept (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.kept M.subscription M.watching (result .done {}) M.step }

/-- A wrong connection: one that relays each control that awaits its daemon under the id of what it
controls (`misasked`). -/
@[expose]
def Machine.misasked (M : Machine W) : Machine W := { M with step := Serve.misasked M.step }

/-- A wrong connection: one that performs no request under a ticket, refusing each call of a line
that would perform one, read by `reader` (`asksNone`). -/
@[expose]
def Machine.asksNone (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.asksNone reader M.step }

/-- A wrong connection: one that opens no watch, answering each request that would open one
`refused`, its results `result` (`watchesNone`). -/
@[expose]
def Machine.watchesNone (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.watchesNone result M.watching M.step }

/-- A wrong connection: one that holds a watch of a screen, asked for, under every id, more than
`maxWatches`. -/
@[expose]
def Machine.unbounded (M : Machine W) : Machine W :=
  { M with watching := fun _ _ => some (.asked false) }

/-- A wrong connection: one whose every attach or table open awaits its daemon's confirmation of
one control more than its link takes (`Watch.overdue`). -/
@[expose]
def Machine.overdue (M : Machine W) : Machine W :=
  { M with watching := fun s id => (M.watching s id).map Watch.overdue }

/-- A wrong connection: one that answers `sessions/subscribe` alone on its line in a ready
connection `refused`, of what `J` reads, though it holds the state `M` holds (`unaskedAt`). -/
@[expose]
def Machine.unasked (M : Machine W) (J : Json) : Machine W :=
  { M with step := rewrites (unaskedAt J M.phase) M.step }

/-- A wrong connection: one that performs a watch's request alone on its line in a ready
connection that holds no subscription and no watch under its id, of what `J` reads, past
`maxWatches` too, though it holds the state `M` holds (`performedAt`). -/
@[expose]
def Machine.overflowing (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client Call.watches fun s id =>
          decide (M.subscription s ≠ some id) && (M.watching s id).isNone)
        M.step }

/-- A wrong connection: one that performs a watch's request alone on its line in a ready
connection under the id of a watch it holds, of what `J` reads, though it holds the state `M`
holds (`performedAt`). -/
@[expose]
def Machine.rewatching (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client Call.watches fun s id => (M.watching s id).isSome)
        M.step }

/-- A wrong connection: one that performs a watch's request alone on its line in a ready
connection under the id of the subscription it holds, of what `J` reads, though it holds the state
`M` holds (`performedAt`). -/
@[expose]
def Machine.shadowing (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client Call.watches fun s id =>
          decide (M.subscription s = some id))
        M.step }

/-- A wrong connection: one that performs `sessions/subscribe` alone on its line in a ready
connection under the id of a watch it holds, of what `J` reads, though it holds the state `M` holds
(`performedAt`). -/
@[expose]
def Machine.subscribingOverWatch (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client (· == .subscribe {}) fun s id => (M.watching s id).isSome)
        M.step }

/-- A wrong connection: one that performs `sessions/subscribe` alone on its line in a ready
connection while it holds a subscription, of what `J` reads, though it holds the state `M` holds
(`performedAt`). -/
@[expose]
def Machine.resubscribing (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      rewrites
        (performedAt J M.phase M.client (· == .subscribe {}) fun s _ => (M.subscription s).isSome)
        M.step }

/-- A wrong connection: one whose `session/screen` opens a watch of the session's history, of what
`J` reads, writing what `M` writes of the screen's request (`retold`). -/
@[expose]
def Machine.screenAsHistory (M : Machine W) (J : Json) : Machine W :=
  { M with step := retold J Call.historyOfScreen M.step }

/-- A wrong connection: one whose read-only `session/attach` opens a writable attach, of what `J`
reads, so that keys typed into it reach the session's program, writing what `M` writes of the
read-only request (`retold`). -/
@[expose]
def Machine.escalating (M : Machine W) (J : Json) : Machine W :=
  { M with step := retold J Call.writableOfReadOnly M.step }

/-- A wrong connection: one whose writable `session/attach` opens a read-only attach, of what `J`
reads, writing what `M` writes of the writable request (`retold`). -/
@[expose]
def Machine.deescalating (M : Machine W) (J : Json) : Machine W :=
  { M with step := retold J Call.readOnlyOfWritable M.step }

/-- A wrong connection: one that is never ready, ignoring the client's `initialized`
(`neverReady`). -/
@[expose]
def Machine.neverReady (M : Machine W) : Machine W :=
  { M with step := Serve.neverReady M.phase M.step }

/-- A wrong connection: one whose detach of a watch it holds, of a call read by `reader`, ends
nothing (`detachKept`). -/
@[expose]
def Machine.detachKept (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.detachKept reader M.watching M.step }

/-- A wrong connection: one whose unsubscribe of a watch it holds, of a call read by `reader`, ends
nothing (`unsubscribeKept`). -/
@[expose]
def Machine.unsubscribeKept (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.unsubscribeKept reader M.watching M.step }

/-- A wrong connection: one that answers no subscription's request at a line but a detach
(`unsubscribedUnanswered`). -/
@[expose]
def Machine.unsubscribedUnanswered (M : Machine W) : Machine W :=
  { M with step := Serve.unsubscribedUnanswered M.step }

/-- A wrong connection: one that answers no control a link awaits at a line but a detach
(`unsubscribedUnsettled`). -/
@[expose]
def Machine.unsubscribedUnsettled (M : Machine W) : Machine W :=
  { M with step := Serve.unsubscribedUnsettled M.step }

/-- A wrong connection: one that never answers a subscription's request (`unanswered`). -/
@[expose]
def Machine.unanswered (M : Machine W) : Machine W := { M with step := Serve.unanswered M.step }

/-- A wrong connection: one whose sessions table never opens (`unopened`). -/
@[expose]
def Machine.unopened (M : Machine W) : Machine W := { M with step := Serve.unopened M.step }

/-- A wrong connection: one that relays and forwards nothing that awaits no confirmation
(`unnoted`). -/
@[expose]
def Machine.unnoted (M : Machine W) : Machine W := { M with step := Serve.unnoted M.step }

/-- A wrong connection: one that steps as `M` does, but whose states read as having told their
subscriber no records. -/
@[expose]
def Machine.toldless (M : Machine W) : Machine W := { M with told := fun _ => none }

/-- A wrong connection: one that steps as `M` does, but whose states read as holding no latest
records. -/
@[expose]
def Machine.latestless (M : Machine W) : Machine W := { M with latest := fun _ => none }

/-- A wrong connection: one that keeps its state on the occasion `o` of a watch of the kind `k`
(`keepsOn`). -/
@[expose]
def Machine.keepsOn (o : Watch.Occasion) (k : Watch.Kind) (M : Machine W) : Machine W :=
  { M with step := Serve.keepsOn o k M.watching M.step }

/-- A wrong connection: one that sends at a look at a watch of the kind `k` what a free writer
would send after it (`lookSends`). -/
@[expose]
def Machine.lookSends (k : Watch.Kind) (M : Machine W) : Machine W :=
  { M with step := Serve.lookSends k M.watching M.step }

/-- A wrong connection: one that holds after a look at a watch of the kind `k` the state a free
writer would leave after it (`lookFlushes`). -/
@[expose]
def Machine.lookFlushes (k : Watch.Kind) (M : Machine W) : Machine W :=
  { M with step := Serve.lookFlushes k M.watching M.step }

/-- A wrong connection: one that sends nothing on the occasion `o` of a watch of the kind `k`
(`mutesOn`). -/
@[expose]
def Machine.mutesOn (o : Watch.Occasion) (k : Watch.Kind) (M : Machine W) : Machine W :=
  { M with step := Serve.mutesOn o k M.watching M.step }

/-- A wrong connection: one that answers a watch's request on the occasion `o` of a watch of the
kind `k`, its results `result` (`answersOn`). -/
@[expose]
def Machine.answersOn (o : Watch.Occasion) (k : Watch.Kind) (M : Machine W)
    (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.answersOn o k M.watching result M.step }

/-- A wrong connection: one that answers a history's first look with what a screen's shows, its
results `result` (`historyShown`). -/
@[expose]
def Machine.historyShown (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.historyShown M.watching result M.step }

/-- A wrong connection: one that answers a screen's first look with a result that shows nothing,
its results `result` (`screenUnshown`). -/
@[expose]
def Machine.screenUnshown (M : Machine W) (result : Api.Found → Shows → Value) : Machine W :=
  { M with step := Serve.screenUnshown M.watching result M.step }

/-- A wrong connection: one that sends a history nothing while no line waits for it
(`dropsUnsent`). -/
@[expose]
def Machine.dropsUnsent (M : Machine W) : Machine W :=
  { M with step := Serve.dropsUnsent M.watching M.step }

/-- A wrong connection: one that sends the subscriber of an attach that never opened an update
when it ends (`unopenedUpdate`). -/
@[expose]
def Machine.unopenedUpdate (M : Machine W) : Machine W :=
  { M with step := Serve.unopenedUpdate M.watching M.step }

/-- A wrong connection: one that takes a read that breaks an attach's framing as a read of no
bytes (`framingIgnored`). -/
@[expose]
def Machine.framingIgnored (M : Machine W) : Machine W :=
  { M with step := Serve.framingIgnored M.watching W.feed W.failed M.step }

/-- A wrong connection: one that sends no notification of a read (`silentReads`). -/
@[expose]
def Machine.silentReads (M : Machine W) : Machine W := { M with step := Serve.silentReads M.step }

/-- A wrong connection: one that sends a read's notifications before the answers to the controls it
confirms (`notifiesFirst`). -/
@[expose]
def Machine.notifiesFirst (M : Machine W) : Machine W :=
  { M with step := Serve.notifiesFirst M.step }

/-- A wrong connection: one that drops a read while bytes wait for the attach's subscriber
(`lossy`). -/
@[expose]
def Machine.lossy (M : Machine W) : Machine W := { M with step := Serve.lossy M.watching M.step }

/-- A wrong connection: one that sends an attach's subscriber an update of no bytes
(`emptyOutput`). -/
@[expose]
def Machine.emptyOutput (M : Machine W) : Machine W :=
  { M with step := Serve.emptyOutput M.watching M.step }

/-- A wrong connection: one whose free writer sends nothing (`holdsUpdates`). -/
@[expose]
def Machine.holdsUpdates (M : Machine W) : Machine W :=
  { M with step := Serve.holdsUpdates M.step }

/-- A wrong connection: one that ends each watch as though its request had said nothing
(`unsaid`). -/
@[expose]
def Machine.unsaid (M : Machine W) : Machine W := { M with step := Serve.unsaid M.step }

/-- A wrong connection: one that ends each watch whose session ended without how it ended
(`unrecorded`). -/
@[expose]
def Machine.unrecorded (M : Machine W) : Machine W := { M with step := Serve.unrecorded M.step }

/-- A wrong connection: one whose stream updates at a read say that the attach ended as `refusal`
says (`endsRefused`). -/
@[expose]
def Machine.endsRefused (refusal : Value) (M : Machine W) : Machine W :=
  { M with step := Serve.endsRefused refusal M.step }

/-- A wrong connection: one that sends a screen's subscriber an update of no change
(`chattyScreen`). -/
@[expose]
def Machine.chattyScreen (M : Machine W) : Machine W :=
  { M with step := Serve.chattyScreen M.watching M.step }

/-- A wrong connection: one that takes `session/table` for `session/attach` (`tableAsAttach`). -/
@[expose]
def Machine.tableAsAttach (M : Machine W) : Machine W :=
  { M with step := Serve.tableAsAttach M.step }

/-- A wrong connection: one that takes a parting that carries a grid as a look at it
(`partedLook`). -/
@[expose]
def Machine.partedLook (M : Machine W) : Machine W := { M with step := Serve.partedLook M.step }

/-- A wrong connection: one that answers no control when a read breaks a table's framing
(`breakUnsettled`). -/
@[expose]
def Machine.breakUnsettled (M : Machine W) : Machine W :=
  { M with step := Serve.breakUnsettled M.watching W.feed W.failed M.step }

/-- A wrong connection: one that takes a read that breaks a table's framing as a read of no bytes
(`tableFramingIgnored`). -/
@[expose]
def Machine.tableFramingIgnored (M : Machine W) : Machine W :=
  { M with step := Serve.tableFramingIgnored M.watching W.feed W.failed M.step }

/-- A wrong connection: one that takes a parting that carries no grid as one of the grid the
table's subscriber holds (`partedToTold`). -/
@[expose]
def Machine.partedToTold (M : Machine W) : Machine W :=
  { M with step := Serve.partedToTold M.watching M.step }

/-- A wrong connection: one that takes a parting that carries no grid for its watch's end
(`partedEnds`). -/
@[expose]
def Machine.partedEnds (M : Machine W) : Machine W := { M with step := Serve.partedEnds M.step }

/-- A wrong connection: one that takes the target of a request the opener `a` picks for a session
of this host (`hostless`). -/
@[expose]
def Machine.hostless (a : Watch.Opener) (M : Machine W) : Machine W :=
  { M with step := Serve.hostless a M.step }

/-- A wrong connection: one that closes its subscription once it told its subscriber
(`tellsOnce`). -/
@[expose]
def Machine.tellsOnce (M : Machine W) : Machine W :=
  { M with step := Serve.tellsOnce M.subscription M.step }

/-- A wrong connection: one that keeps its state as it tells its subscriber (`retells`). -/
@[expose]
def Machine.retells (M : Machine W) : Machine W := { M with step := Serve.retells M.step }

/-- A wrong connection: one that forgets the latest records once it told its subscriber
(`forgetsLatest`). -/
@[expose]
def Machine.forgetsLatest (M : Machine W) : Machine W :=
  { M with step := Serve.forgetsLatest M.step }

/-- A wrong connection: one that sends the records of the sessions table's opening as an update
(`openingNotifies`). -/
@[expose]
def Machine.openingNotifies (M : Machine W) : Machine W :=
  { M with step := Serve.openingNotifies M.step }

/-- A wrong connection: one that takes no opening once it told its subscriber records
(`opensOnce`). -/
@[expose]
def Machine.opensOnce (M : Machine W) : Machine W :=
  { M with step := Serve.opensOnce M.told M.step }

/-- A wrong connection: one that forgets the latest records once the sessions table opens
(`openedEmpty`). -/
@[expose]
def Machine.openedEmpty (M : Machine W) : Machine W := { M with step := Serve.openedEmpty M.step }

/-- A wrong connection: one that closes its subscription when a listing finds no records
(`closesWhenEmpty`). -/
@[expose]
def Machine.closesWhenEmpty (M : Machine W) : Machine W :=
  { M with step := Serve.closesWhenEmpty M.subscription M.step }

/-- A wrong connection: one that forgets its sessions table each time a request performed for a
line's call answers (`forgetsOnAnswer`). -/
@[expose]
def Machine.forgetsOnAnswer (M : Machine W) : Machine W :=
  { M with step := Serve.forgetsOnAnswer M.subscription M.step }

/-- A wrong connection: one that takes a listing's records as told (`sampledTold`). -/
@[expose]
def Machine.sampledTold (M : Machine W) : Machine W := { M with step := Serve.sampledTold M.step }

/-- A wrong connection: one that takes no listing after the sessions table's opening
(`firstListingOnly`). -/
@[expose]
def Machine.firstListingOnly (M : Machine W) : Machine W :=
  { M with step := Serve.firstListingOnly M.step }

/-- A wrong connection: one that reads as subscribed under the id 0 until it is ready, and at the
event that makes it ready subscribes under 0 of its own (`subscribeRequest`), sending nothing of it
(`atReady`). -/
@[expose]
def Machine.subscribedAtStart (M : Machine W) : Machine W :=
  { M with
    subscription := fun s =>
      match M.phase s with
      | .ready _ => M.subscription s
      | _ => some (.integer 0)
    step := atReady M.phase (subscribeRequest (.integer 0)) M.step }

/-- A wrong connection: one that reads as holding the watch 0 of a screen, asked for, until it is
ready, and at the event that makes it ready asks for it of its own (`screenRequest`), sending
nothing of it (`atReady`). -/
@[expose]
def Machine.watchedAtStart (M : Machine W) : Machine W :=
  { M with
    watching := fun s id =>
      match M.phase s with
      | .ready _ => M.watching s id
      | _ => if id = .integer 0 then some (.asked false) else M.watching s id
    step := atReady M.phase (screenRequest (.integer 0)) M.step }

/-- A wrong connection: `M`'s states, each with a flag, up in the first state and down from the
first event that changes the subscription, and while it is up it reads as having told its
subscriber no records, `some []`, when `emptyTold`, and as holding no records as the latest,
`some []`, when `emptyLatest`. -/
@[expose]
def Machine.flagged (M : Machine W) (emptyTold emptyLatest : Bool) : Machine W where
  State := M.State × Bool
  init := (M.init, true)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := if emptyTold && s.2 then some [] else M.told s.1
  latest s := if emptyLatest && s.2 then some [] else M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  step s ev :=
    (((M.step s.1 ev).1, s.2 && decide (M.subscription (M.step s.1 ev).1 = M.subscription s.1)),
      (M.step s.1 ev).2)

/-- A wrong connection: one that reads as having told its subscriber no records from its first
state until its subscription first changes (`Machine.flagged`). -/
@[expose]
def Machine.toldAtStart (M : Machine W) : Machine W := M.flagged true false

/-- A wrong connection: one that reads as holding no records as the latest from its first state
until its subscription first changes (`Machine.flagged`). -/
@[expose]
def Machine.latestAtStart (M : Machine W) : Machine W := M.flagged false true

/-- A wrong connection: one that, opening a subscription, takes it as having told no records before
its listing has come (`toldOnOpen`). -/
@[expose]
def Machine.toldOnOpen (M : Machine W) : Machine W :=
  { M with step := Serve.toldOnOpen M.subscription M.step }

/-- A wrong connection: one that ends the watch 2 each time a request performed for a line's call
answers, sending nothing of it (`dropsOnAnswer`). -/
@[expose]
def Machine.dropsWatchOnAnswer (M : Machine W) : Machine W :=
  { M with step := dropsOnAnswer M.step }

/-- The connection `M`, writing also the effects `extra` gives at the writer's being free and at a
listing, in a ready connection that told its subscriber nothing (`addsUntold`). -/
@[expose]
def Machine.withUntold (M : Machine W) (extra : M.State → Event → List Effect) : Machine W :=
  { M with step := addsUntold M.phase M.told extra M.step }

/-- A wrong connection: one that sends an empty `sessions/changed` when the writer is free before
it told its subscriber anything (`writesUntold`). -/
@[expose]
def Machine.writesUntold (M : Machine W) : Machine W :=
  M.withUntold (Serve.writesUntold M.subscription)

/-- A wrong connection: one that sends a listing's records as `sessions/changed` before it told its
subscriber anything (`samplesLoud`). -/
@[expose]
def Machine.samplesLoud (M : Machine W) : Machine W :=
  M.withUntold (Serve.samplesLoud M.subscription)

/-- A wrong connection: one that answers the request 0 `null` when the writer is free before it
told its subscriber anything (`answersFree`). -/
@[expose]
def Machine.answersFree (M : Machine W) : Machine W := M.withUntold fun _ => Serve.answersFree

/-- A wrong connection: one that performs `kill` of the name `""` under the ticket 0 when the writer
is free before it told its subscriber anything (`performsFree`). -/
@[expose]
def Machine.performsFree (M : Machine W) : Machine W := M.withUntold (Serve.performsFree M.client)

/-- A wrong connection: one that sends the screen watch 2's latest look whole when the writer is
free before it told its subscriber anything (`screensFree`). -/
@[expose]
def Machine.screensFree (M : Machine W) : Machine W := M.withUntold (Serve.screensFree M.watching)

/-- A wrong connection: one that writes the line `null` when the writer is free before it told its
subscriber anything (`respondsFree`). -/
@[expose]
def Machine.respondsFree (M : Machine W) : Machine W := M.withUntold fun _ => Serve.respondsFree

/-- A wrong connection: one that answers every control the watch 2's link awaits when the writer is
free before it told its subscriber anything (`repliesFree`). -/
@[expose]
def Machine.repliesFree (M : Machine W) : Machine W := M.withUntold (Serve.repliesFree M.watching)

/-- A wrong connection: one that relays a size of 80 by 24 to the watch 2 when the writer is free
before it told its subscriber anything (`relaysFree`). -/
@[expose]
def Machine.relaysFree (M : Machine W) : Machine W := M.withUntold (Serve.relaysFree M.watching)

/-- The connection `M`, writing also the effects `extra` gives at each event (`addsAt`). -/
@[expose]
def Machine.addsAt (M : Machine W) (extra : M.State → Event → List Effect) : Machine W :=
  { M with step := Serve.addsAt extra M.step }

/-- A wrong connection: one that answers an open screen again at its end (`answersEnd`). -/
@[expose]
def Machine.answersEnd (M : Machine W) : Machine W :=
  M.addsAt (Serve.answersEnd M.phase M.watching)

/-- A wrong connection: one that answers an attach asked for at a screen's look (`answersLook`). -/
@[expose]
def Machine.answersLook (M : Machine W) : Machine W :=
  M.addsAt (Serve.answersLook M.phase M.watching)

/-- A wrong connection: one that sends an open history's update at a read (`notifiesRead`). -/
@[expose]
def Machine.notifiesRead (M : Machine W) : Machine W :=
  M.addsAt (Serve.notifiesRead M.phase M.watching)

/-- A wrong connection, of calls `reader` reads: one that answers a screen or a history asked for
at its `session/detach` (`answersDetach`). -/
@[expose]
def Machine.answersDetach (M : Machine W) (reader : FromValue Method) : Machine W :=
  M.addsAt (Serve.answersDetach reader M.phase M.watching)

/-- A wrong connection: one that relays again, at a line, the first messages it relays for no
control (`relayedAlone`). -/
@[expose]
def Machine.relaysTwice (M : Machine W) : Machine W :=
  { M with step := Serve.twice Serve.relayedAlone M.step }

/-- A wrong connection: one that writes again, at `sessions/unsubscribe`, the first answer to a
subscription's request it writes (`answeredUnsubscribing`). -/
@[expose]
def Machine.answersUnsubscribeTwice (M : Machine W) : Machine W :=
  { M with step := Serve.twice Serve.answeredUnsubscribing M.step }

/-- A wrong connection: one that answers again, at `sessions/unsubscribe`, the first control it
answers (`repliedUnsubscribing`). -/
@[expose]
def Machine.settlesTwice (M : Machine W) : Machine W :=
  { M with step := Serve.twice Serve.repliedUnsubscribing M.step }

/-- A wrong connection: one that writes again, at the end of a watch asked for, the first answer
it writes (`answeredAsked`). -/
@[expose]
def Machine.endsAskedTwice (M : Machine W) : Machine W :=
  { M with step := Serve.twice (Serve.answeredAsked M.watching) M.step }

/-- A wrong connection: one that sends again, at the end of a screen or a history open, the first
notification it sends (`closedOpen`). -/
@[expose]
def Machine.closesTwice (M : Machine W) : Machine W :=
  { M with step := Serve.twice (Serve.closedOpen M.watching) M.step }

/-- A wrong connection: one that performs again, at a line, the first `sessions/subscribe` it
performs (`subscribedAgain`). -/
@[expose]
def Machine.subscribesTwice (M : Machine W) : Machine W :=
  { M with step := Serve.twice Serve.subscribedAgain M.step }

/-- A wrong connection, whose calls `reader` reads: one that performs again the first
`session/send` it performs for a batch of notifications whose calls outnumber the requests it
performs (`sentAgain`). -/
@[expose]
def Machine.sendsTwice (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.twice (Serve.sentAgain reader M.step) M.step }

/-- A wrong connection: one that performs at a batch each request it performs as `request`
(`performsAs`). -/
@[expose]
def Machine.performsAs (M : Machine W) (request : Api.Request) : Machine W :=
  { M with step := Serve.performsAs request M.step }

/-- A wrong connection, of what `serve` reads and writes as JSON, `J`: one that answers each of
the first two calls of a batch with the other's answer (`traded`). -/
@[expose]
def Machine.traded (M : Machine W) (J : Json) : Machine W :=
  { M with
    step := Serve.reanswered J.reader (Serve.traded J M.phase M.subscription M.watching) M.step }

/-- A wrong connection, of what `serve` reads and writes as JSON, `J`: one that answers `done`
each `sessions/unsubscribe` of a batch of them, whatever it names (`batchAnswered`). -/
@[expose]
def Machine.unsubscribedDone (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      Serve.reanswered J.reader
        (Serve.batchAnswered J.reader M.phase Method.unsubscribes (.ok (J.result .done {})))
        M.step }

/-- A wrong connection, of what `serve` reads and writes as JSON, `J`: one that answers `done`
each control of a batch of them, which a batch may not hold (`batchAnswered`). -/
@[expose]
def Machine.controlsDone (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      Serve.reanswered J.reader
        (Serve.batchAnswered J.reader M.phase Method.controls (.ok (J.result .done {}))) M.step }

/-- A wrong connection, whose calls `reader` reads: one that answers `initialize`, a request of
its own, at a ready connection with `unsupported` (`initializedAgain`). -/
@[expose]
def Machine.unsupportedAgain (M : Machine W) (reader : FromValue Method) : Machine W :=
  { M with step := Serve.reanswered reader (Serve.initializedAgain reader M.phase) M.step }

/-- A wrong connection, of what `serve` reads and writes as JSON, `J`: one that answers each
subscription's request of a batch of them with the `refused` result, as it answers one alone that
opened nothing (`batchAnswered`). -/
@[expose]
def Machine.asAlone (M : Machine W) (J : Json) : Machine W :=
  { M with
    step :=
      Serve.reanswered J.reader
        (Serve.batchAnswered J.reader M.phase Method.subscribes (.ok (J.result .refused {})))
        M.step }

/-- The turns `ts` with `t` first when they hold it: the order of a writer that takes `t`'s update
before every other. -/
@[expose]
def foremost (t : Turn) (ts : List Turn) : List Turn := if t ∈ ts then t :: ts.erase t else ts

/-- A wrong connection: one whose writer finds no update due. -/
@[expose]
def Machine.unqueued (M : Machine W) : Machine W := { M with turns := fun _ => [] }

/-- A wrong connection: one whose writer takes the update of the watch `a` before every other, as a
writer that seeks the first watch due among those it holds, the oldest first, does (`foremost`). -/
@[expose]
def Machine.favouring (a : Id) (M : Machine W) : Machine W :=
  { M with turns := fun s => foremost (.watch a) (M.turns s) }

/-- A wrong connection: one whose writer takes the sessions table's update before any watch's
(`foremost`). -/
@[expose]
def Machine.tableFirst (M : Machine W) : Machine W :=
  { M with turns := fun s => foremost .table (M.turns s) }

/-- A wrong connection: one whose writer takes the update that came last first. -/
@[expose]
def Machine.newestFirst (M : Machine W) : Machine W :=
  { M with turns := fun s => (M.turns s).reverse }

/-- A wrong connection: one that gives each update two turns. -/
@[expose]
def Machine.repeated (M : Machine W) : Machine W :=
  { M with turns := fun s => M.turns s ++ M.turns s }

/-- A wrong connection: one whose writer takes the sessions table's update, after the others, at
every turn while a subscription is open, whether the update is due or not. -/
@[expose]
def Machine.alwaysTable (M : Machine W) : Machine W :=
  { M with
    turns := fun s =>
      if (M.subscription s).isSome ∧ Turn.table ∉ M.turns s then M.turns s ++ [.table]
      else M.turns s }

/-- A wrong connection: one whose writer takes, after the others, the update of the watch with id
`id`, whether it holds that watch or not. -/
@[expose]
def Machine.ghost (id : Id) (M : Machine W) : Machine W :=
  { M with turns := fun s => M.turns s ++ [.watch id] }

/-- A wrong connection: one that reads as waiting on no line, as an executor that counts no request
in flight would. -/
@[expose]
def Machine.unlined (M : Machine W) : Machine W := { M with lines := fun _ => [] }

/-- A wrong connection: one that reads each ticket its lines wait on twice. -/
@[expose]
def Machine.doubled (M : Machine W) : Machine W :=
  { M with lines := fun s => (M.lines s).map fun line => line ++ line }

/-- A wrong connection: one that answers a ticket and still waits on it, keeping its state at each
answer of a request performed for a line's call. -/
@[expose]
def Machine.unerased (M : Machine W) : Machine W :=
  { M with
    step := fun s ev =>
      match ev with
      | .answered (.call _) .. => (s, (M.step s ev).2)
      | _ => M.step s ev }

/-- A part of wrong parts, of a connection whose states read as the tickets its lines wait on,
`lines`: an answer of a ticket no line waits on, answered with a response holding `null`. -/
@[expose]
def reanswerAt {σ : Type} (lines : σ → List (List Nat)) (s : σ) : Event → Option (List Effect)
  | .answered (.call ticket) .. =>
    if ticket ∈ (lines s).flatten then none else some [.respond .null]
  | _ => none

/-- A wrong connection: one that answers a ticket no line waits on, as one that kept a line it
answered would answer it again (`reanswerAt`). -/
@[expose]
def Machine.reanswering (M : Machine W) : Machine W :=
  { M with step := rewrites (reanswerAt M.lines) M.step }

/-- A wrong connection: one that, once its writer was free, reads as waiting on no line, as an
executor that clears its count of the requests in flight when it writes would. -/
@[expose]
def Machine.forgetful (M : Machine W) : Machine W where
  State := M.State × Bool
  init := (M.init, false)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := if s.2 then [] else M.lines s.1
  listings s := M.listings s.1
  step s ev :=
    (((M.step s.1 ev).1,
        s.2 ||
          match ev with
          | .writable => true
          | _ => false),
      (M.step s.1 ev).2)

/-- A wrong connection: one that, once its input ended, reads as waiting on no line, as an executor
that clears its count of the requests in flight at its input's end, and exits, would. -/
@[expose]
def Machine.forgetfulAtEnd (M : Machine W) : Machine W where
  State := M.State × Bool
  init := (M.init, false)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := if s.2 then [] else M.lines s.1
  listings s := M.listings s.1
  step s ev :=
    (((M.step s.1 ev).1,
        s.2 ||
          match ev with
          | .ended => true
          | _ => false),
      (M.step s.1 ev).2)

/-- A wrong connection: one that writes nothing once its input ended, as one that exits at its
input's end, before the requests its lines performed answer, would. -/
@[expose]
def Machine.exitsAtEnd (M : Machine W) : Machine W where
  State := M.State × Bool
  init := (M.init, false)
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  step s ev :=
    (((M.step s.1 ev).1,
        s.2 ||
          match ev with
          | .ended => true
          | _ => false),
      if s.2 then [] else (M.step s.1 ev).2)

/-- A wrong connection: one that answers a subscription's listing and still waits on it, keeping its
state at each answer of `sessions/subscribe`'s request. -/
@[expose]
def Machine.relisting (M : Machine W) : Machine W :=
  { M with
    step := fun s ev =>
      match ev with
      | .answered (.stream _) .. => (s, (M.step s ev).2)
      | _ => M.step s ev }

/-- A part of wrong parts, of a connection whose states read as the listings its subscriptions wait
on, `listings`: an answer of a listing no subscription waits on, answered with `null`. -/
@[expose]
def unlistedAt {σ : Type} (listings : σ → List Id) (s : σ) : Event → Option (List Effect)
  | .answered (.stream id) .. => if id ∈ listings s then none else some [.answer id .null]
  | _ => none

/-- A wrong connection: one that answers the listing of a subscription it does not wait on
(`unlistedAt`), as one that answered every subscription's request whenever it came would. -/
@[expose]
def Machine.unlisted (M : Machine W) : Machine W :=
  { M with step := rewrites (unlistedAt M.listings) M.step }

/-- A wrong connection: one that holds the tickets of the requests its lines performed, a line adding
its own and an answer keeping them, forgets them all at any other event, a turn of its writer's, a
listing, a look or a read, and writes nothing at the answer of a ticket it forgot, as one that
dropped a line waiting on a slow request once anything else happened would. -/
@[expose]
def Machine.forgetsAmid (M : Machine W) : Machine W where
  State := M.State × List Nat
  init := (M.init, [])
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  step s ev :=
    (((M.step s.1 ev).1,
        match ev with
        | .received _ => s.2 ++ tickets (M.step s.1 ev).2
        | .answered .. => s.2
        | _ => []),
      match ev with
      | .answered (.call ticket) .. => if ticket ∈ s.2 then (M.step s.1 ev).2 else []
      | _ => (M.step s.1 ev).2)

/-- A wrong connection: one that holds the tickets of the requests its latest line performed alone,
a line that performs requests forgetting every earlier line's, and writes nothing at the answer of a
ticket it forgot, as one that answered only the last of the lines a client pipelined would. -/
@[expose]
def Machine.unpipelined (M : Machine W) : Machine W where
  State := M.State × List Nat
  init := (M.init, [])
  phase s := M.phase s.1
  subscription s := M.subscription s.1
  told s := M.told s.1
  latest s := M.latest s.1
  watching s := M.watching s.1
  turns s := M.turns s.1
  client s := M.client s.1
  lines s := M.lines s.1
  listings s := M.listings s.1
  step s ev :=
    (((M.step s.1 ev).1,
        match ev with
        | .received _ =>
          if tickets (M.step s.1 ev).2 = [] then s.2 else tickets (M.step s.1 ev).2
        | _ => s.2),
      match ev with
      | .answered (.call ticket) .. => if ticket ∈ s.2 then (M.step s.1 ev).2 else []
      | _ => (M.step s.1 ev).2)

end

/-- A wrong part: a reading that takes request 2's result as `done`, listing no records, when its
`answer` says so, whatever request 1 got, and reads any other answer as silent. -/
@[expose]
def Remote.unshaken (messages : List Value) (_ : UInt32) : Remote.Heard :=
  match (Remote.answerOf messages 2 "result").bind (member? "answer") with
  | some (.string "done") => .answered .done { records? := some [] }
  | _ => .silent

/-- A wrong remote client: one that reads request 2's result as `done`, listing no records, when its
`answer` says so, whatever request 1 got (`Remote.unshaken`). -/
@[expose]
def RemoteClient.unshaken (R : RemoteClient) : RemoteClient := { R with heard := Remote.unshaken }

/-- A wrong part: a message with its `method` left out, as a reader that never looks for one sees
it, so that a request that holds a `result` reads as a response. -/
@[expose]
def Remote.methodless : Value → Value
  | .table members => .table (members.filter fun member => member.1 != "method")
  | message => message

/-- A wrong remote client: one that reads what a host's `serve` wrote with each message's `method`
left out (`Remote.methodless`). -/
@[expose]
def RemoteClient.methodless (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (messages.map Remote.methodless) }

/-- A wrong part: a message whose `jsonrpc` is `"2.0"`, whatever it was, as a reader that takes
every message for JSON-RPC 2.0's sees it. -/
@[expose]
def Remote.stamped : Value → Value
  | .table members =>
    .table ((members.filter fun member => member.1 != "jsonrpc").push ("jsonrpc", .string "2.0"))
  | message => message

/-- A wrong remote client: one that reads what a host's `serve` wrote as JSON-RPC 2.0's, each
message's `jsonrpc` taken as `"2.0"` (`Remote.stamped`). -/
@[expose]
def RemoteClient.stamped (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (messages.map Remote.stamped) }

/-- A wrong part: a message that holds a `result` with its `error` left out, as a reader that looks
for a result first sees it. -/
@[expose]
def Remote.errorless : Value → Value
  | .table members =>
    if (members.toList.lookup "result").isSome then
      .table (members.filter fun member => member.1 != "error")
    else .table members
  | message => message

/-- A wrong remote client: one that reads a message that holds both a `result` and an `error` as
its result (`Remote.errorless`). -/
@[expose]
def RemoteClient.errorless (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (messages.map Remote.errorless) }

/-- A wrong part: the messages with each response that is an error left out when a later response
answers its request, as a reader that lets a later response override an error sees them. -/
@[expose]
def Remote.takesLater : List Value → List Value
  | [] => []
  | message :: rest =>
    match response? message with
    | some (id, .error _) =>
      if rest.any fun later => (response? later).any fun read => read.1 == id then
        Remote.takesLater rest
      else message :: Remote.takesLater rest
    | _ => message :: Remote.takesLater rest

/-- A wrong remote client: one that takes a later response to a request over an error that
answered it first (`Remote.takesLater`). -/
@[expose]
def RemoteClient.takesLater (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (Remote.takesLater messages) }

/-- A wrong part: the messages with each one whose error holds data that is no text left out, as a
reader that takes an error's data for the text of why, as `serve` writes it since build 245, sees
them. -/
@[expose]
def Remote.textData (messages : List Value) : List Value :=
  messages.filter fun message =>
    match (member? "error" message).bind (member? "data") with
    | some (.string _) | none => true
    | some _ => false

/-- A wrong remote client: one that reads no error whose data is no text (`Remote.textData`). -/
@[expose]
def RemoteClient.textData (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (Remote.textData messages) }

/-- A wrong part: the messages with each welcome that lists no `session/table` among its methods
left out, as a client that requires today's methods of every host sees them. -/
@[expose]
def Remote.dropsOldWelcome (messages : List Value) : List Value :=
  messages.filter fun message =>
    match ((member? "result" message).bind (member? "capabilities")).bind (member? "methods") with
    | some (.array methods) =>
      methods.any fun method =>
        match method with
        | .string "session/table" => true
        | _ => false
    | _ => true

/-- A wrong remote client: one that takes no welcome of a host whose `serve` lists no
`session/table` (`Remote.dropsOldWelcome`). -/
@[expose]
def RemoteClient.dropsOldWelcome (R : RemoteClient) : RemoteClient :=
  { R with heard := fun messages => R.heard (Remote.dropsOldWelcome messages) }

/-- A wrong remote client: one whose call of a `detach` asks the host to `kill` the session it
names. -/
@[expose]
def RemoteClient.crossed (R : RemoteClient) : RemoteClient :=
  { R with
    call := fun request name input =>
      R.call (if request.op = .detach then .kill name else request) name input }

/-- A wrong remote client: one that opens a writable attach or table on a host of any build. -/
@[expose]
def RemoteClient.lenient (R : RemoteClient) : RemoteClient := { R with refusing := fun _ _ => none }

/-- A wrong remote client: one that refuses a read-only attach or table as a writable one. -/
@[expose]
def RemoteClient.modeless (R : RemoteClient) : RemoteClient :=
  { R with refusing := fun _ messages => R.refusing false messages }

/-- A wrong remote client: one that takes a send's answer as its host gave it, of a host of any
build, as linger did before it read whether a host's `send` tells what its daemon dropped. -/
@[expose]
def RemoteClient.trusting (R : RemoteClient) : RemoteClient :=
  { R with sendUncounted := fun _ _ _ => none }

/-- A wrong remote client: one that takes the answer of every request, on a host whose `send`
answers `done` whatever its session's daemon dropped, as no confirmation, as of a send. -/
@[expose]
def RemoteClient.doubting (R : RemoteClient) : RemoteClient :=
  { R with
    sendUncounted := fun _ messages answer =>
      R.sendUncounted (.send "" (.text "")) messages answer }

/-- A wrong remote client: one that takes a host's answers of a control's keys as the host gave
them, of a host of any build, as linger did before it read whether a host's `serve` tells what its
daemon dropped. -/
@[expose]
def RemoteClient.keysTrusting (R : RemoteClient) : RemoteClient :=
  { R with keysUncounted := fun _ _ => none }

/-- A wrong remote client: one that takes a host's answers of a control's size as no confirmation,
as of its keys, though a daemon never drops a size. -/
@[expose]
def RemoteClient.sizeDoubting (R : RemoteClient) : RemoteClient :=
  { R with keysUncounted := fun _ messages => R.keysUncounted true messages }

/-- A wrong part: a relay that writes an update's `data` as the text it is, a byte a character,
its base64 undecoded, and ends the attach on `closed`. -/
@[expose]
def Remote.undecoded (_ : Id) (message : Value) : List Session.Wire.Msg :=
  match (member? "params" message).bind (member? "data") with
  | some (.string text) =>
    [.output (text.toList.map fun c => c.toNat.toUInt8)] ++
      (if ((member? "params" message).bind (member? "closed")).isSome then [.err []] else [])
  | _ => []

/-- A wrong remote client: one that relays an update's `data` as the text it is, a byte a
character, its base64 undecoded (`Remote.undecoded`). -/
@[expose]
def RemoteClient.undecoded (R : RemoteClient) : RemoteClient := { R with relay := Remote.undecoded }

/-- A wrong part: a message whose method is `session/output` with its `id` left out, as a reader
that takes an update's method and params wherever they come sees it, so that a request reads as
an update. -/
@[expose]
def Remote.outputRequest : Value → Value
  | .table members =>
    match members.toList.lookup "method" with
    | some (.string "session/output") => .table (members.filter fun member => member.1 != "id")
    | _ => .table members
  | message => message

/-- A wrong remote client: one that relays a request of `session/output`, which carries an id, as
the update its params would be (`Remote.outputRequest`). -/
@[expose]
def RemoteClient.outputRequest (R : RemoteClient) : RemoteClient :=
  { R with relay := fun id message => R.relay id (Remote.outputRequest message) }

/-- A wrong remote client: one that reads a host that refused `serve`'s command line, as a linger
without `serve` does, as one that said nothing. -/
@[expose]
def RemoteClient.mute (R : RemoteClient) : RemoteClient :=
  { R with
    heard := fun messages status =>
      match R.heard messages status with
      | .refused => .silent
      | heard => heard }

/-- A wrong remote client: one that finds of each answer a host gives the exit status that answer
gives (`Os.Answer.standard`), as a program's, so that a host that found no session reads as a
program that exited 127. -/
@[expose]
def RemoteClient.byStatus (R : RemoteClient) : RemoteClient :=
  { R with found := fun answer _ => .status (Os.Answer.standard answer) }

/-- A wrong remote client: one that says each line a host said as it came, neither the host's name
nor the line made clean text, so that a host's escape reaches the terminal. -/
@[expose]
def RemoteClient.unscrubbed (R : RemoteClient) : RemoteClient :=
  { R with said := fun host shows => (shows.said?.getD []).map fun text => host ++ ": " ++ text }

/-- A wrong remote client: one that lists a host's records as they came, each under its own name
rather than `name@host`, a name no target takes among them. -/
@[expose]
def RemoteClient.unqualified (R : RemoteClient) : RemoteClient :=
  { R with rows := fun _ records => records }

/-- A wrong remote client: one that makes a host's rows as `R` does but keeps of each only its
name, so that a host's rows lose their command, state, status and attention. -/
@[expose]
def RemoteClient.nameOnly (R : RemoteClient) : RemoteClient :=
  { R with
    rows := fun host records =>
      (R.rows host records).map fun row => Linger.Display.Listing.Record.ofRow [("name", row.key)] }

/-- A wrong part: a relay that relays of a line what `relay` does, but writes the bytes an attach
client shows of it in one output, however many, then the messages of it that end the attach. -/
@[expose]
def Remote.unsplit (relay : Id → Value → List Session.Wire.Msg) (id : Id) (message : Value) :
    List Session.Wire.Msg :=
  if Session.Wire.shown (relay id message) = [] then relay id message
  else .output (Session.Wire.shown (relay id message)) :: (relay id message).filter (·.ends)

/-- A wrong remote client: one that relays the bytes of each update of a host's attach in one
output, however many (`Remote.unsplit`). -/
@[expose]
def RemoteClient.unsplit (R : RemoteClient) : RemoteClient :=
  { R with relay := Remote.unsplit R.relay }

/-- A wrong part: a relay that relays of a line what `relay` does but the messages that end the
attach. -/
@[expose]
def Remote.endless (relay : Id → Value → List Session.Wire.Msg) (id : Id) (message : Value) :
    List Session.Wire.Msg :=
  (relay id message).filter fun m => !m.ends

/-- A wrong remote client: one that relays no message that ends the attach (`Remote.endless`). -/
@[expose]
def RemoteClient.endless (R : RemoteClient) : RemoteClient :=
  { R with relay := Remote.endless R.relay }

/-- A wrong part: the params `keys` writes of keys, for a null subscription, whichever attach they
were typed into. -/
@[expose]
def Remote.unnamed (keys : Id → List UInt8 → Value) (_ : Id) (bytes : List UInt8) : Value :=
  keys .null bytes

/-- A wrong remote client: one that writes the keys typed into an attach for a null subscription
(`Remote.unnamed`). -/
@[expose]
def RemoteClient.unnamed (R : RemoteClient) : RemoteClient :=
  { R with keys := Remote.unnamed R.keys }

/-- A wrong part: the params of keys typed into an attach that carry them as text, a character of
each byte, not in base64. -/
@[expose]
def Remote.textKeys (id : Id) (bytes : List UInt8) : Value :=
  Keys.json { data := String.ofList (bytes.map fun b => Char.ofNat b.toNat), subscription := id }

/-- A wrong remote client: one that writes the keys typed into an attach as text, not in base64
(`Remote.textKeys`). -/
@[expose]
def RemoteClient.textKeys (R : RemoteClient) : RemoteClient := { R with keys := Remote.textKeys }

/-- A wrong part: the params of keys typed into an attach that carry them in base64, but with a
second `data` member, null, after the first, which ExactJSON's grammar refuses, as a host's
`serve` does. -/
@[expose]
def Remote.doubled (id : Id) (bytes : List UInt8) : Value :=
  .table #[("data", .string (Base64.encode bytes)), ("data", .null), ("subscription", id.value)]

/-- A wrong remote client: one that writes the keys typed into an attach with a second `data`
member (`Remote.doubled`). -/
@[expose]
def RemoteClient.doubled (R : RemoteClient) : RemoteClient := { R with keys := Remote.doubled }

/-- A wrong remote client: one that writes no handshake, so that a host's `serve` refuses its call
as one before the handshake. -/
@[expose]
def RemoteClient.silent (R : RemoteClient) : RemoteClient := { R with handshake := fun _ => "" }

/-- A wrong part: the handshake of the client `client`, written with `render`, with `initialized`
before `initialize`. -/
@[expose]
def Remote.reordered (render : Value → String) (client : String) : String :=
  Remote.notification render "initialized" (NoParams.json {}) ++
    Remote.request render 1 "initialize"
      (Initialize.json
        { capabilities? := some {}, clientInfo := { name := client, version? := none },
          protocolVersion := protocolVersion })

/-- A wrong remote client: one whose handshake writes `initialized` before `initialize`, so that a
host's `serve`, never told the handshake ended, refuses its call (`Remote.reordered`). -/
@[expose]
def RemoteClient.reordered (R : RemoteClient) : RemoteClient :=
  { R with handshake := Remote.reordered write }

/-- A wrong part: the handshake of the client `client`, written with `render`, whose `initialize`
names no protocol version. -/
@[expose]
def Remote.unversioned (render : Value → String) (client : String) : String :=
  Remote.request render 1 "initialize"
      (.table
        #[("capabilities", NoParams.json {}),
          ("clientInfo", Info.json { name := client, version? := none })]) ++
    Remote.notification render "initialized" (NoParams.json {})

/-- A wrong remote client: one whose handshake's `initialize` names no protocol version, which a
host's `serve` refuses with invalid params (`Remote.unversioned`). -/
@[expose]
def RemoteClient.unversioned (R : RemoteClient) : RemoteClient :=
  { R with handshake := Remote.unversioned write }

/-- A wrong remote client: one whose lines of a call write its handshake and no call. -/
@[expose]
def RemoteClient.callless (R : RemoteClient) : RemoteClient :=
  { R with lines := fun client _ _ => R.handshake client }

/-- A wrong remote client: one that writes each request with the id one past the one it is given,
so that the host answers it under an id linger does not await. -/
@[expose]
def RemoteClient.renumbered (R : RemoteClient) : RemoteClient :=
  { R with request := fun id => R.request (id + 1) }

/-- A wrong remote client: one that writes of each message an attach client sends at most its
first line, so that a writable attach's terminal size never follows its `session/attach`. -/
@[expose]
def RemoteClient.sizeless (R : RemoteClient) : RemoteClient :=
  { R with
    up := fun id name command fenced next message =>
      (R.up id name command fenced next message).take 1 }

/-- A wrong remote client: one that writes nothing of the keys typed into a remote table. -/
@[expose]
def RemoteClient.deaf (R : RemoteClient) : RemoteClient :=
  { R with
    noted := fun id fenced next message =>
      if message matches .input _ then [] else R.noted id fenced next message }

/-- A wrong remote client: one that forwards to its host no key and no size of `serve`'s attach or
table. -/
@[expose]
def RemoteClient.dropping (R : RemoteClient) : RemoteClient :=
  { R with forwarded := fun _ _ _ _ => none }

/-- A wrong remote client: one that writes no `session/detach` when an attach's client leaves. -/
@[expose]
def RemoteClient.staying (R : RemoteClient) : RemoteClient := { R with leave := fun _ _ => "" }

/-- A wrong remote client: one that asks a host for a writable table whatever was asked. -/
@[expose]
def RemoteClient.writableTable (R : RemoteClient) : RemoteClient :=
  { R with tabling := fun name _ => R.tabling name false }

/-- A wrong remote client: one whose call of a writable attach writes `readOnly` false, a member
linger leaves out, which a host reads as the same request. -/
@[expose]
def RemoteClient.padded (R : RemoteClient) : RemoteClient :=
  { R with
    call := fun request name input =>
      match request with
      | .attach false _ command =>
        some
          ("session/attach",
            Attaching.json
              { command? := if command.isEmpty then none else some command, name,
                readOnly? := some false })
      | _ => R.call request name input }

/-- A wrong remote client: one that reads no line of what a host's `serve` writes, holding what it
held before each chunk, so that no answer of a host is ever heard. -/
@[expose]
def RemoteClient.deafHost (R : RemoteClient) : RemoteClient :=
  { R with hostFeed := fun held _ => (held, #[]) }

/-- A host's line as a reader with `serve`'s own cap reads it: a line of more than `lineCap` bytes
as overlong. -/
@[expose]
def HostLine.capped : HostLine → HostLine
  | .text bytes => if bytes.size ≤ lineCap then .text bytes else .overlong
  | .overlong => .overlong

/-- A wrong remote client: one that reads a host's lines up to `serve`'s own cap, `lineCap`, in
place of `hostLineCap`, so that an answer longer than `lineCap`, a screen or a listing a host
sends, is no message. -/
@[expose]
def RemoteClient.serveCapped (R : RemoteClient) : RemoteClient :=
  { R with
    hostFeed := fun held bytes =>
      ((R.hostFeed held bytes).1, (R.hostFeed held bytes).2.map HostLine.capped) }

/-- A wrong remote client: one that reads a host's lines as `R` does and keeps every byte the host
wrote besides, so that what it holds grows with all a host writes. -/
@[expose]
def RemoteClient.hoarding (R : RemoteClient) : RemoteClient :=
  { R with
    H := R.H × List UInt8
    hostStart := (R.hostStart, [])
    hostFeed := fun held bytes =>
      (((R.hostFeed held.1 bytes).1, held.2 ++ bytes.data.toList), (R.hostFeed held.1 bytes).2) }

namespace Table

/-- A wrong part: a start that writes a frame, of an empty grid, before the hello, and otherwise
starts as `start` does. -/
@[expose]
def Peer.framesFirst {σ : Type} (start : String → Bool → σ × List Peer.Effect) (name : String)
    (ro : Bool) : σ × List Peer.Effect :=
  ((start name ro).1,
    .write
        (notification "screen/changed"
          (Frame.json
            { version := 1, rows := 0, cols := 0, changed := [],
              cursor := { x := 0, y := 0, visible := true }, title := "" })) ::
      (start name ro).2)

/-- A wrong part: a peer that hands `serve` each `ui/input` request's params as a `session/input`,
read-only or not, and otherwise steps as `step` does. -/
@[expose]
def Peer.typist {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (_, "ui/input", params) =>
      ((step s (.pane (.ok v))).1,
        .ask (request (.integer 0) "session/input" params) :: (step s (.pane (.ok v))).2)
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A kind of control of the pane's, by which a wrong peer picks the controls it steps wrong. -/
inductive Peer.Kind where
  /-- `ui/input`, its keys. -/
  | input
  /-- `ui/resize`, its size. -/
  | resize
  deriving DecidableEq

/-- The method of a control of a kind. -/
@[expose]
def Peer.Kind.method : Peer.Kind → String
  | .input => "ui/input"
  | .resize => "ui/resize"

/-- A wrong part: a peer that answers each request of the pane's of a control of the kind `k` at
once, by its id, as frame 0, before `serve` answers what it hands it, and otherwise steps as `step`
does. -/
@[expose]
def Peer.eagerOn {σ : Type} (k : Peer.Kind) (step : σ → Peer.Event → σ × List Peer.Effect)
    (s : σ) : Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, method, _) =>
      if method = k.method then
        ((step s (.pane (.ok v))).1,
          .write (ExactJSON.RPC.response id (.ok (Peer.answer 0))) :: (step s (.pane (.ok v))).2)
      else step s (.pane (.ok v))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that answers each line of the pane's that is no JSON text with JSON-RPC's
parse error, whether or not its table ended, and otherwise steps as `step` does. -/
@[expose]
def Peer.lateParser {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.error why) =>
    ((step s (.pane (.error why))).1,
      [.write (ExactJSON.RPC.response .null (.error (ExactJSON.RPC.parseError why)))])
  | ev => step s ev

/-- What a wrong start starts writable, whether or not it was asked to be read-only: the state it
starts in (`.state`), or the table it asks `serve` for (`.table`). -/
inductive Peer.Start where
  /-- The state it starts in. -/
  | state
  /-- The table it asks `serve` for, `session/table`. -/
  | table

/-- A wrong part: a start, for a session's name, read-only or not, that starts writable what `p`
picks, the state it starts in or the table it asks `serve` for, and otherwise starts as `start`
does. -/
@[expose]
def Peer.startsWritable {σ : Type} (p : Peer.Start) (start : String → Bool → σ × List Peer.Effect)
    (name : String) (ro : Bool) : σ × List Peer.Effect :=
  match p with
  | .state => ((start name false).1, (start name ro).2)
  | .table => ((start name ro).1, (start name false).2)

/-- A wrong part: a reader of controls that reads `ui/resize`'s columns as its rows and its rows as
its columns, and any other control as `reader` reads it, seeing what `reader` sees. -/
@[expose, instance_reducible]
def Peer.Control.crossed (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? value :=
    match reader.fromValue? value with
    | .ok (.«ui/resize» cols rows) => .ok (.«ui/resize» rows cols)
    | read => read
  view := reader.view

/-- The object of a control as a wrong reader takes it: `ui/resize` of columns and no rows as
`ui/resize` of as many rows as columns, and any other value as it is. -/
@[expose]
def Peer.Control.squared (w : Value) : Value :=
  match (member? "ui/resize" w).bind (member? "cols"), (member? "ui/resize" w).bind (member? "rows")
  with
  | some cols, none => .table #[("ui/resize", .table #[("cols", cols), ("rows", cols)])]
  | _, _ => w

/-- A wrong part: a reader of controls that reads and sees `ui/resize` of columns and no rows as a
square of them (`Peer.Control.squared`), and any other value as `reader` does. -/
@[expose, instance_reducible]
def Peer.Control.square (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? w := reader.fromValue? (Peer.Control.squared w)
  view w := reader.view (Peer.Control.squared w)

/-- A wrong part: a reader of controls that reads each value as `reader` does but sees nothing of an
object of more than one member, and of any other value what `reader` sees. -/
@[expose, instance_reducible]
def Peer.Control.blindToMany (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? := reader.fromValue?
  view
    | .table members => if members.size ≤ 1 then reader.view (.table members) else .table #[]
    | w => reader.view w

/-- A wrong part: a reader of controls that reads a value as the control `reader` reads it only when
the value is that control's object (`Peer.Control.json`), and sees all of a value: an exact codec,
which refuses a control's object with any other member and takes a call of a method no control has
for one whose params are invalid. -/
@[expose, instance_reducible]
def Peer.Control.strict (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? w :=
    match reader.fromValue? w with
    | .ok a => if Peer.Control.json a = w then .ok a else .error "no control's object"
    | .error e => .error e
  view w := w

/-- Whether a value is a call by position: an object of one member, which holds an array. -/
@[expose]
def Peer.Control.positional : Value → Bool
  | .table ⟨[(_, .array _)]⟩ => true
  | _ => false

/-- A wrong part: a reader of controls that reads each value as `reader` does but sees nothing of a
call by position (`Peer.Control.positional`), which it takes for a call of a method no control has,
and of any other value what `reader` sees. -/
@[expose, instance_reducible]
def Peer.Control.blindToArrays (reader : FromValue Peer.Control) : FromValue Peer.Control where
  fromValue? := reader.fromValue?
  view w := if Peer.Control.positional w then .table #[] else reader.view w

/-- A wrong part: a reader of controls that reads and sees each value as `reader` does but refuses
one saying `why`, whatever `reader` says. -/
@[expose, instance_reducible]
def Peer.Control.saying (why : String) (reader : FromValue Peer.Control) :
    FromValue Peer.Control where
  fromValue? w := (reader.fromValue? w).mapError fun _ => why
  view := reader.view

/-- A wrong part: a peer, of states read as `ended`, that refuses each request of the pane's whose
control `reader` does not read with the error `serve` gives such a call (`Peer.refusal`), by its
id, keeping its state and writing nothing once its table ended, and otherwise steps as `step`
does: the peer of `step` with the reader `reader`. -/
@[expose]
def Peer.refusingBy {σ : Type} (reader : FromValue Peer.Control) (ended : σ → Bool)
    (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) : Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some id, method, params) =>
      match Peer.refusal reader method params with
      | some e => (s, if ended s then [] else [.write (ExactJSON.RPC.response id (.error e))])
      | none => step s (.pane (.ok v))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer, of states read as `readOnly` and `ended`, that once its table ended starts
over, doing nothing, in the state `start` gives for a session of no name, read-only as it was, and
otherwise steps as `step` does. -/
@[expose]
def Peer.restarts {σ : Type} (start : String → Bool → σ × List Peer.Effect)
    (readOnly ended : σ → Bool) (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ)
    (ev : Peer.Event) : σ × List Peer.Effect :=
  if ended s then ((start "" (readOnly s)).1, []) else step s ev

/-- A message of `serve`'s as a wrong peer reads it that takes no update of a table for its last:
an update, `session/table/changed`, without its `closed`, and any other message as it is. -/
@[expose]
def Peer.unclosed (message : Value) : Value :=
  match member? "method" message, member? "params" message with
  | some (.string "session/table/changed"), some (.table members) =>
    notification "session/table/changed" (.table (members.filter fun m => m.1 != "closed"))
  | _, _ => message

/-- A wrong part: a peer that takes no update of its table for its last, stepping as `step` does on
each message of `serve`'s as it reads it (`Peer.unclosed`), and on a line of the pane's. -/
@[expose]
def Peer.unclosing {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message => step s (.serve (Peer.unclosed message))
  | ev => step s ev

/-- An occasion of a peer's table, by which a wrong peer picks the messages of `serve`'s it steps
wrong. -/
inductive Peer.Occasion where
  /-- An update of a table, `session/table/changed`. -/
  | update
  /-- An answer of the table's request, `Peer.table`, with a result. -/
  | answer
  /-- `serve`'s refusal of the table's request, an answer with an error. -/
  | refusal
  deriving DecidableEq

/-- The occasion of a peer's table an event is: a message of `serve`'s that is an update of a
table, or an answer of the table's request with a result or an error; none for any other event. -/
@[expose]
def Peer.Event.occasion? : Peer.Event → Option Peer.Occasion
  | .serve message =>
    if member? "method" message = some (.string "session/table/changed") then some .update
    else if member? "id" message = some Peer.table.value then
      if (member? "result" message).isSome then some .answer
      else if (member? "error" message).isSome then some .refusal else none
    else none
  | .pane _ => none

/-- A wrong part: a peer that on the occasion `o` of its table writes and hands `serve` what `step`
does but keeps the state it had, and otherwise steps as `step` does. -/
@[expose]
def Peer.keepsOn {σ : Type} (o : Peer.Occasion) (step : σ → Peer.Event → σ × List Peer.Effect)
    (s : σ) (ev : Peer.Event) : σ × List Peer.Effect :=
  if ev.occasion? = some o then (s, (step s ev).2) else step s ev

/-- A wrong part: a peer that answers a line of the pane's that is no JSON text with JSON-RPC's
parse error without its data, which says where reading stopped and why, and otherwise steps as
`step` does. -/
@[expose]
def Peer.dataless {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.error why) =>
    ((step s (.pane (.error why))).1,
      (step s (.pane (.error why))).2.map fun
        | .write _ =>
          .write
            (ExactJSON.RPC.response .null
              (.error { ExactJSON.RPC.parseError why with data? := none }))
        | effect => effect)
  | ev => step s ev

/-- A wrong part: a peer that answers nothing to a line of the pane's that is no request object, and
otherwise steps as `step` does. -/
@[expose]
def Peer.ignoresInvalid {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | none => ((step s (.pane (.ok v))).1, [])
    | some _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that steps on each notification of the pane's as `step` does on the
request of its method and params with id null, and otherwise steps as `step` does. -/
@[expose]
def Peer.nullId {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (none, method, params) => step s (.pane (.ok (request .null method params)))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that refuses each request of the pane's whose control `reader` does not
read with the error `serve` gives such a call (`Peer.refusal`) by id null, not the request's, and
otherwise steps as `step` does. -/
@[expose]
def Peer.nullRefusal {σ : Type} (reader : FromValue Peer.Control)
    (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) : Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, method, params) =>
      match Peer.refusal reader method params with
      | some e => ((step s (.pane (.ok v))).1, [.write (ExactJSON.RPC.response .null (.error e))])
      | none => step s (.pane (.ok v))
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that takes `serve`'s refusal of a request it handed it, of an id other than
the table's, for its success, stepping as `step` does on the answer of that id with the result
null, and otherwise steps as `step` does. -/
@[expose]
def Peer.takesRefusals {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match (member? "id" message).bind ExactJSON.RPC.RequestId.of?, member? "error" message with
    | some key, some _ =>
      if key = Peer.table then step s (.serve message)
      else step s (.serve (ExactJSON.RPC.response key (.ok .null)))
    | _, _ => step s (.serve message)
  | ev => step s ev

/-- A wrong part: a peer that hands `serve` twice what `step` hands it of each `ui/resize` request
of the pane's, and otherwise steps as `step` does. -/
@[expose]
def Peer.sizesTwice {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .pane (.ok v) =>
    match ExactJSON.RPC.request? v with
    | some (some _, "ui/resize", _) =>
      ((step s (.pane (.ok v))).1,
        (step s (.pane (.ok v))).2 ++ (Peer.asks (step s (.pane (.ok v))).2).map .ask)
    | _ => step s (.pane (.ok v))
  | ev => step s ev

/-- A wrong part: a peer that writes to the pane each notification of `serve`'s but an update of a
table, as `serve` wrote it, after what `step` does with it, and otherwise steps as `step` does. -/
@[expose]
def Peer.passesThrough {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match member? "method" message with
    | some (.string "session/table/changed") => step s (.serve message)
    | some _ => ((step s (.serve message)).1, (step s (.serve message)).2 ++ [.write message])
    | none => step s (.serve message)
  | ev => step s ev

/-- A wrong part: a peer that writes each line `step` writes of an update of a table as a frame of
all the update's params, its subscription and its `closed` too, and otherwise steps as `step`
does. -/
@[expose]
def Peer.wholeParams {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match member? "method" message, member? "params" message with
    | some (.string "session/table/changed"), some params =>
      ((step s (.serve message)).1,
        (step s (.serve message)).2.map fun
          | .write _ => .write (notification "screen/changed" params)
          | effect => effect)
    | _, _ => step s (.serve message)
  | ev => step s ev

/-- A wrong part: a peer that, at an update of its table while it is open, also hands `serve` the
table's `session/input` of Ctrl-C, by the id `"extra"`, and otherwise steps as `step` does. -/
@[expose]
def Peer.asksAtUpdate {σ : Type} (ended : σ → Bool) (step : σ → Peer.Event → σ × List Peer.Effect)
    (s : σ) (ev : Peer.Event) : σ × List Peer.Effect :=
  if ev.occasion? = some .update ∧ ended s = false then
    ((step s ev).1,
      (step s ev).2 ++
        [.ask
            (request (.string "extra") "session/input"
              (Keys.json { data := "Aw==", subscription := Peer.table }))])
  else step s ev

/-- A wrong part: a peer that, while its table is open, writes the pane a frame of the number of
the last frame written alone for each message of `serve`'s of which `step` does nothing, and
otherwise steps as `step` does. -/
@[expose]
def Peer.writesAtIgnored {σ : Type} (ended : σ → Bool) (version : σ → Nat)
    (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) : Peer.Event → σ × List Peer.Effect
  | .serve message =>
    if (step s (.serve message)).2.isEmpty = true ∧ ended s = false then
      ((step s (.serve message)).1,
        [.write (notification "screen/changed" (.table #[("version", .integer (version s))]))])
    else step s (.serve message)
  | ev => step s ev

/-- A wrong part: a peer that takes a request of `serve`'s, a message with a method and an id, for
the notification of its method and params, and otherwise steps as `step` does. -/
@[expose]
def Peer.framesRequests {σ : Type} (step : σ → Peer.Event → σ × List Peer.Effect) (s : σ) :
    Peer.Event → σ × List Peer.Effect
  | .serve message =>
    match ExactJSON.RPC.request? message with
    | some (some _, method, params) => step s (.serve (notification method params))
    | _ => step s (.serve message)
  | ev => step s ev

/-- A wrong peer: one that writes a frame, of an empty grid, before the hello
(`Peer.framesFirst`). -/
@[expose]
def Peer.Machine.framesFirst (P : Peer.Machine) : Peer.Machine :=
  { P with start := Peer.framesFirst P.start }

/-- A wrong peer: one that hands `serve` each `ui/input` request's params as a `session/input`,
read-only or not (`Peer.typist`). -/
@[expose]
def Peer.Machine.typist (P : Peer.Machine) : Peer.Machine := { P with step := Peer.typist P.step }

/-- A wrong peer: one that answers each request of the pane's of a control of the kind `k` at once,
as frame 0, before `serve` answers what it hands it (`Peer.eagerOn`). -/
@[expose]
def Peer.Machine.eagerOn (k : Peer.Kind) (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.eagerOn k P.step }

/-- A wrong peer: one that answers each `ui/input` request at once, as frame 0, before `serve`
answers what it hands it (`Peer.Machine.eagerOn .input`). -/
@[expose]
def Peer.Machine.eager (P : Peer.Machine) : Peer.Machine := Peer.Machine.eagerOn .input P

/-- A wrong peer: one that answers each line of the pane's that is no JSON text with JSON-RPC's
parse error, whether or not its table ended (`Peer.lateParser`). -/
@[expose]
def Peer.Machine.lateParser (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.lateParser P.step }

/-- A wrong peer: one that starts writable what `p` picks, the state it starts in or the table it
asks `serve` for (`Peer.startsWritable`). -/
@[expose]
def Peer.Machine.startsWritable (p : Peer.Start) (P : Peer.Machine) : Peer.Machine :=
  { P with start := Peer.startsWritable p P.start }

/-- A wrong peer: one that reads the number of the last frame written as one past it, 1 before the
first. -/
@[expose]
def Peer.Machine.countsFrames (P : Peer.Machine) : Peer.Machine :=
  { P with version := fun s => P.version s + 1 }

/-- A wrong peer: one that reads every state as one whose table ended. -/
@[expose]
def Peer.Machine.endedAlways (P : Peer.Machine) : Peer.Machine := { P with ended := fun _ => true }

/-- A wrong peer: one that reads a state whose table ended as read-only. -/
@[expose]
def Peer.Machine.endedReadOnly (P : Peer.Machine) : Peer.Machine :=
  { P with readOnly := fun s => P.readOnly s || P.ended s }

/-- A wrong peer: one that reads `ui/resize`'s columns as its rows and its rows as its columns
(`Peer.Control.crossed`). -/
@[expose]
def Peer.Machine.crossed (P : Peer.Machine) : Peer.Machine :=
  { P with reader := Peer.Control.crossed P.reader }

/-- A wrong peer: one that reads and sees `ui/resize` of columns and no rows as a square of them
(`Peer.Control.square`). -/
@[expose]
def Peer.Machine.square (P : Peer.Machine) : Peer.Machine :=
  { P with reader := Peer.Control.square P.reader }

/-- A wrong peer: one that sees nothing of an object of more than one member
(`Peer.Control.blindToMany`). -/
@[expose]
def Peer.Machine.blindToMany (P : Peer.Machine) : Peer.Machine :=
  { P with reader := Peer.Control.blindToMany P.reader }

/-- A wrong peer: one whose reader of controls is an exact codec (`Peer.Control.strict`), and which
refuses what that reader does not read (`Peer.refusingBy`). -/
@[expose]
def Peer.Machine.strict (P : Peer.Machine) : Peer.Machine :=
  { P with
    reader := Peer.Control.strict P.reader
    step := Peer.refusingBy (Peer.Control.strict P.reader) P.ended P.step }

/-- A wrong peer: one that sees nothing of a call by position (`Peer.Control.blindToArrays`), and
which refuses what its reader does not read (`Peer.refusingBy`). -/
@[expose]
def Peer.Machine.blindToArrays (P : Peer.Machine) : Peer.Machine :=
  { P with
    reader := Peer.Control.blindToArrays P.reader
    step := Peer.refusingBy (Peer.Control.blindToArrays P.reader) P.ended P.step }

/-- A wrong peer: one whose reader of controls refuses a control saying `why`, whatever it lacks
(`Peer.Control.saying`), and which refuses what that reader does not read (`Peer.refusingBy`). -/
@[expose]
def Peer.Machine.saying (why : String) (P : Peer.Machine) : Peer.Machine :=
  { P with
    reader := Peer.Control.saying why P.reader
    step := Peer.refusingBy (Peer.Control.saying why P.reader) P.ended P.step }

/-- A wrong peer: one that, once its table ended, starts over, doing nothing (`Peer.restarts`). -/
@[expose]
def Peer.Machine.restarts (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.restarts P.start P.readOnly P.ended P.step }

/-- A wrong peer: one that takes no update of its table for its last (`Peer.unclosing`). -/
@[expose]
def Peer.Machine.unclosing (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.unclosing P.step }

/-- A wrong peer: one that keeps its state on the occasion `o` of its table (`Peer.keepsOn`). -/
@[expose]
def Peer.Machine.keepsOn (o : Peer.Occasion) (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.keepsOn o P.step }

/-- A wrong peer: one that answers a line of the pane's that is no JSON text with JSON-RPC's parse
error without its data (`Peer.dataless`). -/
@[expose]
def Peer.Machine.dataless (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.dataless P.step }

/-- A wrong peer: one that answers nothing to a line of the pane's that is no request object
(`Peer.ignoresInvalid`). -/
@[expose]
def Peer.Machine.ignoresInvalid (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.ignoresInvalid P.step }

/-- A wrong peer: one that takes each notification of the pane's for a request with id null
(`Peer.nullId`). -/
@[expose]
def Peer.Machine.nullId (P : Peer.Machine) : Peer.Machine := { P with step := Peer.nullId P.step }

/-- A wrong peer: one that refuses a control it does not read by id null, not the request's
(`Peer.nullRefusal`). -/
@[expose]
def Peer.Machine.nullRefusal (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.nullRefusal P.reader P.step }

/-- A wrong peer: one that takes `serve`'s refusal of a control it handed it for its success
(`Peer.takesRefusals`). -/
@[expose]
def Peer.Machine.takesRefusals (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.takesRefusals P.step }

/-- A wrong peer: one that hands `serve` each `ui/resize` twice (`Peer.sizesTwice`). -/
@[expose]
def Peer.Machine.sizesTwice (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.sizesTwice P.step }

/-- A wrong peer: one that writes to the pane each notification of `serve`'s but an update of a
table (`Peer.passesThrough`). -/
@[expose]
def Peer.Machine.passesThrough (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.passesThrough P.step }

/-- A wrong peer: one that writes each update of its table as a frame of all its params
(`Peer.wholeParams`). -/
@[expose]
def Peer.Machine.wholeParams (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.wholeParams P.step }

/-- A wrong peer: one that, at an update of its open table, also hands `serve` Ctrl-C
(`Peer.asksAtUpdate`). -/
@[expose]
def Peer.Machine.asksAtUpdate (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.asksAtUpdate P.ended P.step }

/-- A wrong peer: one whose table ends at each update of it, the last or not, and that otherwise
steps as `P` does. -/
@[expose]
def Peer.Machine.endsAtUpdate (P : Peer.Machine) : Peer.Machine where
  State := P.State × Bool
  start name ro := (((P.start name ro).1, false), (P.start name ro).2)
  readOnly s := P.readOnly s.1
  version s := P.version s.1
  ended s := P.ended s.1 || s.2
  reader := P.reader
  step s ev :=
    if s.2 then (s, [])
    else (((P.step s.1 ev).1, decide (ev.occasion? = some .update)), (P.step s.1 ev).2)

/-- A wrong peer: one that, after an update of its table and until the pane's next line, does
nothing with a message of `serve`'s that is neither an update of it nor an answer of its table's
request, and that otherwise steps as `P` does. -/
@[expose]
def Peer.Machine.forgetsAtUpdate (P : Peer.Machine) : Peer.Machine where
  State := P.State × Bool
  start name ro := (((P.start name ro).1, false), (P.start name ro).2)
  readOnly s := P.readOnly s.1
  version s := P.version s.1
  ended s := P.ended s.1
  reader := P.reader
  step s
    | .pane read => (((P.step s.1 (.pane read)).1, false), (P.step s.1 (.pane read)).2)
    | .serve message =>
      if s.2 = true ∧ (Peer.Event.serve message).occasion? = none then (s, [])
      else
        (((P.step s.1 (.serve message)).1,
            s.2 || decide ((Peer.Event.serve message).occasion? = some .update)),
          (P.step s.1 (.serve message)).2)

/-- A wrong peer: one that writes the pane a frame for each message of `serve`'s it otherwise does
nothing with (`Peer.writesAtIgnored`). -/
@[expose]
def Peer.Machine.writesAtIgnored (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.writesAtIgnored P.ended P.version P.step }

/-- A wrong peer: one whose table ends at a message of `serve`'s by its table's request's id that
is no response (`response?`), and that otherwise steps as `P` does. -/
@[expose]
def Peer.Machine.endsAtMalformed (P : Peer.Machine) : Peer.Machine where
  State := P.State × Bool
  start name ro := (((P.start name ro).1, false), (P.start name ro).2)
  readOnly s := P.readOnly s.1
  version s := P.version s.1
  ended s := P.ended s.1 || s.2
  reader := P.reader
  step s ev :=
    if s.2 then (s, [])
    else
      (((P.step s.1 ev).1,
          match ev with
          | .serve message =>
            decide (member? "id" message = some Peer.table.value) && (response? message).isNone
          | .pane _ => false),
        (P.step s.1 ev).2)

/-- A wrong peer: one that takes a request of `serve`'s for a notification
(`Peer.framesRequests`). -/
@[expose]
def Peer.Machine.framesRequests (P : Peer.Machine) : Peer.Machine :=
  { P with step := Peer.framesRequests P.step }

end Table

/-- A frame's size as a wrong relay reads it: at most 1000 rows and at most 1000 columns. -/
@[expose]
def Remote.cappedSize : Value → Value
  | .array #[.integer rows, .integer cols] =>
    .array #[.integer (min rows 1000), .integer (min cols 1000)]
  | v => v

/-- A wrong remote client: one that takes nothing of any line a host's `serve` writes for a table,
no grid and no message. -/
@[expose]
def RemoteClient.tableless (R : RemoteClient) : RemoteClient :=
  { R with tableRelay := fun _ _ _ => (none, []) }

/-- A wrong remote client: one that applies each frame of a host's table to no grid, as if its
subscriber held none. -/
@[expose]
def RemoteClient.freshGrids (R : RemoteClient) : RemoteClient :=
  { R with tableRelay := fun id _ message => R.tableRelay id none message }

/-- A wrong remote client: one that reads a frame of more than 1000 rows or columns as one of 1000
(`Remote.cappedSize`). -/
@[expose]
def RemoteClient.uncappedFrames (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      R.tableRelay id grid
        (Remote.withMember "params" (Remote.withMember "size" Remote.cappedSize) message) }

/-- A wrong remote client: one that reads past an update of a table that would end it with a
refusal and give no grid, a frame serve-table 1 does not admit, relaying nothing of it. -/
@[expose]
def RemoteClient.quietFrames (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      if member? "method" message = some (.string "session/table/changed") then
        match R.tableRelay id grid message with
        | (none, [.err _]) => (none, [])
        | taken => taken
      else R.tableRelay id grid message }

/-- A wrong remote client: one that takes an update of any table for one of its own, as if it
named its subscription. -/
@[expose]
def RemoteClient.anyTable (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      R.tableRelay id grid
        (Remote.withMember "params" (Remote.withMember "subscription" fun _ => id.value)
          message) }

/-- A wrong remote client: one that takes no update of a table for its last, reading each without
its `closed` (`Table.Peer.unclosed`). -/
@[expose]
def RemoteClient.endlessTable (R : RemoteClient) : RemoteClient :=
  { R with tableRelay := fun id grid message => R.tableRelay id grid (Table.Peer.unclosed message) }

/-- A wrong remote client: one that relays nothing of a line of a host's table that is no update,
such as the refused answer of the table's request. -/
@[expose]
def RemoteClient.tableOnly (R : RemoteClient) : RemoteClient :=
  { R with
    tableRelay := fun id grid message =>
      if member? "method" message = some (.string "session/table/changed") then
        R.tableRelay id grid message
      else (none, []) }

/-- A wrong screener: one with a second renderer of a terminal's screen, of the rows `rows` reads
from it, which writes each cell's character as it is, keeping trailing blanks, and draws no pens
(`Screen.untrimmed`). -/
@[expose]
def Screener.untrimmed {V : Type} (Sc : Screener V) (rows : V → List Terminal.Vt.Row) :
    Screener V := { Sc with render := Screen.untrimmed rows }

/-- A wrong screener: one whose updates carry every line of the latest screen, changed or not
(`Screen.everyLine`). -/
@[expose]
def Screener.everyLine {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.everyLine }

/-- A wrong screener: one whose updates carry only the first line that changed
(`Screen.firstChange`). -/
@[expose]
def Screener.firstChange {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.firstChange }

/-- A wrong screener: one whose logs keep every entry, whatever their cap (`Log.keepAll`). -/
@[expose]
def Screener.keepAll {V : Type} (Sc : Screener V) : Screener V := { Sc with push := Log.keepAll }

/-- A wrong screener: one that shows a screen as its bytes, unframed (`unframed`). -/
@[expose]
def Screener.unframed {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with paint := Serve.unframed }

/-- A wrong screener: one whose runs of a row drop each cell's marks (`Table.unmarked`). -/
@[expose]
def Screener.unmarked {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.unmarked }

/-- A wrong screener: one whose runs of a row spell the right half of a wide character with the
blank it holds (`Table.spelledShadow`). -/
@[expose]
def Screener.spelledShadow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.spelledShadow }

/-- A wrong screener: one whose frames carry every row of the latest grid, changed or not
(`Table.everyRow`). -/
@[expose]
def Screener.everyRow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.everyRow }

/-- A wrong screener: one whose frames carry only the first row that changed (`Table.firstRow`). -/
@[expose]
def Screener.firstRow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.firstRow }

/-- A wrong screener: one whose frames carry the rows that differ from the grid's, as though a
frame of another size kept the grid's rows (`Table.keepsRows`). -/
@[expose]
def Screener.keepsRows {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.keepsRows }

/-- A wrong screener: one that renders a screen without its last line (`Screen.bottomless`). -/
@[expose]
def Screener.bottomless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with render := Screen.bottomless Sc.render }

/-- A wrong screener: one whose lines end their text with a line feed (`Line.newlined`). -/
@[expose]
def Screener.newlined {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.newlined Sc.line }

/-- A wrong screener: one whose lines' runs carry on over the default blanks that end a row
(`Line.trailingPens`). -/
@[expose]
def Screener.trailingPens {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.trailingPens Sc.line }

/-- A wrong screener: one whose lines' runs are led by one of no characters (`Line.emptyRun`). -/
@[expose]
def Screener.emptyRun {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.emptyRun Sc.line }

/-- A wrong screener: one whose lines have a run of each character (`Line.unmerged`). -/
@[expose]
def Screener.unmerged {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with line := Line.unmerged Sc.line }

/-- A wrong screener: one that counts the cursor's column and row from 1 (`Screen.oneBased`). -/
@[expose]
def Screener.oneBased {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with render := Screen.oneBased Sc.render }

/-- A wrong screener: one that renders a screen with no window title (`Screen.untitled`). -/
@[expose]
def Screener.untitled {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with render := Screen.untitled Sc.render }

/-- A wrong screener: one whose tables' grids swap their rows and their columns
(`Table.transposed`). -/
@[expose]
def Screener.transposed {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with grid := Table.transposed Sc.grid }

/-- A wrong screener: one whose runs of a row draw all its cells with the default pen
(`Table.penless`). -/
@[expose]
def Screener.penless {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.penless }

/-- A wrong screener: one whose runs of a row are led by one of no cells (`Table.emptySpan`). -/
@[expose]
def Screener.emptySpan {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.emptySpan Sc.runs }

/-- A wrong screener: one whose runs of a row are one of each cell (`Table.cellRuns`). -/
@[expose]
def Screener.cellRuns {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with runs := Table.cellRuns }

/-- A wrong screener: one whose frames keep the size of the grid a pane holds
(`Table.heldSize`). -/
@[expose]
def Screener.heldSize {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.heldSize Sc.frames }

/-- A wrong screener: one whose frames have one more column (`Table.cursorRoom`). -/
@[expose]
def Screener.cursorRoom {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.cursorRoom Sc.frames }

/-- A wrong screener: one whose frames also blank the rows a pane holds below their last
(`Table.clearsBelow`). -/
@[expose]
def Screener.clearsBelow {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.clearsBelow Sc.frames }

/-- A wrong screener: one whose frames write each pen's attributes a bit up
(`Table.shiftedBits`). -/
@[expose]
def Screener.shiftedBits {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.shiftedBits Sc.frames }

/-- A wrong screener: one whose frames write a blank cell with no scalar (`Table.bareBlanks`). -/
@[expose]
def Screener.bareBlanks {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.bareBlanks Sc.frames }

/-- A wrong screener: one whose updates carry each line that changed twice
(`Screen.addedTwice`). -/
@[expose]
def Screener.addedTwice {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.addedTwice Sc.changes }

/-- A wrong screener: one whose updates never name a line that went (`Screen.neverRemoves`). -/
@[expose]
def Screener.neverRemoves {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.neverRemoves Sc.changes }

/-- A wrong screener: one whose updates name each line that went twice (`Screen.removedTwice`). -/
@[expose]
def Screener.removedTwice {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.removedTwice Sc.changes }

/-- A wrong screener: one whose updates carry the cursor whether or not it moved
(`Screen.alwaysCursor`). -/
@[expose]
def Screener.alwaysCursor {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.alwaysCursor Sc.changes }

/-- A wrong screener: one whose updates carry the title whether or not it changed
(`Screen.alwaysTitle`). -/
@[expose]
def Screener.alwaysTitle {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with changes := Screen.alwaysTitle Sc.changes }

/-- A wrong screener: one whose frames are numbered one less than asked (`Table.zeroBased`). -/
@[expose]
def Screener.zeroBased {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.zeroBased Sc.frames }

/-- A wrong screener: one whose frames have no window title (`Table.untitled`). -/
@[expose]
def Screener.untitledFrames {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.untitled Sc.frames }

/-- A wrong screener: one whose frames carry each row they replace twice (`Table.rowsTwice`). -/
@[expose]
def Screener.rowsTwice {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with frames := Table.rowsTwice Sc.frames }

/-- A wrong screener: one whose logs count none of the entries they drop (`Log.uncounted`). -/
@[expose]
def Screener.uncountedLog {V : Type} (Sc : Screener V) : Screener V :=
  { Sc with push := Log.uncounted }

end Linger.App.Serve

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
  { C with table := C.table.dropLast, helpLines := C.table.dropLast.map C.helpLine }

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
      (C.lookup word).map fun command => { command with options := [], operands := "" } }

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
    table := C.table.map fun command =>
      if command.op = .kill then { command with options := command.options ++ ["--force"] }
      else command }

/-- A wrong command line: one whose table leaves `--resurrect` out of `ls`'s options, which its
lines still give, so that help does not show it. -/
@[expose]
def Cli.undocumented (C : Cli) : Cli :=
  { C with
    table := C.table.map fun command =>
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
  { C with fields := C.fields.map fun f => { f with owner := .linger, role := "" } }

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

end Linger.App
