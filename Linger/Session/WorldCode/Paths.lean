module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Hold
import Linger.Session.CoreCode.Names
import Linger.Session.CoreCode.Process
import Linger.Session.CoreCode.Sockets
public import Linger.Session.CoreSpec.Names
import Os.WorldCode
import Linger.Target.CoreCode.Name
import Linger.Target.CoreSpec

public section

/-! # Linger.Session.Shell.Paths — where sockets, checkpoints and logs live

Resolution order:
* sockets: `$LINGER_DIR` > `$XDG_RUNTIME_DIR/linger` > `/tmp/linger-$UID`
* state: `$LINGER_DIR` > `$XDG_STATE_HOME/linger/<host>` > `<home>/.local/state/linger/<host>`,
  the home being HOME when it is an absolute path, else the account's (`home`), and nowhere
  without one, where linger refuses (`Env.stateRefusal`)

An empty XDG value falls through to the next fallback, and so does a relative one, which the XDG
Base Directory Specification says to ignore. `LINGER_DIR` is an explicit override even when
empty. A variable read here whose bytes are not UTF-8 is refused, naming it, and never read as
unset or as another text (`pathVar`, `xdgVar`): LINGER_DIR always, an absolute XDG value and HOME
where the resolution reaches them. The sockets' last fallback is `/tmp`, not `$TMPDIR`: like
tmux's `/tmp/tmux-$UID`, it is a short, stable location that every login context of the same
user agrees on, and `LINGER_DIR` overrides it. The state's is never `/tmp`, which a reboot or a
cleaner empties, but the account's home, where the state of every login context of the user
agrees too (`Env.stateDir`). A caller that names its namespace,
as the Lean API's does, replaces all of this for the process (`withDirs`), and the daemons it
begins work in that namespace too (`childArgs`).

linger keeps nothing in one of these directories before it has judged it as its environment
policy does (`Linger.Os.Env.dirUse`, `user_alone`, `ensureDir`): it uses only a directory of the
user's own that no one else may enter, and makes 0700 one that is missing. One the person named,
`$LINGER_DIR`, may be reached through a link, and linger never changes it: it refuses one its
group or others may enter, or its owner may not read, write in or enter. One linger chose may not
be a link, since another user may plant one where linger chose a directory, and linger closes it
to everyone else, 0700, when it is open to anyone else: `/tmp/linger-$UID`,
`$XDG_RUNTIME_DIR/linger`, `<host>` below `$XDG_STATE_HOME/linger` or `<home>/.local/state/linger`,
and the state's `.locks`, `logs` and `names` (`Place`). A namespace a caller names is the
person's, but where it is the environment's, as the command line's is, whose chosen directories
stay chosen (`placeOf`). The owner and the kind come from the descriptor that holds the directory,
and so does a mode linger gives it, so nothing can put another directory in its place between the
look and the use; a daemon begun in a namespace the person named judges it again, after the
command that began it, and under `/tmp`'s sticky bit no other user can move or replace an entry of
the user's.

Every path is keyed by a session's ID (`Linger.Session.Names`): a valid name, which is the ID of
every session whose name was free when it was created, an older linger's sessions among them, or
a fresh ID. Every key must already be one before touching a path. Invalid input is rejected,
never converted into another session's key.
-/

namespace Linger.Session.Shell.Paths

open Linger.Target.Name (sanitize)

/-- A namespace: the directory of its sockets and their name locks, and the directory of its
state. -/
structure Dirs where
  /-- Sockets and their name locks. -/
  sockets : String
  /-- Checkpoints, end records, final screens, names, logs and reports. -/
  state : String
  deriving Repr, DecidableEq

/-- The namespace `withDirs` named for this process, which replaces the environment's. -/
private initialize named : IO.Ref (Option Dirs) ←
  IO.mkRef none

/-- How linger reads the variable `name` of this process's environment, which names a path, as
`policy` reads its bytes (`Env.pathOf`, `Env.xdgOf`): of the entries as this process's exec gave
them (`Os.Shell.environ`), the value of the first that sets `name`, as `getenv` finds it
(`Start.valueOf`). -/
def readPath (policy : Option (List UInt8) → Linger.Os.Env.PathRead) (name : String) :
    IO Linger.Os.Env.PathRead := do
  return policy
      (Linger.Session.Start.valueOf ((← Os.Shell.environ).toList.map (·.data.toList)) name)

/-- The value of the variable `name`, which names a path, as `policy` reads it (`readPath`): its
text, or none when it reads as unset; one whose bytes are not UTF-8 throws why, naming it
(`Env.unreadableWhy`), so that linger refuses it and never reads it as unset or as another text. -/
private def valueAs (policy : Option (List UInt8) → Linger.Os.Env.PathRead) (name : String) :
    IO (Option String) := do
  match (← readPath policy name).value name with
  | .ok value =>
    return value
  | .error why =>
    throw (IO.userError why)

/-- A variable that names a path, LINGER_DIR, HOME or SHELL, as linger reads one (`Env.pathOf`,
`valueAs`). -/
def pathVar (name : String) : IO (Option String) := valueAs Linger.Os.Env.pathOf name

/-- An XDG base directory variable, as linger reads one (`Env.xdgOf`, `valueAs`): a relative one,
an empty one included, as unset. -/
def xdgVar (name : String) : IO (Option String) := valueAs Linger.Os.Env.xdgOf name

/-- A directory linger keeps sockets or state in, as linger reaches it: below `base`, the names
`chosen`, outermost first, each a directory linger chose, which must be a real one. `base` is the
directory the person named when `named`, which may be reached through a link and which linger
never changes, and otherwise one the system or the person keeps that linger's go below, `/tmp`,
`$XDG_RUNTIME_DIR`, `$XDG_STATE_HOME/linger` or `<home>/.local/state/linger`, which linger makes
when it is missing and never judges. -/
structure Place where
  /-- The directory the person named, or the one that linger's go below. -/
  base : String
  /-- Whether the person named `base`: LINGER_DIR or a namespace a caller named (`withDirs`). -/
  named : Bool
  /-- The names below `base` that linger chose, outermost first. -/
  chosen : List String
  deriving Repr, DecidableEq

/-- The directory `dir`, which the person named, as it is. -/
def Place.ofNamed (dir : String) : Place := { base := dir, named := true, chosen := [] }

/-- The path of a place's directory: its base, then each name linger chose below it. -/
def Place.path (p : Place) : String := p.chosen.foldl (fun dir name => s!"{dir}/{name}") p.base

/-- The directory `name` below a place's, which linger chose. -/
def Place.below (p : Place) (name : String) : Place := { p with chosen := p.chosen ++ [name] }

/-- The place of the sockets' directory, of LINGER_DIR's value, XDG_RUNTIME_DIR's as linger reads
it, an absolute one or none (`xdgVar`), and the user's id, `uid`: the directory LINGER_DIR names,
which the person named, else `linger` below `$XDG_RUNTIME_DIR`, else `linger-$UID` below `/tmp`,
names linger chose. -/
def Place.ofSockets (dir runtime : Option String) (uid : UInt32) : Place :=
  match dir, runtime with
  | some dir, _ => .ofNamed dir
  | none, some runtime => { base := runtime, named := false, chosen := ["linger"] }
  | none, none => { base := "/tmp", named := false, chosen := [s!"linger-{uid}"] }

/-- Where the environment keeps sockets and their name locks (`Place.ofSockets`), reading
XDG_RUNTIME_DIR only where LINGER_DIR is unset. A variable it reads whose bytes are not UTF-8
throws, naming it (`pathVar`, `xdgVar`). -/
private def socketPlace : IO Place := do
  let dir ← pathVar "LINGER_DIR"
  let runtime ←
    if dir.isSome then
      pure none
    else
      xdgVar "XDG_RUNTIME_DIR"
  return Place.ofSockets dir runtime (← Os.Shell.getuid)

/-- The home of the account linger runs as, as the account database had it when this process first
asked (`entryHome`), since the database does not change under a process. -/
private initialize entryRef : IO.Ref (Option String) ←
  IO.mkRef none

/-- The home of the account linger runs as, as the account database has it, `""` where it has
none (`Os.Shell.accountHome`), read of the database once for each process. -/
def entryHome : IO String := do
  if let some home← entryRef.get then
    return home
  let home ← Os.Shell.accountHome
  entryRef.set (some home)
  return home

/-- The one home linger reads, for its state, the remote hosts file, a resume and a save's `~`
(`Env.homeDir`): HOME when it is an absolute path, else the account's when that is one
(`entryHome`), else none. A HOME whose bytes are not UTF-8 throws why, naming it (`pathVar`). -/
def home : IO (Option String) := do
  return Linger.Os.Env.homeDir (← pathVar "HOME") (some (← entryHome))

/-- The place of the state directory the environment names (`Env.stateDir`), as `stateDir` reaches
it without a named namespace: the directory LINGER_DIR names, which the person named, or `host`
below the base linger chose, `$XDG_STATE_HOME/linger` or `<home>/.local/state/linger`; and where it
names none, as where there is no home, why linger refuses, before it keeps anything
(`Env.stateRefusal`). -/
def Place.ofState : Option Linger.Os.Env.StateDir → Except String Place
  | some (.named dir) => .ok (.ofNamed dir)
  | some (.chosen base host) => .ok { base, named := false, chosen := [host] }
  | none => .error Linger.Os.Env.stateRefusal

/-- Sockets and their name locks: the named namespace's, else the environment's (`socketPlace`),
`$LINGER_DIR` verbatim, else `$XDG_RUNTIME_DIR/linger` when that is an absolute path, else
`/tmp/linger-$UID`. A variable it reads whose bytes are not UTF-8 throws, naming it (`pathVar`,
`xdgVar`). -/
def socketDir : IO String := do
  if let some d← named.get then
    return d.sockets
  return (← socketPlace).path

/-- Where the environment keeps the state (`Place.ofState`), reading XDG_STATE_HOME only where
LINGER_DIR is unset, and the home only where neither names the state's directory. Where there is
no home it throws why (`Env.stateRefusal`), and so does a variable it reads whose bytes are not
UTF-8, naming it (`pathVar`, `xdgVar`). -/
private def statePlace : IO Place := do
  let dir ← pathVar "LINGER_DIR"
  let stateHome ←
    if dir.isSome then
      pure none
    else
      xdgVar "XDG_STATE_HOME"
  let reached ←
    if dir.isSome || stateHome.isSome then
      pure none
    else
      home
  let host := sanitize (← Os.Shell.gethostname)
  IO.ofExcept (Place.ofState (Linger.Os.Env.stateDir dir stateHome reached host))

/-- Checkpoints and logs. The default is namespaced by hostname: a
network-mounted `$HOME` is shared between machines, and two hosts each
running a session called `work` would otherwise clobber one another's
checkpoint — and resuming machine B's terminal on machine A is wrong
anyway (different working tree, different process world). An explicit
`LINGER_DIR` is taken verbatim: an override is an instruction, not an
accident. The named namespace's comes first, else the environment's (`statePlace`). -/
def stateDir : IO String := do
  if let some d← named.get then
    return d.state
  return (← statePlace).path

/-- The namespace this process works in: the named one, else the environment's. -/
def dirs : IO Dirs := do
  return { sockets := ← socketDir, state := ← stateDir }

/-- The namespace a linger of a build before this one works in, run with this process's
environment: such a build read each variable as `IO.getEnv` does, one whose bytes are not UTF-8 as
another text, with U+FFFD, a relative XDG base directory or HOME as the directory it names from the
invocation's, and an unset or empty HOME as no home, with its state below `/tmp/linger-$UID`, and
one before the build that read an empty `XDG_RUNTIME_DIR` as unset, `early`, read that as the
directory `/linger`. No such build reads a named namespace (`withDirs`). -/
private def olderDirs (early : Bool) : IO Dirs := do
  if let some d← IO.getEnv "LINGER_DIR" then
    return { sockets := d, state := d }
  let uid ← Os.Shell.getuid
  let host := sanitize (← Os.Shell.gethostname)
  let runtime := (← IO.getEnv "XDG_RUNTIME_DIR").filter fun d => early || !d.isEmpty
  let stateHome := (← IO.getEnv "XDG_STATE_HOME").filter (!·.isEmpty)
  let home := (← IO.getEnv "HOME").filter (!·.isEmpty)
  let sockets := (runtime.map (s!"{·}/linger")).getD s!"/tmp/linger-{uid}"
  let state :=
    match stateHome, home with
    | some d, _ => s!"{d}/linger/{host}"
    | none, some home => s!"{home}/.local/state/linger/{host}"
    | none, none => s!"/tmp/linger-{uid}/state/{host}"
  return { sockets, state }

/-- Whether a linger of a build before this one, run with this process's environment, would work
in another namespace than this process (`olderDirs`): one of a build before the one that read an
empty `XDG_RUNTIME_DIR` as unset, or of one after it, which read a relative XDG base directory or
HOME as a directory, an unset or empty HOME as no home and a variable whose bytes are not UTF-8 as
another text. -/
def misreadByOlder : IO Bool := do
  let now ← dirs
  return (← olderDirs true) != now || (← olderDirs false) != now

/-- Run `action` in the namespace `d`, whatever the environment names, and then in the one named
before. A process works in one namespace at a time. -/
def withDirs {α : Type} (d : Dirs) (action : IO α) : IO α := do
  let before ← named.get
  named.set (some d)
  try
    action
  finally
    named.set before

/-- Whether this process works in a namespace a caller named (`withDirs`), not the environment's. -/
def isNamed : IO Bool := do
  return (← named.get).isSome

/-- The words that come first in the command line of a linger this process begins, a daemon or
its new image, so that it works in this process's named namespace: `__dirs`, the sockets'
directory and the state's, or none when the environment names it (`Hold.Talk.within`). -/
def childArgs : IO (List String) := do
  return Session.talk.within ((← named.get).map fun d => (d.sockets, d.state))

/-- The state directory an upgraded image works in, of its session's ID, `id`, and the path of the
handoff it was handed, `path`: the directory that holds the `logs` that holds `<id>.handoff`, where
every build since 179 leaves it (`handoffPath`), so that the new image keeps the session's files
where the image it replaces kept them, whatever its own build reads of the environment, as where
an older build kept them below `/tmp`; none for a path of another shape. -/
def handedState (id path : String) : Option String :=
  (path.dropSuffix? s!"/logs/{id}.handoff").map (·.toString)

/-- What `Os.Shell.openDir` found at a path, as linger's environment policy tells it
(`Linger.Os.Env.dirUse`), opened through a link at the path's last name when `follow`: nothing,
once a link was followed, is a link that leads nowhere, which is not a directory. -/
private def entryOf (follow : Bool) : Os.Shell.DirFound → Linger.Os.Env.Entry
  | .missing => if follow then .other else .missing
  | .link => .link
  | .other => .other
  | .directory _ owner mode => .directory owner mode

/-- Make each missing directory above `path`, each its owner's alone (`Linger.Os.Env.dirMode`), as
`mkdir -p` makes them: those above a directory the person named and those of the system's below
which linger chose one, which linger does not judge. Something else in the place of one throws. -/
private def makeAbove (path : String) : IO Unit := do
  let mut above := if path.startsWith "/" then "/" else ""
  for name in ((path.splitOn "/").filter (!·.isEmpty)).dropLast do
    above := if above.isEmpty || above == "/" then above ++ name else above ++ "/" ++ name
    unless ← System.FilePath.isDir above do
      unless ← Os.Shell.makeDir Linger.Os.Env.dirMode above do
        unless ← System.FilePath.isDir above do
          throw (IO.userError s!"{above} is not a directory")

/-- Judge the directory at `path` for the user `uid` as linger's environment policy does
(`Linger.Os.Env.dirUse`, `user_alone`), through a link at its last name only where the person named
it, `named`, and do what it decides: where nothing is, make the directory, its owner's alone, with
each missing one above it (`makeAbove`), and judge what is there then; open through a link the
person named, and judge what it leads to; use a directory the policy takes as it is, and give one
linger chose that is open to anyone else exactly `Linger.Os.Env.dirMode`, through the descriptor
that holds it, whatever its path names by then; and refuse anything else, saying why, a directory
the person named that others may enter among them. The second look refuses what the policy would
make or open through again, which changed as linger made it. -/
private def settle (uid : UInt32) (named : Bool) (path : String) : IO Unit := do
  let first ← Os.Shell.openDir path false
  let decided := Linger.Os.Env.dirUse uid named (entryOf false first)
  if decided == .make then
    makeAbove path
    discard <| Os.Shell.makeDir Linger.Os.Env.dirMode path
  let follow := decided == .follow
  let found ←
    if decided == .make || follow then
      Os.Shell.openDir path follow
    else
      pure first
  try
    match Linger.Os.Env.dirUse uid named (entryOf follow found), found with
    | .use, _ =>
      pure ()
    | .close, .directory fd _ _ =>
      Os.Shell.fchmod fd Linger.Os.Env.dirMode
    | .refuse why, _ =>
      throw (IO.userError s!"refusing the directory {path}: {why.words}")
    | _, _ =>
      throw (IO.userError s!"refusing the directory {path}: it changed as linger made it")
  finally
    if let .directory fd _ _ := found then
      Os.Shell.close fd

/-- Make sure of each directory of the place `p`, outermost first, as `settle` judges it for the
user linger runs as: its base, through a link there, when the person named it, and then each name
linger chose below it, never through one. A base the person did not name, the system's or the
one the state's `<host>` goes below, linger does not judge. -/
def ensurePlace (p : Place) : IO Unit := do
  let uid ← Os.Shell.getuid
  if p.named then
    settle uid true p.base
  let mut dir := p.base
  for name in p.chosen do
    dir := s!"{dir}/{name}"
    settle uid false dir

/-- The place of the directory `d`, one linger keeps sockets or state in: the environment's
(`socketPlace`, `statePlace`), or a name directly below its state, which linger chose, when `d` is
one of those, so that what linger chose of them stays chosen in a namespace that a caller names the
same, as the command line names the environment's (`withDirs`); else the named namespace's, which
its caller named, and a name directly below its state. Any other directory throws. -/
private def placeOf (d : String) : IO Place := do
  let within (sockets state : Place) : Option Place :=
    if sockets.path == d then some sockets
    else
      if state.path == d then some state
      else
        match (d.dropPrefix? (state.path ++ "/")).map (·.toString) with
        | some name => if name.isEmpty || name.contains '/' then none else some (state.below name)
        | none => none
  let given ← named.get
  let environment ←
    try
      pure (some (← socketPlace, ← statePlace))
    catch err =>
      if given.isSome then
        pure none
      else
        throw err
  if let some p := environment.bind fun (sockets, state) => within sockets state then
    return p
  if let some n := given then
    if let some p := within (.ofNamed n.sockets) (.ofNamed n.state) then
      return p
  throw (IO.userError s!"{d} is not a directory linger keeps sockets or state in")

/-- Make sure of the directory `d`, one linger keeps sockets or state in, as its place has it
(`placeOf`, `ensurePlace`): each directory of it linger makes is its owner's alone
(`Linger.Os.Env.dirMode`), and linger keeps nothing in one that is not a directory of the user's
own, closed to everyone else, nor in one a link leads to where linger chose the directory. -/
def ensureDir (d : String) : IO Unit := do
  ensurePlace (← placeOf d)

/-- The accepted names, as every diagnostic and help text states it. -/
def nameRule : String :=
  s!"text of at most {Linger.Target.Name.maxBytes} bytes, not blank, with no control \
    character, bidirectional control or @, not starting with -"

/-- Return `key` unchanged when it is a valid name or a fresh ID (`Names.validKey`), and throw
with `nameRule` otherwise; a key is never rewritten into another. -/
private def checkName (key : String) : IO String := do
  if Linger.Session.Names.validKey key then
    return key
  throw (IO.userError s!"invalid session name (use {nameRule})")

/-- `s` with the case of each ASCII letter swapped. -/
private def swapCase (s : String) : String :=
  s.map fun c => if c.isLower then c.toUpper else if c.isUpper then c.toLower else c

/-- On a case-insensitive filesystem, a different spelling must not open an
existing session. Check again after creating/locking or connecting to a path. A directory
that tells case apart has no entry under the swapped spelling, because linger writes only
lower-case suffixes, so there the existing entry is the exact spelling and two lookups
settle it; only a directory that finds the swapped spelling is listed (`Os.Shell.listFound`), and
a listing that finds no directory or fails throws, saying why. -/
def checkSpelling (path : String) : IO Unit := do
  let p := System.FilePath.mk path
  if ← p.pathExists then
    let dir := p.parent.getD "."
    let some file := p.fileName | return
    if ← (dir / swapCase file).pathExists then
      match ← Os.Shell.listFound dir.toString with
      | .found names =>
        unless names.contains file do
          throw (IO.userError "session name differs from an existing filename's spelling")
      | .missing =>
        throw (IO.userError s!"the directory {dir} went as {file} was looked up")
      | .failed why =>
        throw (IO.userError s!"the directory {dir} could not be listed: {why}")

/-- A session ID as a directory listing spells it, which is the spelling on disk, or as an upgraded
image was handed it, which the image it replaced spelled its paths with (`handed`), so its paths
need no `checkSpelling`. Only the listings below and `handed` make one. -/
structure Listed where private mk ::
  /-- The ID, spelled as on disk. -/
  name : String

/-- The session ID `id` an upgraded image was handed (`__upgraded`), once `checkName` accepts it,
taken as spelled: the image it replaced made sure of the session's directories and spelling as it
started, and listens on its socket, so the upgraded one derives the session's paths as a listing
does, with no second look, which a directory changed since would refuse, ending a session that
serves on. -/
def handed (id : String) : IO Listed := do
  return ⟨← checkName id⟩

/-- `dir/<name><suffix>`. A name a listing read is taken as spelled, in the directory the listing
made sure of (`listNames`), so its paths cost no system call; any other must pass `checkName`,
and then `checkSpelling` after `ensureDir` creates `dir`. -/
private def pathIn (dir name suffix : String) (listed : Bool) : IO String := do
  if listed then
    return s!"{dir}/{name}{suffix}"
  let name ← checkName name
  ensureDir dir
  let path := s!"{dir}/{name}{suffix}"
  checkSpelling path
  return path

/-- `dir/<name><suffix>` once `checkName` accepts `name`, after creating `dir` with
`ensureDir` and rejecting an existing entry spelled differently (`checkSpelling`). -/
private def namedPath (dir name suffix : String) : IO String := pathIn dir name suffix false

/-- The socket `socket` of the session `name`, as the process bundle's `listens` lists it in
`socketDir` (`Linger.Session.process`, `Session.listenPath`), so that the daemon listens on what the
bundle lists (`user_alone`) and nothing else. A name a listing read is taken as spelled, as `pathIn`
takes one; any other must pass `checkName`, and then `checkSpelling` after `ensureDir` creates
the directory. -/
private def socketIn (name : String) (socket : Linger.Session.Socket) (listed : Bool) : IO String :=
  do
  let dir ← socketDir
  if listed then
    return Linger.Session.listenPath (Linger.Session.process.listens dir name) socket
  let name ← checkName name
  ensureDir dir
  let path := Linger.Session.listenPath (Linger.Session.process.listens dir name) socket
  checkSpelling path
  return path

/-- The session's socket, `<name>.sock` in `socketDir`. -/
def socketPath (name : String) : IO String := socketIn name .clients false

/-- The session's keyboard, `<name>.keys` in `socketDir`, on which each client that types has a line
of its own to the session's holder (`Session.holder`). -/
def keysPath (name : String) : IO String := socketIn name .keys false

/-- The keyboard of a session a listing named. -/
def Listed.keysPath (n : Listed) : IO String := socketIn n.name .keys true

/-- The socket the session's daemon reads its program's `sd_notify` notifications from,
`<name>.notify` in `socketDir`, which its program's `NOTIFY_SOCKET` names. -/
def notifyPath (name : String) : IO String := socketIn name .notify false

/-- The notification socket of a session a listing named. -/
def Listed.notifyPath (n : Listed) : IO String := socketIn n.name .notify true

/-- The session's checkpoint, `<name>.ckpt` in `stateDir`. -/
def ckptPath (name : String) : IO String := do
  namedPath (← stateDir) name ".ckpt"

/-- The name's end record (`Linger.Session.Record`), `<name>.end` in `stateDir`. -/
def recordPath (name : String) : IO String := do
  namedPath (← stateDir) name ".end"

/-- The name's final screen, `<name>.final` in `stateDir`: what the screen showed when the name's
last session's program ended by itself, beside the end record that says how. -/
def finalPath (name : String) : IO String := do
  namedPath (← stateDir) name ".final"

/-- The session's name record, `<id>.name` in `stateDir`: the name that leads to the session with
ID `id`, which the command that gave it the name wrote (`Names.NameRecord`). -/
def namePath (id : String) : IO String := do
  namedPath (← stateDir) id ".name"

/-- Name-ownership lock (see `Os.Shell.flock`). Lives beside the socket: same directory
lifetime, same 0700 permissions. Its holder deletes it, holding it, once no record names the
name (`Locks.release`); `Os.Shell.flock` checks that the path still names the file it locked. -/
def lockPath (name : String) : IO String := do
  namedPath (← socketDir) name ".lock"

/-- Persistent checkpoint ownership, independent of the runtime directory. Its holder deletes it,
holding it, once no record names the name, as `lockPath`'s. A takeover looks for the descriptor
of the daemon it replaces that holds it (`Shell.Takeover`). -/
def stateLockPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/.locks") name ".lock"

/-- The session's daemon lock, `.locks/<name>.daemon` in `stateDir`, beside its checkpoint lock:
its daemon holds it exactly while it listens on its socket (`takeDaemonLock`), so that a process
of any runtime directory that shares the state directory tells a daemon, which holds the name's
locks for its life, from a process that holds them only for a while (`holderAt`). No reader takes
it: each only probes it (`Os.Shell.lockHeld`). A daemon takes it only while it holds the
checkpoint lock and lets it go first, so a holder of the checkpoint lock deletes its file
(`dropDaemonLock`), as no process holds it meanwhile. -/
def daemonLockPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/.locks") name ".daemon"

/-- The daemon's output log, `logs/<name>.log` in `stateDir`. -/
def logPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name ".log"

/-- Where the daemon a command began, for `start`, `resume` or `attach`, tells it what it did,
`logs/<name>.start-<nonce>` in `stateDir`: a name each command makes its own with `nonce`. -/
def startReportPath (name nonce : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name s!".start-{nonce}"

/-- Where the daemon a command began to take a session over from one that hands nothing over tells
the command how far it went (`Shell.Takeover`), `logs/<name>.takeover-<nonce>` in `stateDir`: a
name each command makes its own with `nonce`. -/
def takeoverReportPath (name nonce : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name s!".takeover-{nonce}"

/-- Where a daemon that upgrades leaves its handoff for the image that replaces it,
`logs/<name>.handoff` in `stateDir`; the new image reads it and removes it. -/
def handoffPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name ".handoff"

/-- The socket of a session a listing named. -/
def Listed.socketPath (n : Listed) : IO String := socketIn n.name .clients true

/-- The end record of a session a listing named. -/
def Listed.recordPath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".end" true

/-- The checkpoint of a session a listing named (`ckptPath`). -/
def Listed.ckptPath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".ckpt" true

/-- The name record of a session a listing named (`namePath`). -/
def Listed.namePath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".name" true

/-- The daemon lock of a session a listing named (`daemonLockPath`). -/
def Listed.daemonLockPath (n : Listed) : IO String := do
  pathIn ((← stateDir) ++ "/.locks") n.name ".daemon" true

/-- The lock at `path`: its descriptor, or `none` when another process holds it. A held lock
is tried again while `retry`, asked only after a failed attempt, holds. Recheck spelling after
the atomic acquisition unless a listing read the name, letting the lock go when that fails. -/
private def acquire (path : String) (retry : IO Bool) (listed : Bool) : IO (Option UInt32) := do
  let mut fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  while fd < 0 do
    unless ← retry do
      break
    fd ← Os.Shell.flock Linger.Os.Env.fileMode path
  if fd < 0 then
    return none
  let held := fd.toUInt64.toUInt32
  unless listed do
    try
      checkSpelling path
    catch err =>
      Os.Shell.close held
      throw err
  return some held

/-- Failed acquisition does not run the action. Always release after the action, including
startup/read exceptions. -/
private def withLockRetrying {α : Type} (path : String) (retry : IO Bool) (action : IO α)
    (listed : Bool := false) : IO α := do
  let some fd ←
    acquire path retry
        listed | throw (IO.userError s!"session is owned by another process ({path})")
  try
    action
  finally
    Os.Shell.close fd

/-- What a read of the names directory, `names/` in `stateDir`, finds now, once linger has judged
the state directory as it judges every one it keeps, making it where none is (`ensureDir`), so that
one linger keeps nothing in is refused before anything below it is looked at: no directory only
where the system says that none is there, which this does not make (`Os.Shell.lookFound`); why a
look or a listing of it failed (`Os.Shell.listFound`); and otherwise, once linger has judged the
names directory too, each file whose name holds a name (`entryName`), in the directory's order,
with what a read of its bytes found (`Os.Shell.readFound`): its bytes, no file for one removed as
this read, or why the read failed. -/
def namesRead : IO Linger.Session.Names.Read := do
  let state ← stateDir
  ensureDir state
  let dir := state ++ "/names"
  match ← Os.Shell.lookFound dir with
  | .missing =>
    return .missing
  | .failed why =>
    return .failed why
  | .found () =>
    ensureDir dir
    match ← Os.Shell.listFound dir with
    | .missing =>
      return .missing
    | .failed why =>
      return .failed why
    | .found names =>
      let mut files := #[]
      for name in names do
        if (Linger.Session.names.entryName name).isSome then
          let found : Os.Found (List UInt8) :=
            match ← Os.Shell.readFound s!"{dir}/{name}" with
            | .found bytes => .found bytes.data.toList
            | .missing => .missing
            | .failed why => .failed why
          files := files.push (name, found)
      return .found files.toList

/-- The names table the names directory, `names/` in `stateDir`, holds now, as
`Session.Names.readable` reads what a read of it found (`namesRead`) through the names directory
`names_one_to_one` states (`Linger.Session.names`): each file whose name holds a name
(`entryName`), with its bytes, which hold its ID (`idOf`). A file removed or unreadable while this
reads is left out, which a command's look at its name refuses (`Names.lookup`), and a names
directory that is not there holds none, and is not made; one that cannot be listed throws, saying
why. -/
def namesTable : IO Linger.Session.Names.Table := do
  match ← namesRead with
  | .failed why =>
    throw (IO.userError s!"the names directory could not be listed: {why}")
  | read =>
    return Linger.Session.Names.readable Linger.Session.names read

/-- Whether an entry of the names directory may lead to `id`: one of the names table a read of it
found whole does (`Session.Names.wholeOf`), and so may any entry of a read that is not whole, as
one that could not be read, so that no lock file goes for an ID such an entry may name. -/
private def entryLeadsTo (id : String) : IO Bool := do
  match
    Linger.Session.Names.wholeOf Linger.Session.names.entryName Linger.Session.names.idOf
      (← namesRead) with
  | .ok table =>
    return table.any (·.2 == id)
  | .error _ =>
    return true

/-- Whether a file may be at `path`, as linger reads a look at one of a session's files: none only
where the system says that nothing is there, `ENOENT` (`Os.Shell.lookFound`), and one where the
look failed otherwise, which tells nothing of what is there, so that nothing linger does for a file
that is gone is done for one it could not look at. -/
def thereAt (path : String) : IO Bool := do
  return !((← Os.Shell.lookFound path) matches .missing)

/-- Whether the lock files of an ID go as a process that holds them lets them go: whether no
socket, checkpoint or end record has it, at the paths `socket`, `checkpoint` and `ending`, a look
that failed otherwise than ENOENT counting as one that found the file (`thereAt`), and no names
entry leads to it, a read of the names directory that is not whole counting as one whose entry
does (`entryLeadsTo`), as `Locks.release` decides of the ID's lock file. -/
private def lockFilesGo (name socket notify checkpoint ending : String) : IO Bool := do
  let only := fun (present : Bool) => if present then [name] else []
  let records : Linger.Session.Records :=
    { sockets := only (← thereAt socket), notifies := only (← thereAt notify),
      checkpoints := only (← thereAt checkpoint), endings := only (← thereAt ending),
      entries := only (← entryLeadsTo name), locks := [name] }
  return !(Linger.Session.names.release records name).locks.contains name

/-- Delete the daemon lock file at `path`, if there is one, as a holder of the session's checkpoint
lock does once no record names the name, and as a takeover that took the daemon lock does once it
lets it go, giving the session back to the daemon it stopped (`Shell.Takeover`): no process holds
the daemon lock meanwhile, since a daemon takes it only while it holds the checkpoint lock and lets
it go first (`takeDaemonLock`), and a probe only reads it (`Os.Shell.lockHeld`), so nobody is left
holding a lock its path no longer names. -/
def dropDaemonLock (path : String) : IO Unit := do
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()

/-- Act as the session's owner: take the socket lock at `socket`, then the checkpoint lock at
the path `checkpoint` gives, and run `action` only when `Claim.enters` says a process holding
them may, which `Claim.Reachable` models, with the descriptors that hold them. Both locks are let
go after the action, in reverse order, whatever it does; the checkpoint lock is tried only once
the socket lock is taken. Holding each, a process first deletes its file when `release` says no
record names the name (`Os.Shell.unlinkHeld`), and holding the checkpoint lock, the daemon lock's
at the path `daemon` gives before its own (`dropDaemonLock`), so every lock file names a session
or an ending (`locks_named`). -/
private def withOwnership {α : Type} (socket : String) (checkpoint daemon : IO String)
    (retry : IO Bool) (listed : Bool) (release : IO Bool) (action : List UInt32 → IO α) : IO α := do
  let held ← acquire socket retry listed
  try
    let (state, refused) ←
      match held with
      | none =>
        pure (none, socket)
      | some _ =>
        do
          let path ← checkpoint
          pure (← acquire path retry listed, path)
    try
      unless Linger.Session.names.enters held.isSome state.isSome do
        throw (IO.userError s!"session is owned by another process ({refused})")
      action (held.toList ++ state.toList)
    finally
      if let some fd := state then
        try
          if ← release then
            dropDaemonLock (← daemon)
            Os.Shell.unlinkHeld fd refused
        finally
          Os.Shell.close fd
  finally
    if let some fd := held then
      try
        if ← release then
          Os.Shell.unlinkHeld fd socket
      finally
        Os.Shell.close fd

/-- One attempt: a held lock fails at once. Only a starting daemon (`withSessionLockHeld`) and an
offline read whose answer rests on the name (`withSessionLockBy`, `Listed.withLockBy`) retry. -/
def withLock {α : Type} (path : String) (action : IO α) : IO α :=
  withLockRetrying path (pure false) action

/-- Whether the lock files of `name` go as their holder lets them go (`lockFilesGo`). -/
private def release (name : String) : IO Bool := do
  lockFilesGo name (← socketPath name) (← notifyPath name) (← ckptPath name) (← recordPath name)

/-- All daemon lifetimes and offline reads take both locks in the same order.
Either shared socket storage or shared checkpoint storage excludes another owner.
`retry` applies to both acquisitions. -/
def withSessionLockRetrying {α : Type} (name : String) (retry : IO Bool) (action : IO α) : IO α :=
  do
  withOwnership (← lockPath name) (stateLockPath name) (daemonLockPath name) retry false
      (release name) fun _ => action

/-- `withSessionLockRetrying`, giving the action the descriptors that hold the two locks, as a
daemon that upgrades keeps them open for the image that replaces it. -/
def withSessionLockHeld {α : Type} (name : String) (retry : IO Bool) (action : List UInt32 → IO α) :
    IO α := do
  withOwnership (← lockPath name) (stateLockPath name) (daemonLockPath name) retry false
      (release name) action

/-- Both locks, one attempt each: an offline look that its caller repeats, or one whose failure
leaves the name as it is. -/
def withSessionLock {α : Type} (name : String) (action : IO α) : IO α :=
  withSessionLockRetrying name (pure false) action

/-- The words `withOwnership` and `withLockRetrying` refuse with, before the lock's path, where an
attempt finds a lock of the session held, as `acquire` reads every failure of its attempt. -/
private def heldWords : String := "session is owned by another process ("

/-- `withSessionLock`, `none` where an attempt at one of the session's locks finds it held, one
attempt each, so that the action does not run (`heldWords`), as where a start holds the claim of
a fresh ID or a daemon holds its session: a write that gives way to whoever holds them. Any other
failure throws, and so does one of the action, which ran. -/
def withSessionLockIfFree {α : Type} (name : String) (action : IO α) : IO (Option α) := do
  let entered ← IO.mkRef false
  try
    withSessionLock name do
        entered.set true
        some <$> action
  catch err =>
    if !(← entered.get) && (toString err).startsWith heldWords then
      return none
    throw err

/-- Who holds a lock of a session, which an attempt found held: a daemon, which holds its name for
its life, when one holds its daemon lock at `daemonPath`, as a daemon does exactly while it
listens, in whichever runtime directory shares the state directory (`Os.Shell.lockHeld`), or, the
daemon lock free, answers on the session's socket at `sockPath`, in this runtime directory, as one
does before it takes that lock and as an older linger's does, which takes none, or listens there
with its queue of connections full, as a stopped daemon's fills, which a nonblocking connect tells
at once (`Process.unreached`), so that no look waits on a daemon that takes no connection;
otherwise a process that holds it only for a while: an offline reader while it reads, or a daemon
before it listens and once it has stopped. The probe comes first, and wakes no daemon, so a
summary that finds a daemon there reads what it published without waking it. A connect that
fails for any other reason (`Os.Connect.Failure.failed`), as one to a socket this process may not
reach, proves nothing, and a claim reads it as such a process, which it only waits for; the
sweep's probe of the same socket reads it the other way, as a daemon (`unheardAt`), since a sweep
that took it for none would remove a live session's socket, by which alone it is reached. -/
def holderAt (sockPath daemonPath : String) : IO Linger.Session.Claim.Holder := do
  if ← Os.Shell.lockHeld daemonPath then
    return .daemon
  match ← Os.Shell.unixConnect sockPath true with
  | .ok live =>
    Os.Shell.close live
    return .daemon
  | .error failure =>
    return if Linger.Session.process.unreached failure == .absent then .transient else .daemon

/-- **Whether nothing listens on the socket of the session `name`**, its ID, as a sweep asks before
it removes the ID's socket and its notification socket (`Names.sweepId`): only where the look
proves it, the daemon lock free (`Os.Shell.lockHeld`) and a nonblocking connect to the socket
refused, as a socket no process listens on refuses it and, on Linux, a path that is no socket, or
finding nothing at the path. An accepted connect, which it closes at once, a full queue and any
other failure are a daemon, and so is a look that throws: unlike `holderAt`, which a claim asks, it
reads a failure that proves nothing as a holder, since a stale socket left behind costs little and
a live session whose socket goes can no longer be reached. XNU refuses a connect to a full queue as
it refuses one to a socket no process listens on, so there only the daemon lock keeps a stopped
daemon's socket, and only within the daemon's own state directory. -/
def unheardAt (name : String) : IO Bool := do
  try
    if ← Os.Shell.lockHeld (← daemonLockPath name) then
      return false
    match ← Os.Shell.unixConnect (← socketPath name) true with
    | .ok live =>
      Os.Shell.close live
      return false
    | .error .refused | .error .missing =>
      return true
    | .error _ =>
      return false
  catch _ =>
    return false

/-- The lock of the daemon lock file at `path`, spelled as on disk when `listed`, tried again
every 10 ms until `Os.hangMs` has passed (`takeDaemonLock`). -/
private def takeDaemonLockAt (path : String) (listed : Bool) : IO (Option UInt32) := do
  let deadline := (← Os.Shell.monotonicMs) + Os.hangMs
  acquire path (Os.Shell.nap deadline 10) listed

/-- Take the daemon lock of the session `name` (`daemonLockPath`), as its daemon does once it
listens on the session's socket, holding the name's locks: the descriptor that holds it, which the
daemon lets go just before it stops listening, so it holds it only while it listens. A probe holds
it, shared, only for its one attempt (`Os.Shell.lockHeld`), so a held lock is tried again every
10 ms until `Os.hangMs` has passed; `none` when it is held still: a daemon that starts or that an
upgrade began then serves without it, as an older linger's does, and a takeover gives the session
back to the daemon it stopped (`Shell.Takeover`). -/
def takeDaemonLock (name : String) : IO (Option UInt32) := do
  takeDaemonLockAt (← daemonLockPath name) false

/-- `takeDaemonLock` for a session an upgraded image was handed (`handed`): the lock of the file at
its path as spelled, with no second look. -/
def Listed.takeDaemonLock (n : Listed) : IO (Option UInt32) := do
  takeDaemonLockAt (← n.daemonLockPath) true

/-- What a process does about a lock of a session another process holds, as the names directory's
`onLock` decides (`Claim.moveOf`) from who holds it (`holderAt`) and whether `deadline`, on the
monotonic clock, has passed: it tells at once that a daemon holds the name, as one does for its
life, in whichever runtime directory, and waits for any other holder until the deadline, as an
offline reader holds the name only while it reads, which a loaded host slows and never changes. -/
def heldMove (sockPath daemonPath : String) (deadline : Nat) : IO Linger.Session.Claim.Move := do
  let holder ← holderAt sockPath daemonPath
  return Linger.Session.names.onLock (some holder) ((← Os.Shell.monotonicMs) ≥ deadline)

/-- Whether to try a lock of a session another process holds again: after 10 ms while the process
waits for its holder (`heldMove`), and never once it tells. -/
private def heldRetry (sockPath daemonPath : String) (deadline : Nat) : IO Bool := do
  match ← heldMove sockPath daemonPath deadline with
  | .wait =>
    Os.Shell.nap deadline 10
  | _ =>
    return false

/-- Both locks, each tried again while another process holds it, until `deadline`, on the
monotonic clock, unless a daemon holds the name (`heldRetry`): every offline read whose answer
rests on the name's files, which waits for another reader as long as its caller is patient, and
for no daemon. -/
def withSessionLockBy {α : Type} (name : String) (deadline : Nat) (action : IO α) : IO α := do
  withSessionLockRetrying name (heldRetry (← socketPath name) (← daemonLockPath name) deadline)
      action

/-- The name lock of a session a listing named, without retrying. -/
def Listed.withLock {α : Type} (n : Listed) (action : IO α) : IO α := do
  withLockRetrying (← pathIn (← socketDir) n.name ".lock" true) (pure false) action (listed := true)

/-- `Listed.withLock`, tried again while another process holds the lock, until `deadline`, on the
monotonic clock, unless a daemon holds the name (`heldRetry`): a listing's look at a socket no
daemon answers on, and a summary's at whether a daemon holds the name, which wait for an offline
reader as long as the listing waits. -/
def Listed.withLockBy {α : Type} (n : Listed) (deadline : Nat) (action : IO α) : IO α := do
  let path ← pathIn (← socketDir) n.name ".lock" true
  withLockRetrying path (heldRetry (← n.socketPath) (← n.daemonLockPath) deadline) action (listed :=
      true)

/-- Both locks of a session a listing named, each tried again while `retry` says so. A listing
makes sure of the directories it reads, not of the persistent lock directory, so this does. -/
private def Listed.withSessionLockRetrying {α : Type} (n : Listed) (retry : IO Bool)
    (action : IO α) : IO α := do
  withOwnership (← pathIn (← socketDir) n.name ".lock" true)
      (do
        let locks := (← stateDir) ++ "/.locks"
        ensureDir locks
        pathIn locks n.name ".lock" true)
      n.daemonLockPath retry true
      (do
        lockFilesGo n.name (← n.socketPath) (← n.notifyPath)
            (← pathIn (← stateDir) n.name ".ckpt" true) (← pathIn (← stateDir) n.name ".end" true))
      fun _ => action

/-- `withSessionLock` for a session a listing named. -/
def Listed.withSessionLock {α : Type} (n : Listed) (action : IO α) : IO α :=
  n.withSessionLockRetrying (pure false) action

/-- `withSessionLockBy` for a session a listing named. -/
def Listed.withSessionLockBy {α : Type} (n : Listed) (deadline : Nat) (action : IO α) : IO α := do
  n.withSessionLockRetrying (heldRetry (← n.socketPath) (← n.daemonLockPath) deadline) action

/-- Valid session IDs among `dir`'s entries ending in `suffix`, as the directory spells them, of
a listing that reports a failure partway (`Os.Shell.listFound`): a directory that is not there
holds none, and a listing that failed throws, saying why, never reading as the names it listed
before. -/
private def listNames (dir suffix : String) : IO (List Listed) := do
  ensureDir dir
  match ← Os.Shell.listFound dir with
  | .found names =>
    return names.filterMap fun name =>
        ((name.dropSuffix? suffix).map (·.toString)).bind fun key =>
          if Linger.Session.Names.validKey key then some ⟨key⟩ else none
  | .missing =>
    return []
  | .failed why =>
    throw (IO.userError s!"the directory {dir} could not be listed: {why}")

/-- Session IDs present as sockets, live or stale. -/
def listSocketNames : IO (List Listed) := do
  listNames (← socketDir) Linger.Session.socketSuffix

/-- Checkpoint IDs (resumable sessions after a reboot). -/
def listCkptNames : IO (List Listed) := do
  listNames (← stateDir) ".ckpt"

/-- The names of end records, each the last session to hold its name, or a saved tmux pane a
kill hid. -/
def listRecordNames : IO (List Listed) := do
  listNames (← stateDir) ".end"

/-- The names of lock files, in the runtime directory and in the state directory's `.locks`, the
daemon locks' among them, once each; a directory that is not there holds none, and is not made. -/
def listLockNames : IO (List Listed) := do
  let inDir := fun (dir suffix : String) => do
    if ← System.FilePath.isDir dir then
      listNames dir suffix
    else
      pure []
  let locks := (← stateDir) ++ "/.locks"
  let mut found ← inDir (← socketDir) ".lock"
  for n in (← inDir locks ".lock") ++ (← inDir locks ".daemon") do
    unless found.any (·.name == n.name) do
      found := found ++ [n]
  return found

end Linger.Session.Shell.Paths
