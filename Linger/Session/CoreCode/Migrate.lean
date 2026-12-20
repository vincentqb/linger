module

public import Linger.Session.CoreSpec.Migrate
public import Linger.Os.CoreSpec
import Linger.Session.CoreSpec.Names
import Linger.Os.CoreCode.Env

public section

/-! # Linger.Session.Migrate — an older linger's state, moved whole

A migration plans from the old place's groups, one for each session ID, and from what the state
directory it moves them to holds: a group that moves (`Group.moving`) moves whole, each of its
names to the first of that name's candidates that the directory does not go by, that no name given
before took and that is no ID arriving with it but its own (`firstFree`, `assign`), and the lock
files and names entries of a group that no process holds and that has no record go (`plan`).
Everything else stays where it is. A file is of the session whose ID its name holds (`File.id`), a
migration reads no directory of the old place that is not the user's own alone to write in
(`judge`), and it tells what it does not move and why, and what it moved. -/

namespace Linger.Session.Migrate

/-- Whether a group's lock files and names entries go: no process holds it and it has no record. -/
def Group.stale (g : Group) : Bool := !g.held && g.records.isEmpty

/-- The first of `name`'s candidates (`Names.candidate`), for k = 1, 2 and on, that `taken` does
not hold: it looks among the first `taken.length + 2`, one of which is always free, since no two
from the second on are the same name (`Migrate.firstFree_first`). -/
def firstFree (taken : List String) (name : String) : String :=
  (((List.range (taken.length + 2)).map fun i => Names.candidate name (i + 1)).find? fun c =>
        !taken.contains c).getD
    (Names.candidate name 1)

/-- The names a migration gives `names`, in order, each the first of its candidates that neither
`taken` holds, nor a name given before took, nor is one of the IDs `ids` that arrive with it, but
the name itself where it is one (`firstFree`). -/
def assign (ids taken : List String) : List String → List (String × String)
  | [] => []
  | name :: rest =>
    (name, firstFree (taken ++ ids.filter (· != name)) name) ::
      assign ids (taken ++ [firstFree (taken ++ ids.filter (· != name)) name]) rest

/-- **What a migration does**, of the old place's groups and of what the target holds: every file
of each group that moves (`Group.moving`), in the groups' order, each of its names under the name
`assign` gives it, of what the target goes by and of the IDs of the groups that move, and the lock
files and the names of each group whose locks go (`Group.stale`). -/
def plan (old : List Group) (target : Target) : Plan where
  moves := old.flatMap fun g => if g.moving target then g.files else []
  names :=
    assign ((old.filter (·.moving target)).map Group.id) target.taken
      (old.flatMap fun g => if g.moving target then g.names else [])
  removes := old.flatMap fun g => if g.stale then g.locks else []
  unnames := old.flatMap fun g => if g.stale then g.names else []

/-! ## The session a file is of -/

/-- `r`, a name's characters in reverse, without `suffix`, which it ends with; none where it does
not end with it. -/
def dropRev (suffix : String) (r : List Char) : Option (List Char) :=
  if suffix.toList.reverse.isPrefixOf r then some (r.drop suffix.length) else none

/-- `r`, a name's characters in reverse, without the decimal digits it ends with, one at least;
none where it ends with none. -/
def dropDigitsRev (r : List Char) : Option (List Char) :=
  let rest := r.dropWhile Char.isDigit
  if rest.length < r.length then some rest else none

/-- `r`, a name's characters in reverse, without the nonce it ends with, a process ID, `-` and a
number, as a command makes the name of its request's report its own and `Os.Shell.createFile` the
name of a temporary file; none where it ends with none. -/
def dropNonceRev (r : List Char) : Option (List Char) :=
  (dropDigitsRev r).bind fun r => (dropRev "-" r).bind dropDigitsRev

/-- The names, each in reverse, of the files whose writers keep a file of the name `r`, in reverse,
beside them: `r` itself, the file it replaces whole (`.tmp`, `Os.Shell.replaceFile`), the one it
creates (`.<nonce>.new`, `Os.Shell.createFile`), and the report of a request, which it is the
ticket or the wait lock of (`.ticket`, `.wait`). -/
def ownersRev (r : List Char) : List (List Char) :=
  r ::
    [dropRev ".tmp" r, dropRev ".ticket" r, dropRev ".wait" r,
          ((dropRev ".new" r).bind dropNonceRev).bind (dropRev ".")].filterMap
      id

/-- **The session ID a file of a state directory is of**, as its name holds it: in the directory
itself `<id>.ckpt`, `<id>.end` and `<id>.final`; in `logs` `<id>.log`, `<id>.handoff`,
`<id>.start-<nonce>` and `<id>.takeover-<nonce>`; in `.locks` `<id>.lock` and `<id>.daemon`; each
but a log or a lock with the files its writers keep beside it (`ownersRev`), and the ID a key
(`Names.validKey`), the longest where two would do. Any other file, such as a names entry, the
names lock or a temporary file of no session's, is of none. -/
def File.id (f : File) : Option String :=
  let r := f.name.toList.reverse
  let found : List (List Char) :=
    if f.dir.isEmpty then
      (ownersRev r).flatMap fun o => [".ckpt", ".end", ".final"].filterMap (dropRev · o)
    else
      if f.dir == "logs" then
        (dropRev ".log" r).toList ++
          (ownersRev r).flatMap fun o =>
            (dropRev ".handoff" o).toList ++
              [".start-", ".takeover-"].filterMap fun s => (dropNonceRev o).bind (dropRev s)
      else if f.dir == ".locks" then [".lock", ".daemon"].filterMap (dropRev · r) else []
  ((found.map fun r => String.ofList r.reverse).filter Names.validKey).foldl
    (fun best id => if best.all (·.length < id.length) then some id else best) none

/-! ## The directories of the old place -/

/-- What a migration does with a directory of the old place, of what is there (`judge`). -/
inductive Judged where
  /-- Nothing is there, so nothing below it is to move: it reads no further, and tells nothing. -/
  | absent
  /-- A directory of the user's own that no one else may write in, which it reads. -/
  | read
  /-- Anything else, which it does not read, nor anything below it, for this reason. -/
  | skip (why : String)
  deriving Repr, DecidableEq

/-- **How a migration judges a directory of the old place**, `dir`, running as the user `uid`, of
what is there, before it reads anything in it, as linger's environment policy tells it
(`Linger.Os.Env.Entry`): nothing there it does not read; a link, anything else that is not a
directory, and a directory another user owns it skips, since another user may have planted it, and
so does it one of the user's own that its group or others may write in, which another user may
have put a file in, saying how to let it read the directory, and one its owner may not read, write
in or enter; any other it reads. -/
def judge (uid : UInt32) (dir : String) : Linger.Os.Env.Entry → Judged
  | .missing => .absent
  | .link => .skip s!"it is {Linger.Os.Env.Refusal.link.words}, which another user may have planted"
  | .other =>
    .skip s!"it is {Linger.Os.Env.Refusal.notDirectory.words}, which another user may have planted"
  | .directory owner bits =>
    if owner != uid then
      .skip s!"it is {(Linger.Os.Env.Refusal.owner owner).words}, who may have planted it"
    else
      if Linger.Os.Env.othersWrite bits then
        .skip
          s!"its group or others may write in it (mode {Linger.Os.Env.octal bits}): chmod go-w \
            {dir}, or move it away"
      else
        if (Linger.Os.Env.ownerLacks bits).isEmpty then .read
        else .skip (Linger.Os.Env.Refusal.unusable bits).words

/-! ## What a migration tells

Each told case is a line a command writes to its standard error as it starts, and goes on: of the
old place `old`, the state directory `target` its sessions move to, and a session's name as a
title shows it (`Target.Name.shown`). -/

/-- What a command tells of the directory `dir` of the old place that it does not read (`judge`),
and why, so that the sessions below it stay there. -/
def skipTell (dir why : String) : String :=
  s!"linger: not reading {dir}, where an older linger kept its sessions: {why}"

/-- What a command tells of the session `name`, which stays in the old place since a process of an
older linger holds it: that it moves on the first command once it ends, whether its program exits
or that linger, run without HOME as it ran, kills it. -/
def heldTell (name old : String) : String :=
  s!"linger: session '{name}' stays in {old}, where a process of an older linger holds it; it \
    moves once it ends, on the next command, as its program exits or as that linger, run without \
    HOME, kills it (env -u HOME <that linger> kill {name})"

/-- What a command tells of the session `name`, which stays in the old place since the target
already holds `what` of its ID, a file or a name that leads to it (`Group.blocked`). -/
def blockedTell (name old target what : String) : String :=
  s!"linger: session '{name}' stays in {old}: {target} already has {what}"

/-- What a command tells of a session that moved under the name `new`, since the target goes by
its name there, `name`. -/
def renamedTell (name new target : String) : String :=
  s!"linger: moved session '{name}' as '{new}': {target} already has '{name}'"

/-- What a command tells of the session `name`, which stays in the old place since its move failed
as `why` says, after it took back what it had placed. -/
def failedTell (name old why : String) : String :=
  s!"linger: session '{name}' stays in {old}: its move failed: {why}"

/-- What a command tells of the session `name`, which moved whole, when the old place keeps `what`
of it, a file or an entry it could not remove, and why, which the user may remove. -/
def leftTell (name old what : String) : String :=
  s!"linger: moved session '{name}', but {old} keeps {what}"

/-- What a command tells once it moved `count` sessions, one at least, from the old place, so that
none appears where it lists sessions unexplained. -/
def movedTell (count : Nat) (old target : String) : String :=
  s!"linger: moved {count} {if count == 1 then "session" else "sessions"} of an older linger from \
    {old} to {target}"

/-- What a command tells when another process holds the old place's names lock for as long as a
rename waits for it: that it read nothing there, and that a later command moves its sessions. -/
def busyTell (old : String) : String :=
  s!"linger: not moving the sessions in {old} yet: another process is changing their names; a \
    later command moves them"

end Linger.Session.Migrate
