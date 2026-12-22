module

public import Linger.Session.CoreSpec.Frozen
public import Linger.Session.CoreSpec.Migrate
public import Linger.Session.CoreSpec.Values
public import Linger.Target.CoreSpec
public import Os.CoreSpec

public section

/-! # How a session's resources are claimed, and the names that lead to sessions' IDs

How daemons and offline readers claim a session's socket and checkpoint locks, and the names
table, whose names lead to sessions' IDs, with how `rename` decides, how a name that holds a
bidirectional control is renamed, which session a file of the state directory is of, which of
those files a sweep removes, an orphan's kept whole, and which entries a prune removes, each of
reads it found whole, where a read of the names directory leads a name, the names directory, what
it flushes as it changes, and those older lingers left. Bodies are exposed: each definition here is
its own specification. -/

/-! ## Claiming a session's resources

A resource identifies a stable lock inode, not a pathname string. The operating system decides which
attempts to take a lock succeed (`grant`), and the world claim `Exclusive`
(`Linger.Session.WorldSpec`) says that it grants only a free lock. A failed attempt leaves the state
unchanged, so a starting daemon that retries a held lock for a short time takes only `unchanged`
steps until it acquires. A daemon or offline reader enters when linger's decision `enters`, given
which of the lease's two locks it holds, lets it, and releases a lock only after leaving and
completing its cleanup.

The model permits acquisition, release and later reuse by different processes. The runtime
takes each lock with `flock` and asks the decision before it acts; that correspondence is tested
and source-gated, not proved. -/

namespace Linger.Session.Claim

/-- The socket and checkpoint resources a daemon or offline reader claims together. -/
structure Lease where
  /-- The socket's lock inode. -/
  socket : Nat
  /-- The checkpoint's lock inode. -/
  checkpoint : Nat
  deriving DecidableEq

/-- `resource` is the lease's socket or checkpoint resource. -/
@[expose]
def Lease.Uses (lease : Lease) (resource : Nat) : Prop :=
  resource = lease.socket ∨ resource = lease.checkpoint

/-- `locks` maps each resource to the actor holding its lock; `active` maps each actor to
the lease it has entered. -/
structure State where
  /-- The actor holding each resource's lock. -/
  locks : Nat → Option Nat
  /-- The lease each actor has entered. -/
  active : Nat → Option Lease

/-- No lock is held and no actor has entered. -/
@[expose]
def initial : State := ⟨fun _ => none, fun _ => none⟩

/-- `map` updated at `key` to `value`. -/
@[expose]
def put {α : Type} (map : Nat → α) (key : Nat) (value : α) : Nat → α := fun index =>
  if index = key then value else map index

/-- Whether a process that holds a session's socket lock (`socket`) and its checkpoint lock
(`checkpoint`) acts as its owner: exactly when it holds both. -/
@[expose]
def entersOf (socket checkpoint : Bool) : Bool := socket && checkpoint

/-- One step of any process, given which lock attempts the operating system grants (`grant`) and
linger's decision to enter a lease from whether the process holds its socket and its checkpoint
lock (`enters`). `enter` covers both daemon ownership and an offline reader's critical section.
`leave` means all resource access and cleanup have finished. -/
inductive Step (grant : State → Nat → Nat → Bool) (enters : Bool → Bool → Bool) :
    State → State → Prop where
  /-- The operating system grants an actor a resource's lock. -/
  |
  acquire (s : State) (actor resource : Nat) (granted : grant s actor resource = true) :
    Step grant enters s { s with locks := put s.locks resource (some actor) }
  /-- An idle actor enters a lease when linger decides it may. -/
  |
  enter (s : State) (actor : Nat) (lease : Lease) (idle : s.active actor = none)
    (decided :
      enters (s.locks lease.socket == some actor) (s.locks lease.checkpoint == some actor) = true) :
    Step grant enters s { s with active := put s.active actor (some lease) }
  /-- An actor leaves its lease after finishing all access and cleanup. -/
  |
  leave (s : State) (actor : Nat) : Step grant enters s { s with active := put s.active actor none }
  /-- An idle actor releases a lock it holds. -/
  |
  release (s : State) (actor resource : Nat) (owned : s.locks resource = some actor)
    (idle : s.active actor = none) :
    Step grant enters s { s with locks := put s.locks resource none }
  /-- A failed acquisition, or any step that changes nothing. -/
  | unchanged (s : State) : Step grant enters s s

/-- The states reached from `initial` by finitely many `Step`s. -/
inductive Reachable (grant : State → Nat → Nat → Bool) (enters : Bool → Bool → Bool) :
    State → Prop where
  /-- The start: nothing held, nobody active. -/
  | initial : Reachable grant enters initial
  /-- One more step from a reachable state. -/
  |
  next {before after} (reached : Reachable grant enters before)
    (step : Step grant enters before after) : Reachable grant enters after

/-- Who holds a session's lock that an attempt found held: a daemon that answers for the name, on
its socket in its runtime directory and to every runtime directory that shares its state
directory, which holds the name's locks for its life; or any other process, which holds them only
for a while: an offline reader while it reads, or a daemon before it answers and once it has
stopped answering. -/
inductive Holder where
  /-- A daemon that answers for the name. -/
  | daemon
  /-- A process that holds the lock only for a while. -/
  | transient
  deriving DecidableEq, Repr

/-- What a process does about a session's lock it tried to take. -/
inductive Move where
  /-- It took the lock: act on the name. -/
  | proceed
  /-- Try the lock again. -/
  | wait
  /-- Give the lock up and answer as for a name a live session holds: a listing lists it live,
  with its status unknown, and a command says that another process owns it. -/
  | live
  deriving DecidableEq, Repr

/-- What a process does about a session's lock, from who holds it, `none` when its attempt took
it, and whether the deadline of the read that waits for it has passed: it acts on a lock it took;
it gives a lock a daemon holds up at once, since the daemon holds it for its life and no wait
would end; and it tries a lock another process holds again until the deadline, since that holder
lets it go once it has read, and gives it up then. -/
@[expose]
def moveOf : Option Holder → Bool → Move
  | none, _ => .proceed
  | some .daemon, _ => .live
  | some .transient, false => .wait
  | some .transient, true => .live

end Linger.Session.Claim

namespace Linger.Session.Names

/-! ## Names and IDs

A session's ID is fixed when the session is created: it keys the session's socket, checkpoint,
end record and locks, and it is the `LINGER_SESSION` its program sees. Its name is a handle that
leads to its ID, which `rename` changes. A session created under a name that is no session's ID
takes that name for its ID, as every session did before names could change, so the files an
older linger keyed by name keep the meaning they had; a name whose ID a renamed session holds
gets a fresh ID, a dot and hexadecimal digits, which no name can be. The names table holds an
entry for each session whose name is not its ID: the name, and the ID it leads to. Any other
valid name leads to the ID that is that name, unless an entry leads to that ID, which a rename
then gave another name. -/

/-- The names table: each entry a name and the ID it leads to. -/
abbrev Table : Type := List (String × String)

/-- A lowercase hexadecimal digit. -/
@[expose]
def hexDigit (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A fresh ID: a dot, then one or more lowercase hexadecimal digits. No name begins with a dot
(`Target.Name.Valid`), so no fresh ID is a name. -/
@[expose]
def Fresh (id : String) : Prop :=
  ∃ digits : List Char, id.toList = '.' :: digits ∧ digits ≠ [] ∧ ∀ c ∈ digits, hexDigit c = true

/-- Whether `id` is a fresh ID (`Fresh`): a dot, then one or more lowercase hexadecimal digits. -/
@[expose]
def isFresh (id : String) : Bool :=
  match id.toList with
  | '.' :: digits => !digits.isEmpty && digits.all hexDigit
  | _ => false

/-- Whether `key` may key a session's files: a valid name (`Target.Name.Valid`), or a fresh ID
(`isFresh`). -/
@[expose]
def validKey (key : String) : Bool := decide (Target.Name.Valid key) || isFresh key

/-- The characters of `cs` without the spaces, tabs, carriage returns and line feeds at either end
(`Char.isWhitespace`), as `String.trimAscii` leaves a text. -/
@[expose]
def trimmed (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- **The ID an entry's bytes hold**: their text when it is UTF-8 and a valid key (`validKey`),
else that text without the spaces, tabs, carriage returns and line feeds at its ends (`trimmed`)
when that is one, so that an entry a person wrote with a newline after its ID reads too, and
`none` for any other bytes. -/
@[expose]
def idOf (bytes : List UInt8) : Option String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).bind fun text =>
    if validKey text then some text
    else
      let bare := String.ofList (trimmed text.toList)
      if validKey bare then some bare else none

/-- A table the names directory can hold, and linger keeps: each name at most once, as a
directory holds it, and each ID at most once. -/
@[expose]
def Wf (t : Table) : Prop := (t.map (·.1)).Nodup ∧ (t.map (·.2)).Nodup

/-- What places a name in the names directory: a start that must give a session a fresh ID
creates its entry, as a rename of a session whose name is its ID does (`create`), and a rename of
a session with an entry moves that entry (`move`). -/
inductive Op where
  /-- Create an entry, from a temporary file that holds the ID. -/
  | create
  /-- Move an entry to the new name. -/
  | move
  deriving DecidableEq, Repr

/-- How a name is placed on disk: a link (`Os.Shell.linkNew`), a rename that may not replace
(`Os.Shell.renameNew`), or a rename that replaces, as rename(2) does. -/
inductive Call where
  /-- link(2), which never replaces a name. -/
  | link
  /-- A rename that may not replace a name. -/
  | renameNew
  /-- rename(2), which replaces whatever the new name named. -/
  | replace
  deriving DecidableEq, Repr

/-- What a call leaves of the names of a directory, which named `names`, when the operating
system places names as `placed` says (`Os.Place.NoReplace`); `none` when it fails. A rename that
replaces makes `dst` name `src`'s file whatever `dst` named. -/
@[expose]
def Call.run
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Call → (String → Option Nat) → String → String → Option (String → Option Nat)
  | .link, names, src, dst => placed false names src dst
  | .renameNew, names, src, dst => placed true names src dst
  | .replace, names, src, dst =>
    some fun p => if p = dst then names src else if p = src then none else names p

end Linger.Session.Names

namespace Linger.Session.Migrate

/-! ## The session a file is of -/

/-- `r`, a name's characters in reverse, without `suffix`, which it ends with; none where it does
not end with it. -/
@[expose]
def dropRev (suffix : String) (r : List Char) : Option (List Char) :=
  if suffix.toList.reverse.isPrefixOf r then some (r.drop suffix.length) else none

/-- `r`, a name's characters in reverse, without the decimal digits it ends with, one at least;
none where it ends with none. -/
@[expose]
def dropDigitsRev (r : List Char) : Option (List Char) :=
  let rest := r.dropWhile Char.isDigit
  if rest.length < r.length then some rest else none

/-- `r`, a name's characters in reverse, without the nonce it ends with, a process ID, `-` and a
number, as a command makes the name of its request's report its own and `Os.Shell.createFile` the
name of a temporary file; none where it ends with none. -/
@[expose]
def dropNonceRev (r : List Char) : Option (List Char) :=
  (dropDigitsRev r).bind fun r => (dropRev "-" r).bind dropDigitsRev

/-- The names, each in reverse, of the files whose writers keep a file of the name `r`, in reverse,
beside them: `r` itself, the file it replaces whole (`.tmp`, `Os.Shell.replaceFile`), the one it
creates (`.<nonce>.new`, `Os.Shell.createFile`), and the report of a request, which it is the
ticket or the wait lock of (`.ticket`, `.wait`). -/
@[expose]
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
@[expose]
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

end Linger.Session.Migrate

namespace Linger.Session.Names

/-! ## The records no name leads to -/

/-- **Whether a name leads to the session with ID `id`** in the table `t`: an entry leads to it,
or `id` is itself a valid name (`Target.Name.Valid`) that no entry has as its name. -/
@[expose]
def named (t : Table) (id : String) : Bool :=
  t.any (·.2 == id) || (decide (Target.Name.Valid id) && !t.any (·.1 == id))

/-- **Whether the session with ID `id` is an orphan** in the table `t`: its ID is a fresh one, no
valid name (`Target.Name.Valid`), that no entry leads to and no rename replaced (`replaced`), as a
lost entry leaves its session, whatever lost it, a crash, a bug or a person. The names table is an
index of the sessions, and no sweep takes a file of an orphan whose records are there (`swept`). -/
@[expose]
def orphan (t : Table) (replaced : List String) (id : String) : Bool :=
  !replaced.contains id && !decide (Target.Name.Valid id) && !t.any (·.2 == id)

/-- **Whether the session with ID `id` is there**, of the IDs a live process holds a lock of
(`held`), as a daemon does for its life and a command while it waits for a request of the ID, and
of the files of the state directory (`files`): a process holds a lock of it, or the top of the state
directory holds a record of it, its checkpoint `<id>.ckpt` or its end record `<id>.end`. No other
file is a record: not its final screen, a file a writer keeps beside a record, its log or another
file of `logs`, or a lock file, `<id>.lock` at the top, as where the state directory holds the
sockets too, or `<id>.lock` and `<id>.daemon` in `.locks`. -/
@[expose]
def there (held : List String) (files : List Migrate.File) (id : String) : Bool :=
  held.contains id || files.contains ⟨"", id ++ ".ckpt"⟩ || files.contains ⟨"", id ++ ".end"⟩

/-- **The files of the state directory a sweep removes**, of `files`: each file of an ID
(`Migrate.File.id`) that no live process holds a lock of (`held`) and that a rename replaced
(`replaced`) or no name leads to in the table `t` (`named`), but an orphan's whose records the top
of the state directory holds (`orphan`, `there`): of an ID no live process holds a lock of, a sweep
removes every file, its checkpoint, its end record, its final screen and the files their writers
keep beside them, its log and its lock files, where a rename replaced it, it is a key an entry took
as its name, as a rename gives one, or it is an orphan none of whose records is there, as of a
claim lock or a log alone, and none of an orphan whose record is there, so that a session whose
entry was lost keeps all it had. -/
@[expose]
def swept (t : Table) (held replaced : List String) (files : List Migrate.File) :
    List Migrate.File :=
  files.filter fun f =>
    (Migrate.File.id f).any fun id =>
      !held.contains id && (replaced.contains id || !named t id) &&
        !(orphan t replaced id && there [] files id)

/-! ## The names no session holds -/

/-- **The names table a prune leaves** of the table `t`, of the IDs a live process holds a lock of
(`held`) and of the files of the state directory (`files`): each entry whose session is there
(`there`), in its place, and no other, so that the entry a start gave a fresh ID goes once the
start started nothing. -/
@[expose]
def pruned (t : Table) (held : List String) (files : List Migrate.File) : Table :=
  t.filter fun e => there held files e.2

/-! ## The sessions no name leads to -/

/-- **The sessions a sweep keeps whole though no name leads to them**, of the table `t`,
of the IDs a live process holds a lock of (`held`) and those a rename replaced (`replaced`), and
of the files of the state directory (`files`): each ID of a file (`Migrate.File.id`), once and in
the files' order, that no live process holds a lock of, whose session is an orphan (`orphan`) and
whose records the top of the state directory holds, its checkpoint or its end record (`there`),
which a sweep tells, so that an entry a crash, a bug or a person lost is seen. -/
@[expose]
def orphaned (t : Table) (held replaced : List String) (files : List Migrate.File) : List String :=
  (files.filterMap Migrate.File.id).eraseDups.filter fun id =>
    !held.contains id && orphan t replaced id && there [] files id

end Linger.Session.Names

namespace Linger.Session.Names.Rename

/-- Why `rename` refuses. -/
inductive Refusal where
  /-- The new name is not a valid name. -/
  | invalid
  /-- No live or saved session has the old name. -/
  | missing
  /-- A live or saved session has the new name, an ended one still listed included. -/
  | taken
  /-- The session's daemon was started by a linger whose wire this one does not speak, which
  keeps no name but its ID. -/
  | older
  deriving DecidableEq, Repr

/-- What `rename` does with a name. -/
inductive Plan where
  /-- Refuse, saying why, and change nothing. -/
  | refuse (why : Refusal)
  /-- Give the session the new name. -/
  | move
  deriving DecidableEq, Repr

/-- What `rename` does, from whether the new name is valid, whether a live or saved session has
the old name, whether its daemon was started by a linger whose wire this one does not speak, and
whether a live or saved session has the new name: it refuses an invalid new name, a missing old
one, a new one taken and a daemon that keeps no name but its ID, in that order, and otherwise
moves the name. -/
@[expose]
def planOf (valid oldHeld older newHeld : Bool) : Plan :=
  if !valid then .refuse .invalid
  else
    if !oldHeld then .refuse .missing
    else if newHeld then .refuse .taken else if older then .refuse .older else .move

end Linger.Session.Names.Rename

namespace Linger.Session.Names

/-! ## Names that hold a bidirectional control

No new name holds a bidirectional control (`Target.Name.bidiControl`), and every session an older
linger named with one is renamed as a command loads the names table, each such character replaced
with `_`. Keys have always been made of `okChar`s, and since linger build 198 every other name has
led to a fresh ID through an entry, so a session's name holds one only in its entry, which the load
moves. -/

/-- Whether a name holds a bidirectional control (`Target.Name.bidiControl`). -/
@[expose]
def holdsBidi (name : String) : Bool := name.toList.any Target.Name.bidiControl

/-- **The `k`th name a migrated session may take**, of the name it had: for `k` below 2, the name
as a title shows it (`Target.Name.shown`), each bidirectional control as `_`, which a person can
type; else that name, cut between glyphs (`Terminal.Vt.Ref.glyphsWithin`) to leave room within
`Target.Name.maxBytes` for `-` and the decimal digits of `k`, then `-` and those digits: `"a_b"`,
then `"a_b-2"`, `"a_b-3"` and so on. -/
@[expose]
def candidate (name : String) (k : Nat) : String :=
  if k < 2 then Target.Name.shown name
  else
    String.ofList
        (Terminal.Vt.Ref.glyphsWithin Char.utf8Size (Target.Name.maxBytes - 1 - (toString k).length)
          (Target.Name.shown name).toList) ++
      "-" ++
      toString k

/-- **Whether a name is in use** in a table, of the IDs some session's files have (`ids`): an entry
has it, or it is a key no entry leads to, which leads to the ID it is (`Names.resolve`), and some
session's files have that ID. -/
@[expose]
def inUse (ids : List String) (t : Table) (name : String) : Bool :=
  (t.lookup name).isSome ||
    (decide (Target.Name.Valid name) && !t.any (·.2 == name) && ids.contains name)

/-- The migration's walk through the entries `rest`, of the IDs some session's files have and the
entries it has walked, `done`, as they now are: an entry whose name holds a bidirectional control
(`holdsBidi`) keeps its place and its ID and takes the first of its candidates (`candidate`) not in
use in the table as the entries before it left it, itself still under its old name (`inUse`), of as
many candidates as the table has entries and the files have IDs, and one more; every other entry
stays as it is. -/
@[expose]
def migrateFrom (ids : List String) (done : Table) : Table → Table
  | [] => done
  | e :: rest =>
    if holdsBidi e.1 then
      migrateFrom ids
        (done ++
          [((((List.range ((done ++ e :: rest).length + ids.length + 1)).map fun i =>
                        candidate e.1 (i + 1)).find?
                    fun c => !inUse ids (done ++ e :: rest) c).getD
                (Target.Name.shown e.1),
              e.2)])
        rest
    else migrateFrom ids (done ++ [e]) rest

/-- **The names table a command's load leaves**, of the IDs some session's files have (`ids`) and
the table the names directory holds (`t`): each entry whose name holds a bidirectional control
moves to the first of its candidates no entry and no session's files hold, in the table's order,
keeping its place and its ID, so that the session it leads to keeps everything but its name, and
every other entry stays as it is (`migrateFrom`). -/
@[expose]
def migrate (ids : List String) (t : Table) : Table := migrateFrom ids [] t

/-- How long a rename waits for the names lock another rename holds before it refuses: the hang
bound, past which it takes the holder as hung. `patient` holds a names directory's `lockWaitMs`
to it. -/
@[expose]
def lockWaitMs : Nat := Os.hangMs

/-- **What a read of the names directory found**: no names directory, which ENOENT alone says
(`Os.Found.missing`); each file its listing holds, its name and what a read of its bytes found, in
the directory's order; or why the listing failed. -/
abbrev Read : Type := Os.Found (List (String × Os.Found (List UInt8)))

/-- **What the listings of the state directory found**: each directory of it that holds a session's
files, its top as `""`, `logs` and `.locks`, and what its listing found: no directory, which ENOENT
alone says, the names of the files it holds, or why the listing failed. -/
abbrev Listing : Type := List (String × Os.Found (List String))

/-- **The entry a file of the names directory holds**, of the name a file's name holds
(`entryName`) and the ID bytes hold (`idOf`), from the file's name and what a read of its bytes
found: none for a file whose name holds no name, such as the names lock or a temporary file; the
name and the ID for one whose bytes hold an ID; and why the read is not whole for one whose bytes
hold none, as a crash leaves an entry whose bytes never reached the device, for one gone before its
read, and for one whose read failed. -/
@[expose]
def entryOf (entryName : String → Option String) (idOf : List UInt8 → Option String)
    (file : String × Os.Found (List UInt8)) : Except String (Option (String × String)) :=
  match entryName file.1 with
  | none => .ok none
  | some name =>
    match file.2 with
    | .found bytes =>
      match idOf bytes with
      | some id => .ok (some (name, id))
      | none => .error s!"the names entry {file.1} holds no session ID"
    | .missing => .error s!"the names entry {file.1} went as it was read"
    | .failed why => .error s!"the names entry {file.1} could not be read: {why}"

/-- **The whole names table a read of the names directory found**, of the name a file's name holds
(`entryName`) and the ID bytes hold (`idOf`), or why the read is not whole: no names directory
holds no entry; a listing holds the entry each of its files holds (`entryOf`), in the directory's
order, unless a file makes the read not whole; and a listing that failed is not whole either. -/
@[expose]
def wholeOf (entryName : String → Option String) (idOf : List UInt8 → Option String) :
    Read → Except String Table
  | .missing => .ok []
  | .found files => (files.mapM (entryOf entryName idOf)).map (·.filterMap id)
  | .failed why => .error s!"the names directory could not be listed: {why}"

/-- **The files the listings of the state directory found**, each of its directory and its name,
in the listings' order, or why they are not whole: a directory that is not there holds none, and a
listing that failed makes them not whole. -/
@[expose]
def filesOf : Listing → Except String (List Migrate.File)
  | [] => .ok []
  | (dir, found) :: rest =>
    match found with
    | .missing => filesOf rest
    | .found names =>
      (filesOf rest).map fun files =>
        names.map (fun name => ({ dir := dir, name := name } : Migrate.File)) ++ files
    | .failed why => .error s!"a listing of the state directory failed: {why}"

/-- **Why a read of the names directory tells nothing of a name**, for which a command that names
it refuses: the name's entry, the file `file` of the names directory, holds no session ID, as a
crash leaves one whose bytes never reached the device; a read of the entry failed; or the names
directory could not be listed. -/
inductive Unread where
  /-- The name's entry, the file `file`, holds no session ID. -/
  | empty (file : String)
  /-- A read of the name's entry, the file `file`, failed, as `why` says. -/
  | failed (file why : String)
  /-- The names directory could not be listed, as `why` says. -/
  | unlisted (why : String)
  deriving Repr, DecidableEq

/-- **Where a read of the names directory leads a name**: to the ID, `none` for nowhere, or nowhere
it can tell, as `Unread` says why. -/
inductive Lookup where
  /-- The name leads to this ID, or nowhere (`none`). -/
  | leads (id : Option String)
  /-- The read tells nothing of the name, as `why` says. -/
  | unread (why : Unread)
  deriving Repr, DecidableEq

/-- **What a names directory is made of**: which ID a name leads to and which name an ID shows as,
what a start's claim of a name and a rename leave of the table, what a rename does, how each
operation places a name on disk, the file a name's entry is in and the name a file holds, whether a
process that holds a session's locks may act as its owner, what a process leaves of the lock
files as it lets a name's locks go, what a process does about a session's lock it tried, from
who holds it, how long a rename waits for the names lock, what a command's load leaves of the
table, each name that holds a bidirectional control moved, what a migration moves of an older
linger's state and removes of it, what a sweep removes of the state directory's files and the
sessions whose records it keeps though no name leads to them, what a prune removes of the names
table, what each change of an entry flushes to the device, where a read of the names directory
leads a name and which of its entries it could not read. -/
structure Directory where
  /-- The ID a name leads to in a table, if any. -/
  resolve : Table → String → Option String
  /-- The name the session with an ID shows in a table, if any. -/
  nameOf : Table → String → Option String
  /-- The table once a start gave a name, which leads nowhere, a fresh ID. -/
  claim : Table → String → String → Table
  /-- The table once the session with an ID, which the old name leads to, is renamed the new one. -/
  rename : Table → String → String → String → Table
  /-- What a rename does, from whether the new name is valid, whether a live or saved session has
  the old name, whether its daemon was started by a linger whose wire this one does not speak, and
  whether a live or saved session has the new name. -/
  renamePlan : Bool → Bool → Bool → Bool → Rename.Plan
  /-- How each operation places a name on disk. -/
  call : Op → Call
  /-- The file a name's entry is in. -/
  entryFile : String → String
  /-- The name an entry's file holds, if any. -/
  entryName : String → Option String
  /-- The bytes an entry's file holds of the ID it leads to. -/
  entryBytes : String → List UInt8
  /-- The ID an entry's bytes hold, if any. -/
  idOf : List UInt8 → Option String
  /-- Whether a process that holds a session's socket lock and its checkpoint lock may act as its
  owner. -/
  enters : Bool → Bool → Bool
  /-- What a process that held a name's locks leaves of the lock files as it lets them go. -/
  release : Records → String → Records
  /-- What a process does about a session's lock it tried, from who holds it, `none` when its
  attempt took it, and whether the deadline of the read that waits for it has passed. -/
  onLock : Option Claim.Holder → Bool → Claim.Move
  /-- How long, in milliseconds, a rename waits for the names lock another rename holds before
  it refuses. -/
  lockWaitMs : Nat
  /-- The names table a command's load leaves of the one the directory holds, of the IDs some
  session's files have: each name that holds a bidirectional control moved to one a person can
  type. -/
  migrate : List String → Table → Table
  /-- What a migration does with an older linger's state, of the old place's groups, one for each
  session ID, and of what the state directory they move to holds: the files that move, each to the
  same name there, and the files that go, and the names entries that move, each under the name it
  takes there, and those that go. -/
  relocate : List Migrate.Group → Migrate.Target → Migrate.Plan
  /-- What a sweep removes of the files of the state directory, of what a read of the names
  directory found, of the IDs a live process holds a lock of, of the IDs of the sessions a rename
  replaced, and of what the listings of the state directory found. -/
  sweep : Read → List String → List String → Listing → List Migrate.File
  /-- The sessions whose records a sweep keeps though no name leads to them, which it tells, of
  what it reads as `sweep` does. -/
  orphans : Read → List String → List String → Listing → List String
  /-- What a prune removes of the names table, of what a read of the names directory found, of the
  IDs a live process holds a lock of and of what the listings of the state directory found. -/
  prune : Read → List String → Listing → Table
  /-- What each change of an entry flushes to the device: its creation's, its move's and its
  removal's. -/
  flushes : Os.Place.Flushes
  /-- Where what a read of the names directory found leads a name, or why it tells nothing of
  it. -/
  lookup : Read → String → Lookup
  /-- The entries of the names directory a read found but could not read, each name and why, which
  a listing of every session tells. -/
  unread : Read → List (String × Unread)

/-- **The names table a names directory reads as**, of a names directory `N`, from each file in
it, its name and then its bytes, in the directory's order: each file whose name holds a name
(`entryName`) and whose bytes an ID (`idOf`) leads that name to that ID, and every other file,
such as the names lock or a temporary file, leads nowhere. -/
@[expose]
def readOf (N : Directory) (files : List (String × List UInt8)) : Table :=
  files.filterMap fun file => (N.entryName file.1).bind fun name => (N.idOf file.2).map (name, ·)

/-- **The names table of the entries a read of the names directory could read**, of a names
directory `N`: each file whose bytes the read found, as `readOf` reads it, leaving out one whose
read failed or that went as it was read, and no entry where the names directory could not be
listed or is not there. -/
@[expose]
def readable (N : Directory) : Read → Table
  | .found files =>
    readOf N
      (files.filterMap fun file =>
        match file.2 with
        | .found bytes => some (file.1, bytes)
        | _ => none)
  | _ => []

/-- **Where a read of the names directory leads a name**, of a names directory `N`: nowhere it can
tell where the names directory could not be listed (`Unread.unlisted`), or where the name's entry,
the file whose name holds the name (`entryName`), holds no ID (`idOf`, `Unread.empty`) or could not
be read (`Unread.failed`); and otherwise where `resolve` leads it in the table of the entries the
read could read (`readable`), a names directory that is not there holding none and an entry that
went as it was read leading as one that is gone. -/
@[expose]
def lookupOf (N : Directory) (read : Read) (name : String) : Lookup :=
  match read with
  | .failed why => .unread (.unlisted why)
  | .missing => .leads (N.resolve [] name)
  | .found files =>
    match files.find? fun file => N.entryName file.1 == some name with
    | some (file, .found bytes) =>
      if (N.idOf bytes).isSome then .leads (N.resolve (readable N read) name)
      else .unread (.empty file)
    | some (file, .failed why) => .unread (.failed file why)
    | _ => .leads (N.resolve (readable N read) name)

/-- **The entries a read of the names directory found but could not read**, of a names directory
`N`, which a listing of every session tells, as a command that names one refuses it: each file of
a listing whose name holds a name (`entryName`), in the directory's order, with that name and why,
its bytes holding no ID (`idOf`, `Unread.empty`) or its read having failed (`Unread.failed`); and
none of a file that went as it was read, of a names directory that is not there, or of one that
could not be listed, whose entries no read found. -/
@[expose]
def unreadOf (N : Directory) : Read → List (String × Unread)
  | .found files =>
    files.filterMap fun file =>
      (N.entryName file.1).bind fun name =>
        match file.2 with
        | .found bytes => if (N.idOf bytes).isSome then none else some (name, .empty file.1)
        | .failed why => some (name, .failed file.1 why)
        | .missing => none
  | _ => []

/-- **A names directory an older linger left**, frozen: each file in it, its name and then its
bytes, as that linger's daemons wrote them, and the names table its sessions had. -/
structure Reference where
  /-- Each file in the directory, its name and then its bytes. -/
  files : List (String × List UInt8)
  /-- Each name the directory's sessions had and the ID it led to, in the order of their files. -/
  table : Table

/-- **The names directories older lingers left**, as the daemons of linger builds 189, the first
that kept one, 198, the first that spelled a name that is no key in hexadecimal, 243 and 439 left
them (`Frozen.names189` to `Frozen.names439Dash`), each with the table its sessions had: the name
each session had and its ID, as its program was told it (`LINGER_SESSION`). -/
@[expose]
def references : List Reference :=
  [{ files := Frozen.names189, table := [("p189", ".af4edbb00493577f"), ("q189", "p189")] },
    { files := Frozen.names198,
      table :=
        [("p198", ".27953e0bf13d84cd"), ("q198", "p198"), ("r 198 ✓", ".b57c447749c3c76d")] },
    { files := Frozen.names243,
      table :=
        [("p243", ".50baad41a794e823"), ("q243", "p243"), ("r 243 ✓", ".e77d04b6c97f9f42")] },
    { files := Frozen.names243Dash, table := [("-s243", ".3ca06a45ec2e10f7"), ("t243", "-s243")] },
    { files := Frozen.names439,
      table :=
        [("p439", ".b6e7f287e8cb47b0"), ("q439", "p439"), ("r 439 ✓", ".1ad258f6a13c0176")] },
    { files := Frozen.names439Dash, table := [("-s439", ".6e4b85ddb17dbf0c"), ("t439", "-s439")] }]

/-- **No record outlives every name that leads to its session, but an orphan's**, of a names
directory `N`: in a table linger keeps (`Wf`), an ID is named (`named`) exactly when some name
leads to it (`resolve`); and a sweep removes exactly the files `swept` says of the names table a
read of the names directory found whole and of the files the listings of the state directory found
whole (`wholeOf`, `filesOf`), and none where either is not whole, as when an entry holds no ID or
could not be read, or a directory could not be listed, so that no file of a session goes for a name
its read could not see; and of a session whose ID no entry leads to, an orphan (`orphan`), whose
checkpoint or end record is there (`there`), no file goes, its log and its lock files staying with
its records, since an entry can be lost; and a sweep tells exactly the orphans `orphaned` says
whose records it keeps, of the reads it found whole, and none otherwise, so that a lost entry is
seen. -/
@[expose]
def RecordsNamed (N : Directory) : Prop :=
  (∀ t, Wf t → ∀ id, named t id = true ↔ ∃ name, N.resolve t name = some id) ∧
    (∀ read held replaced listing,
      N.sweep read held replaced listing =
        ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
              (filesOf listing).toOption.map (swept t held replaced)).getD
          []) ∧
    ∀ read held replaced listing,
      N.orphans read held replaced listing =
        ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
              (filesOf listing).toOption.map (orphaned t held replaced)).getD
          []

/-- **No name outlives its session**, of a names directory `N`: a prune removes exactly the
entries `pruned` does not keep of the names table a read of the names directory found whole and of
the files the listings of the state directory found whole (`wholeOf`, `filesOf`), those whose
session is not there, no live process holding a lock of its ID and the top of the state directory
holding neither its checkpoint nor its end record, so that the entry a start gave a fresh ID goes
once the start started nothing, while the entry of a session that runs, is starting, ended or was
saved stays; and it removes none where either read is not whole, so that no entry goes for a record
a listing could not see. -/
@[expose]
def EntriesRecorded (N : Directory) : Prop :=
  ∀ read held listing,
    N.prune read held listing =
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files => t.removeAll (pruned t held files)).getD
        []

/-- **A name outlives a crash once its change returned**, of a names directory `N`, where
`afterCrash` is what a crash leaves at a path, as `Os.Place.Durable` speaks of it: once a start
created an entry, a rename moved one or a prune removed one, each flushing what `N` says
(`flushes`), a crash leaves the entry's path as the change left it, the bytes of the ID the name
leads to where the change placed them and nothing where it removed them, so that a power cut takes
no name from the session it leads to, and a sweep after it finds every entry whole. -/
@[expose]
def EntriesDurable (N : Directory)
    (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray) :
    Prop := ∀ old new, afterCrash N.flushes old new = new

/-- **No command takes a name it cannot read for one that leads nowhere, and no listing drops it
unseen**, of a names directory `N`: what a read of the names directory found leads a name where
`lookupOf` says, where `resolve` leads it in the entries the read could read, and nowhere it can
tell where the name's entry holds no ID or could not be read, or the names directory could not be
listed, so that a command that names it refuses, saying which entry and why, and never takes it for
a name that leads nowhere, or starts anything over it; and what a listing of every session tells of
the read is exactly the entries it found but could not read, each name and why (`unreadOf`), so
that a person learns of a name whose entry a crash, a failing disk or a person broke. -/
@[expose]
def UnreadRefused (N : Directory) : Prop :=
  (∀ read name, N.lookup read name = lookupOf N read name) ∧ ∀ read, N.unread read = unreadOf N read

end Linger.Session.Names
