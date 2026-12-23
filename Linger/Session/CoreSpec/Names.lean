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
bidirectional control is renamed, which session a file of the state directory is of, the name a
session's records carry, which of those files a sweep removes, an orphan's kept whole but one that
holds only a dismissed end record, the names a sweep re-links orphans to and the name records it
writes, and which entries a prune removes, each of reads it found whole, where a read of the names
directory leads a name, a key checked against the name its session's records carry, and which name
a listing shows a session by, the names directory, what it flushes as it changes, and those older
lingers left. Bodies are exposed: each definition here is its own specification. -/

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
itself `<id>.ckpt`, `<id>.end`, `<id>.final` and `<id>.name`; in `logs` `<id>.log`,
`<id>.handoff`, `<id>.start-<nonce>` and `<id>.takeover-<nonce>`; in `.locks` `<id>.lock` and
`<id>.daemon`; each but a log or a lock with the files its writers keep beside it (`ownersRev`),
and the ID a key (`Names.validKey`), the longest where two would do. Any other file, such as a
names entry, the names lock or a temporary file of no session's, is of none. -/
@[expose]
def File.id (f : File) : Option String :=
  let r := f.name.toList.reverse
  let found : List (List Char) :=
    if f.dir.isEmpty then
      (ownersRev r).flatMap fun o => [".ckpt", ".end", ".final", ".name"].filterMap (dropRev · o)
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

/-! ## The name a session's records carry

Each session's records carry the name that leads to it: its name record, `<id>.name` at the top of
the state directory beside its checkpoint and its end record, holds the name of the entry that
leads to its ID. The process that places an entry writes the record: a start that gives its name a
fresh ID before it places the entry, since it holds no names lock and a rename may move the entry
as soon as it is placed, and a rename and a sweep's re-link once the entry is placed, holding the
names lock; and a sweep writes the record of every entry whose ID's record carries another name or
none, as of each session an older linger started, so that every name an entry gives is carried
within a sweep. Each write replaces
the record whole: it writes a temporary sibling of its own, flushes it, renames it over the record
(`Directory.recordCall`) and flushes the directory (`Directory.flushes`). Where an entry leads to
the ID, the entry says the name, and the record follows it; where none does, the record says it. A
session whose name is its ID needs no record: a key whose ID's record carries no name, or that
key, leads to that ID, and one whose record carries another name leads nowhere, as a rename gave
that session that name, whose entry has gone, and a sweep re-links it there. A record a newer
linger wrote stays as it is, one whose read failed is read again by the next sweep, and one whose
bytes hold no name is written again by the sweep that re-links its session. No daemon writes a
name record, and none is a record that keeps a session (`there`). -/

/-- The format of the name records this version writes: 1, the first. -/
@[expose]
def NameRecord.version : Nat := 1

/-- The formats of the name records this version reads: every format from the first to the one it
writes. -/
@[expose]
def NameRecord.formats : List Nat := List.range' 1 NameRecord.version

/-- The first bytes of a name record of format `v`: `"LNGN"`, then the format's number, one
byte. -/
@[expose]
def NameRecord.header (v : Nat) : List UInt8 := [0x4C, 0x4E, 0x47, 0x4E, UInt8.ofNat v]

/-- Whether `bytes` begin with the header of format `v`, as a name record of that format does. -/
@[expose]
def NameRecord.headed (v : Nat) (bytes : List UInt8) : Bool :=
  bytes.take (NameRecord.header v).length == NameRecord.header v

/-- **The name a name record's bytes hold**: past the header of format 1, the UTF-8 of a name a
new session can have or a key (`Target.Name.Usable`, `Target.Name.Valid`), as each name an entry
gives is once a load migrated it (`migrate`), and nothing after it; `none` for any other bytes, as
a failing disk or a person leaves, of a newer linger's format (`NameRecord.newer`), or of a name
that holds a bidirectional control, which a load migrates. -/
@[expose]
def NameRecord.decode (bytes : List UInt8) : Option String :=
  if NameRecord.headed 1 bytes then
    (String.fromUTF8? (ByteArray.mk (bytes.drop (NameRecord.header 1).length).toArray)).filter
      fun name => decide (Target.Name.Usable name ∨ Target.Name.Valid name)
  else none

/-- The format of a name record a newer linger wrote, of its bytes: the number its header gives,
past `NameRecord.version`, of bytes that begin with the header of that format
(`NameRecord.headed`); `none` for bytes that begin with no such header, as `Checkpoint.newer` reads
a checkpoint's. -/
@[expose]
def NameRecord.newer (bytes : List UInt8) : Option Nat :=
  ((bytes.drop 4).head?.map (·.toNat)).filter fun v =>
    decide (NameRecord.version < v) && NameRecord.headed v bytes

/-- **A name record a linger wrote**, frozen: the format its header names, its bytes, as a linger
of that format wrote them, and the name they hold. -/
structure NameRecord.Reference where
  /-- The format its header names. -/
  format : Nat
  /-- Its bytes, as a linger of that format wrote them. -/
  bytes : List UInt8
  /-- The name they hold. -/
  name : String

/-- **A name record of each format**, from the first to the one this version writes, as the linger
that first wrote it wrote it: of format 1, the record of a session named `r ✓`, a name that is no
key (`Frozen.nameRecord1`). -/
@[expose]
def NameRecord.references : List NameRecord.Reference :=
  [{ format := 1, bytes := Frozen.nameRecord1, name := "r ✓" }]

/-- **What a session's name record says of the name that leads to it**: nothing, where it has no
record, as each session an older linger started and one whose name is its ID; the name it carries;
that a newer linger wrote it, in a format this one does not read; that its bytes hold no name; or
nothing it can tell, where its read failed. -/
inductive Carried where
  /-- The session has no name record. -/
  | absent
  /-- The session's name record carries this name. -/
  | name (name : String)
  /-- A newer linger wrote the session's name record, in this format, which this one does not
  read. -/
  | newer (format : Nat)
  /-- The session's name record holds no name. -/
  | undecodable
  /-- A read of the session's name record failed. -/
  | failed
  deriving DecidableEq, Repr

/-- **What a read of a session's name record found says of its name**: no record where none was
there, or where it went as it was read; of bytes, the name they hold (`NameRecord.decode`), else
the newer format their header names (`NameRecord.newer`), else that they hold no name; and nothing
it can tell where the read failed. -/
@[expose]
def Carried.of : Os.Found (List UInt8) → Carried
  | .missing => .absent
  | .found bytes =>
    match NameRecord.decode bytes with
    | some carried => .name carried
    | none => ((NameRecord.newer bytes).map .newer).getD .undecodable
  | .failed _ => .failed

/-- **Whether a session's name record tells nothing this linger may act on**: a newer linger wrote
it, which reads it, or its read failed, which the next read may not; so that no sweep re-links its
session, writes its record or takes a file of it, and no command takes its key for one that leads
anywhere. Not a record whose bytes hold no name: the sweep that re-links its session writes it
again. -/
@[expose]
def Carried.unreadable : Carried → Bool
  | .newer _ => true
  | .failed => true
  | _ => false

/-- Whether a session's name record carries a name. -/
@[expose]
def Carried.named : Carried → Bool
  | .name _ => true
  | _ => false

/-- **Whether a session's key leads to it**, of what its name record says (`carried`) and its ID
`id`: where the record carries no name, or that ID; not where it carries another, as a rename
gave the session, nor where it tells nothing of a name or holds none. -/
@[expose]
def keeps (carried : Carried) (id : String) : Bool :=
  match carried with
  | .absent => true
  | .name name => name == id
  | _ => false

/-- **What a sweep read of the files whose bytes it reads**: each file of the state directory it
read, its name records and its end records, and what the read of its bytes found. -/
abbrev Contents : Type := List (Migrate.File × Os.Found (List UInt8))

/-- **What a sweep found of the name record of the session with ID `id`**, of the files the
listings of the state directory found (`files`) and what it read of their bytes (`contents`): no
record where the listings found none, `<id>.name` at the top of the state directory, and otherwise
what its read found says (`Carried.of`), a read that failed where the sweep did not read it. -/
@[expose]
def carriedIn (files : List Migrate.File) (contents : Contents) (id : String) : Carried :=
  if files.contains ⟨"", id ++ ".name"⟩ then
    ((contents.lookup ⟨"", id ++ ".name"⟩).map Carried.of).getD .failed
  else .absent

/-- The IDs of the files of the state directory (`Migrate.File.id`), each once, in the files'
order. -/
@[expose]
def idsIn (files : List Migrate.File) : List String := (files.filterMap Migrate.File.id).eraseDups

/-- **Whether the session with ID `id` holds only a dismissed end record**, of the files the
listings of the state directory found and what a sweep read of their bytes: the top of the state
directory holds no checkpoint of it and holds its end record, which a read found and which decodes
as `dismissed` (`Record.decode`), as a kill leaves a session it discarded, so that nothing of it is
left to resume, show or tell. -/
@[expose]
def dismissedOnly (files : List Migrate.File) (contents : Contents) (id : String) : Bool :=
  !files.contains ⟨"", id ++ ".ckpt"⟩ && files.contains ⟨"", id ++ ".end"⟩ &&
    match contents.lookup ⟨"", id ++ ".end"⟩ with
    | some (.found bytes) => Record.decode bytes == some .dismissed
    | _ => false

/-! ## The records no name leads to -/

/-- **Whether a name leads to the session with ID `id`** in the table `t`: an entry leads to it,
or `id` is itself a valid name (`Target.Name.Valid`) that no entry has as its name. -/
@[expose]
def named (t : Table) (id : String) : Bool :=
  t.any (·.2 == id) || (decide (Target.Name.Valid id) && !t.any (·.1 == id))

/-- **Whether a name leads to the session with ID `id`, as its records carry it**, in the table
`t`, of what each session's name record says (`carried`): an entry leads to it, or `id` is a valid
name that no entry has as its name and that its record lets lead to it (`keeps`), as `named` says
of a session whose record carries no name. -/
@[expose]
def linked (t : Table) (carried : String → Carried) (id : String) : Bool :=
  t.any (·.2 == id) ||
    (decide (Target.Name.Valid id) && keeps (carried id) id && !t.any (·.1 == id))

/-- **Whether the session with ID `id` is an orphan** in the table `t`, of what each session's name
record says (`carried`): no name leads to it as its records carry it (`linked`), and no rename
replaced it (`replaced`): a fresh ID no entry leads to; a key no entry leads to whose record carries
another name, as a rename gave it, holds none or tells nothing; and a key whose name an entry
took, as a start under a key that led nowhere takes it, whatever its record carries, as where an
older linger renamed the session away and its entry went before this one wrote the record; as a
lost entry leaves its session, whatever lost it, a crash, a bug or a person. The names table is an
index of the sessions, and no sweep takes a file of an orphan whose records are there (`swept`),
but one's that holds only a dismissed end record. -/
@[expose]
def orphan (t : Table) (carried : String → Carried) (replaced : List String) (id : String) : Bool :=
  !replaced.contains id && !linked t carried id

/-- **Whether the session with ID `id` is there**, of the IDs a live process holds a lock of
(`held`), as a daemon does for its life and a command while it waits for a request of the ID, and
of the files of the state directory (`files`): a process holds a lock of it, or the top of the state
directory holds a record of it, its checkpoint `<id>.ckpt` or its end record `<id>.end`. No other
file is a record: not its final screen, its name record, a file a writer keeps beside a record,
its log or another file of `logs`, or a lock file, `<id>.lock` at the top, as where the state
directory holds the sockets too, or `<id>.lock` and `<id>.daemon` in `.locks`. -/
@[expose]
def there (held : List String) (files : List Migrate.File) (id : String) : Bool :=
  held.contains id || files.contains ⟨"", id ++ ".ckpt"⟩ || files.contains ⟨"", id ++ ".end"⟩

/-- **Whether a sweep keeps every file of the orphan with ID `id`**, of the files the listings of
the state directory found and what it read of their bytes: where its name record tells nothing this
linger may act on (`Carried.unreadable`, `carriedIn`), a newer linger's or one a read could not
read, so that no file goes for a name a read could not see; and where the top of the state
directory holds a record of it (`there`), unless it holds only a dismissed end record
(`dismissedOnly`), which keeps nothing a kill did not discard. -/
@[expose]
def keptWhole (files : List Migrate.File) (contents : Contents) (id : String) : Bool :=
  (carriedIn files contents id).unreadable ||
    (there [] files id && !dismissedOnly files contents id)

/-- **The files of the state directory a sweep removes**, of `files` and of what the sweep read of
their bytes (`contents`): each file of an ID (`Migrate.File.id`) that no live process holds a lock
of (`held`) and that a rename replaced (`replaced`) or no name leads to in the table `t`, as its
records carry it (`linked`), but an orphan's that the sweep keeps whole (`orphan`, `keptWhole`): of
an ID no live process holds a lock of, a sweep removes every file, its checkpoint, its end record,
its final screen, its name record and the files their writers keep beside them, its log and its
lock files, where a rename replaced it, where it is an orphan none of whose records is there, as of
a claim lock, a log or a name record alone, and where it is an orphan that holds only a dismissed
end record, which a kill left; and none of an orphan whose checkpoint or end record is there, or
whose name record a newer linger wrote or a read could not read, so that every session whose entry
was lost keeps all it had, a key whose name a start took too, and no session a command may resume
loses a file to a sweep but by a rename that replaced it. -/
@[expose]
def swept (t : Table) (held replaced : List String) (files : List Migrate.File)
    (contents : Contents) : List Migrate.File :=
  files.filter fun f =>
    (Migrate.File.id f).any fun id =>
      !held.contains id && (replaced.contains id || !linked t (carriedIn files contents) id) &&
        !(orphan t (carriedIn files contents) replaced id && keptWhole files contents id)

/-! ## The names no session holds -/

/-- **The names table a prune leaves** of the table `t`, of the IDs a live process holds a lock of
(`held`) and of the files of the state directory (`files`): each entry whose session is there
(`there`), in its place, and no other, so that the entry a start gave a fresh ID goes once the
start started nothing. -/
@[expose]
def pruned (t : Table) (held : List String) (files : List Migrate.File) : Table :=
  t.filter fun e => there held files e.2

/-! ## The sessions no name leads to -/

/-- `id` placed in the IDs `ids`, which `String`'s order orders, before the first it is less than,
so that they stay in order. -/
@[expose]
def insertId (id : String) : List String → List String
  | [] => [id]
  | first :: rest => if id < first then id :: first :: rest else first :: insertId id rest

/-- **The IDs `ids` in order**, as `String`'s order orders them, each as often as `ids` holds it,
so that what a sweep does of them follows no listing's order. -/
@[expose]
def sortIds (ids : List String) : List String := ids.foldr insertId []

/-- **The sessions a sweep keeps whole though no name leads to them, and cannot re-link**, of the
table `t`, of the IDs of the sessions a rename replaced (`replaced`), and of the files of the state
directory (`files`) and what the sweep read of their bytes (`contents`): each ID of a file
(`idsIn`), once and in order (`sortIds`), whose session is an orphan (`orphan`) and whose name
record tells nothing this linger may act on (`Carried.unreadable`), a newer linger's or one a read
could not read, which a sweep tells, so that a record a newer linger wrote, or a failing disk keeps
from a read, is seen, a live session's too. -/
@[expose]
def orphaned (t : Table) (replaced : List String) (files : List Migrate.File)
    (contents : Contents) : List String :=
  sortIds
    ((idsIn files).filter fun id =>
      orphan t (carriedIn files contents) replaced id && (carriedIn files contents id).unreadable)

/-- **The order in which a sweep re-links sessions**, of the files of the state directory and what
the sweep read of their bytes (`contents`), of the IDs `ids`: first each whose name record carries a
name (`Carried.named`), then each other that is a key (`Target.Name.Valid`), then each other, a
fresh ID, each part in order (`sortIds`), so that a session whose record carries a name takes it
before a key whose record carries none, or holds none, takes it as its own, and no listing's order
decides which session a name reaches. -/
@[expose]
def relinkOrder (files : List Migrate.File) (contents : Contents) (ids : List String) :
    List String :=
  sortIds (ids.filter fun id => (carriedIn files contents id).named) ++
    sortIds
      (ids.filter fun id =>
        !(carriedIn files contents id).named && decide (Target.Name.Valid id)) ++
    sortIds
      (ids.filter fun id => !(carriedIn files contents id).named && !decide (Target.Name.Valid id))

/-- **The sessions a sweep re-links**, of the table `t`, of the IDs of the sessions a rename
replaced (`replaced`), and of the files of the state directory (`files`) and what the sweep read of
their bytes (`contents`): each ID of a file (`idsIn`), once and in the order of re-links
(`relinkOrder`), whose session is an orphan (`orphan`), whose name record this linger may act on
(`Carried.unreadable`), carrying a name, none, or holding none, and whose files the sweep keeps
whole (`keptWhole`): its checkpoint or its end record is there, and it holds more than a dismissed
end record; a live session's too, whose daemon wrote its end record as it began. A start places the
entry of the fresh ID it claimed before its daemon writes the ID's checkpoint or end record, and a
sweep lists the state directory before it reads the names directory, so that the ID of a start that
has not placed its entry has no record a sweep sees, and is no session it re-links. -/
@[expose]
def relinkable (t : Table) (replaced : List String) (files : List Migrate.File)
    (contents : Contents) : List String :=
  relinkOrder files contents
    ((idsIn files).filter fun id =>
      orphan t (carriedIn files contents) replaced id &&
        !(carriedIn files contents id).unreadable &&
        keptWhole files contents id)

/-- **The name a re-link of the session with ID `id` starts from**, of what its name record says
(`carried`): the name it carries; and, for one whose record carries none or holds none, its ID where
that is a key (`Target.Name.Valid`), the name the session had, and else the digits of its fresh ID
without its dot, the first `Target.Name.maxLen` of them, a key a person can type, as of a session
an older linger started whose entry went before a sweep wrote its record, so that an ID of more
digits than a key holds, which no linger makes, still leads to a name an entry can hold. -/
@[expose]
def relinkBase (carried : Carried) (id : String) : String :=
  match carried with
  | .name name => name
  | _ =>
    if decide (Target.Name.Valid id) then id
    else String.ofList ((id.toList.drop 1).take Target.Name.maxLen)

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

/-- **A step of a rename that replaces a session**, the one the new name led to, which no process
holds and whose checkpoint is not there (`held`), as the rename makes it holding the names lock and
the replaced session's locks. -/
inductive Step where
  /-- Remove the replaced session's end record, so that none of its records is there and no sweep
  re-links it (`there`, `relinkable`). -/
  | forget
  /-- Remove the new name's entry, which leads to the replaced session. -/
  | unname
  /-- Place the new name's entry, leading to the renamed session, as the old name's moves there or
  an entry made for it, as a rename leaves the table (`Directory.rename`). -/
  | place
  /-- Remove every file of the replaced session (`sweepReplaced`). -/
  | sweep
  deriving DecidableEq, Repr

/-- **What a step of a rename that replaces a session leaves** of the names table and of the files
of the state directory (`state`), of a rename of the session with ID `id`, which `old` leads to, to
`new`, which led to the session with ID `gone`: its end record gone; the entry of `new` gone; the
entry of `old` gone and one of `new` that leads to `id` before the others; or every file of `gone`
gone. -/
@[expose]
def Step.run (old new id gone : String) (state : Table × List Migrate.File) :
    Step → Table × List Migrate.File
  | .forget =>
    (state.1, state.2.filter (· != ({ dir := "", name := gone ++ ".end" } : Migrate.File)))
  | .unname => (state.1.filter (·.1 != new), state.2)
  | .place => ((new, id) :: state.1.filter (·.1 != old), state.2)
  | .sweep => (state.1, state.2.filter fun f => Migrate.File.id f != some gone)

/-- What the steps `steps` of a rename that replaces a session leave, one after another, of the
names table and of the files of the state directory (`state`), as `Step.run` says of each. -/
@[expose]
def runAll (old new id gone : String) (steps : List Step) (state : Table × List Migrate.File) :
    Table × List Migrate.File := steps.foldl (Step.run old new id gone) state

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

/-! ## The names a sweep re-links orphans to -/

/-- **Whether a name is taken** in a table, as a re-link reads it, of the IDs some session's files
have (`ids`) and of what each session's name record says (`carried`): an entry has it, or it is a
key no entry leads to, which leads to the ID it is (`Names.resolve`), some session's files have
that ID, and that session's record lets the key lead there (`keeps`) or tells nothing this linger
may act on (`Carried.unreadable`); not a key whose record carries another name, which leads
nowhere, nor one whose record holds no name, which a re-link may take, its own session's where no
session whose record carries that name took it first (`relinkOrder`). -/
@[expose]
def taken (ids : List String) (carried : String → Carried) (t : Table) (name : String) : Bool :=
  (t.lookup name).isSome ||
    (decide (Target.Name.Valid name) && !t.any (·.2 == name) && ids.contains name &&
      (keeps (carried name) name || (carried name).unreadable))

/-- **The `k`th name a re-link may take**, of the name it starts from (`base`): its `k`th candidate
(`candidate`), the name itself and then that name with `-2`, `-3` and so on; but, past the first, a
key's cut to leave room within a key's `Target.Name.maxLen` characters for `-` and the decimal
digits of `k`, so that a key's candidates are keys, which a command takes though one starts with
`-`, as an older linger's key may. -/
@[expose]
def relinkCandidate (base : String) (k : Nat) : String :=
  if decide (Target.Name.Valid base) && 2 ≤ k then
    String.ofList (base.toList.take (Target.Name.maxLen - 1 - (toString k).length)) ++ "-" ++
      toString k
  else candidate base k

/-- **The name a re-link gives an orphan none of whose candidates is free**, as of a table of
`10 ^ 79` entries or more, of its ID `id`: the ID itself where it is a key (`Target.Name.Valid`),
which is no other session's, and else the fresh ID's first `Target.Name.maxBytes` characters, its
dot and its digits, which is no key, so that the entry it places takes no other session's key, and
the next sweep, which finds that entry, re-links nothing. -/
@[expose]
def relinkLast (id : String) : String :=
  if decide (Target.Name.Valid id) then id else String.ofList (id.toList.take Target.Name.maxBytes)

/-- The re-links' walk through the orphans `rest`, of the IDs some session's files have (`ids`),
what each session's name record says (`carried`), the table the sweep read, migrated (`t`), and
the entries the re-links before them placed (`done`): each orphan takes, as an entry after them
that leads to its ID, the first of the names it may take (`relinkCandidate`) of the name it starts
from (`relinkBase`) that a command takes (`Target.Name.Accepted`), so that its entry reads back as
that name, and that is not taken in the table and those entries (`taken`), of as many as they have
entries and the files have IDs, and two more, so that, since from the second on no two of them are
one name, one is free, whatever is taken, of any table of fewer than `10 ^ 79` entries, whose
candidates are all names a command takes; and, where none is free, the name `relinkLast` gives
it. -/
@[expose]
def relinkFrom (ids : List String) (carried : String → Carried) (t done : Table) :
    List String → Table
  | [] => done
  | id :: rest =>
    relinkFrom ids carried t
      (done ++
        [((((List.range ((t ++ done).length + ids.length + 2)).map fun i =>
                      relinkCandidate (relinkBase (carried id) id) (i + 1)).find?
                  fun c => decide (Target.Name.Accepted c) && !taken ids carried (t ++ done) c).getD
              (relinkLast id),
            id)])
      rest

/-- **The entries a sweep's re-links place**, each a name and the ID it leads to, of the table `t`,
of the IDs of the sessions a rename replaced (`replaced`), and of the files of the state directory
(`files`) and what the sweep read of their bytes (`contents`): of each session the sweep re-links
(`relinkable`), in their order, the first of the names it may take (`relinkCandidate`) of the name
its records carry, or of its key or its fresh ID's digits where they carry none (`relinkBase`),
that a command takes and that is not taken (`taken`) in the table as a load migrates it
(`migrate`) and the re-links before it left it, or, where none is, its own (`relinkFrom`,
`relinkLast`): no entry has it, and it is no key
no entry leads to whose session's files are there and whose record lets the key lead to it or
tells nothing; the name itself where it is free,
and else that name with `-2`, `-3` and so on, where another session holds it now, as an entry that
leads it elsewhere or a key that leads to a session whose files are there, so that a session whose
entry a crash, a bug or a person lost is reached again by a name, and never by one that leads to
another session. A sweep tells each re-link it placed, the name and the ID, since the session is
reached by that name from then on (`Directory.told`). -/
@[expose]
def relinked (t : Table) (replaced : List String) (files : List Migrate.File)
    (contents : Contents) : Table :=
  relinkFrom (idsIn files) (carriedIn files contents) (migrate (idsIn files) t) []
    (relinkable t replaced files contents)

/-- The least of `names`, as `String`'s order orders them, if any. -/
@[expose]
def leastName (names : List String) : Option String :=
  names.foldl (fun best name => some ((best.filter fun b => decide (b < name)).getD name)) none

/-- **The name records a sweep writes**, each an ID and the name it carries, of the table `t`, of
the IDs of the sessions a rename replaced (`replaced`), and of the files of the state directory
(`files`) and what the sweep read of their bytes (`contents`): of each ID of a file of the state
directory (`idsIn`), once and in order (`sortIds`), the least of the names that lead to it
(`leastName`) by an entry of the table as a load migrates it (`migrate`) or by one its re-links
place (`relinked`), where its name record carries another name, none or holds none (`carriedIn`),
as each session an older linger started carries none, a rename that a crash or an older linger
made leaves the name it moved from, and a re-link to a candidate leaves the name it started from;
and none of an ID whose record a newer linger wrote or a read could not read
(`Carried.unreadable`), which stays as it is. So each record a sweep reads whole carries, once the
sweep is over, a name that leads to its session as a load migrates it, a live session's too, one
name however many lead to it, so that the next sweep writes it again only where what leads to the
session changed, and a session an older linger started is migrated, never taken as it is. -/
@[expose]
def restored (t : Table) (replaced : List String) (files : List Migrate.File)
    (contents : Contents) : List (String × String) :=
  (sortIds (idsIn files)).filterMap fun id =>
    (leastName
          ((migrate (idsIn files) t ++ relinked t replaced files contents).filterMap fun e =>
            if e.2 == id then some e.1 else none)).bind
      fun name =>
      if carriedIn files contents id != .name name && !(carriedIn files contents id).unreadable then
        some (id, name)
      else none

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
crash leaves one whose bytes never reached the device; a read of the entry failed; the names
directory could not be listed; or, of a key no entry has, the name record of the session whose ID
it is was written by a newer linger, holds no name, or a read of it failed, so that whether the
key still leads to it cannot be told. -/
inductive Unread where
  /-- The name's entry, the file `file`, holds no session ID. -/
  | empty (file : String)
  /-- A read of the name's entry, the file `file`, failed, as `why` says. -/
  | failed (file why : String)
  /-- The names directory could not be listed, as `why` says. -/
  | unlisted (why : String)
  /-- A newer linger wrote the name record of the session with ID `id`, the key, in the format
  `format`, which this one does not read. -/
  | recordNewer (id : String) (format : Nat)
  /-- The name record of the session with ID `id`, the key, holds no name. -/
  | recordUndecodable (id : String)
  /-- A read of the name record of the session with ID `id`, the key, failed, as `why` says. -/
  | recordFailed (id why : String)
  deriving Repr, DecidableEq

/-- **Where a read of the names directory leads a name**: to the ID, `none` for nowhere, or nowhere
it can tell, as `Unread` says why. -/
inductive Lookup where
  /-- The name leads to this ID, or nowhere (`none`). -/
  | leads (id : Option String)
  /-- The read tells nothing of the name, as `why` says. -/
  | unread (why : Unread)
  deriving Repr, DecidableEq

/-! ## A sweep's writes

A sweep looks first without the names lock, and takes it, at one attempt, only where that look
finds a write to make, so that it never waits for a rename. Holding it, it lists the state
directory, then reads the names directory and then the name records and end records the listings
found, and makes every write of those reads alone, under that one hold (`Directory.writes`): the
entries its re-links place, the name records it writes and then the files it removes, each ID's
holding the ID's locks. So no rename moves an entry between its reads and its writes, and no write
of a sweep acts on a read a rename made stale, as a read that misses an entry a rename was moving
would re-link its session under its old name, or write back a name the rename replaced. It starts
no write once `sweepMs` has passed since it took the lock (`Directory.nextWrite`). Of the writes it
starts, it skips one that fails and tells it; it skips untold one that gives way to a start
(`Outcome.yielded`): a removal whose ID's lock a start holds, at one attempt, as a start that
claimed the ID holds it until its daemon holds the ID, and a re-link onto a key whose locks a start
holds, or that a start took, or whose entry a start placed since the sweep read, so that a start in
progress is told as nothing; and it tells the writes it did not start, which the next sweep makes.
It tells the entries its re-links placed, never one it did not place, and the orphans it keeps and
cannot re-link, of the reads it took holding the lock, and where it took no lock, the orphans of
its first look alone (`Directory.told`). A listing prints its rows before the sweep writes
anything. Where it cannot take the lock, it writes nothing. -/

/-- **What a sweep reads at once**: what a read of the names directory found, what the listings of
the state directory found, which it reads first, and what it read of the bytes of the name records
and end records they found. -/
structure Reads where
  /-- What the read of the names directory found. -/
  read : Read
  /-- What the listings of the state directory found. -/
  listing : Listing
  /-- What the sweep read of the bytes of the name records and end records the listings found. -/
  contents : Contents

/-- **A write a sweep makes**: an entry a re-link places, which gives the name `name` to the session
with ID `id` as a start's creation of an entry does (`Op.create`), never replacing an entry a start
placed since the sweep read, and, onto a key other than `id`, only holding that key's locks, taken
at one attempt, where a look holding them finds that the key leads to no session of its own
(`taken`), so that it takes no key a start is giving its session; a name record it writes, of the
session with ID `id`, carrying the name `name`; or the removal of the files it sweeps of the ID
`id`, which it makes holding the ID's locks, taken at one attempt, so that it takes nothing of an ID
a start claimed and holds. -/
inductive Write where
  /-- Place the entry that gives the name `name` to the session with ID `id`. -/
  | relink (name id : String)
  /-- Write the name record of the session with ID `id`, carrying the name `name`. -/
  | record (id name : String)
  /-- Remove the files the sweep sweeps of the ID `id`. -/
  | remove (id : String)
  deriving DecidableEq, Repr

/-- How long, in milliseconds, a sweep starts writes once it took the names lock: half of what a
rename waits for the lock before it refuses (`lockWaitMs`), so that a rename that began to wait as
the sweep took the lock has half its wait left once the sweep starts its last write. -/
@[expose]
def sweepMs : Nat := lockWaitMs / 2

/-- **The write a sweep starts next within `budget` milliseconds**, of the time it took the names
lock (`since`) and the time now, in milliseconds of the monotonic clock, and the writes it has not
started: the first of them, while less than `budget` has passed since it took the lock, and none
once it has, or once none is left, so that no write starts past the deadline, whatever the writes
before it took, a write that blocks included. -/
@[expose]
def writeWithin (budget since now : Nat) : List Write → Option (Write × List Write)
  | [] => none
  | w :: rest => if now < since + budget then some (w, rest) else none

/-- **The write a sweep starts next**, within `sweepMs` of taking the names lock (`writeWithin`). A
write that fails, or gives way to a start, is skipped, and the next starts. -/
@[expose]
def writeNext (since now : Nat) (left : List Write) : Option (Write × List Write) :=
  writeWithin sweepMs since now left

/-- **What came of a write a sweep started**: it was made; it gave way to a start, so that it is
not told, as a lock it takes at one attempt was held, the lock of an ID a start claimed, or of a
key a start is giving its session, or a look holding a key's locks found the key taken (`taken`),
or the entry it would place was there, as a start placed it since the sweep read; or it failed, as
`why` says. -/
inductive Outcome where
  /-- The write was made. -/
  | made
  /-- The write gave way to a start. -/
  | yielded
  /-- The write failed, as `why` says. -/
  | failed (why : String)
  deriving DecidableEq, Repr

/-- **What a sweep tells**: the sessions whose records it keeps though no name leads to them and
which it cannot re-link, the entries its re-links placed, each name and the ID it leads to, the
writes it started that failed, each with why, and the writes it did not start, as `sweepMs` had
passed, which the next sweep makes. -/
structure Told where
  /-- The sessions whose records the sweep keeps though no name leads to them, and which it cannot
  re-link. -/
  orphans : List String
  /-- The entries the sweep's re-links placed, each name and the ID it leads to. -/
  relinked : Table
  /-- The writes the sweep started that failed, each with why. -/
  failed : List (Write × String)
  /-- The writes the sweep did not start. -/
  left : List Write
  deriving DecidableEq, Repr

/-- **What a names directory is made of**: which ID a name leads to and which name an ID shows as,
what a start's claim of a name and a rename leave of the table, what a rename does, how each
operation places a name on disk, the file a name's entry is in and the name a file holds, the
bytes a session's name record holds, whether a process that holds a session's locks may act as its
owner, what a process leaves of the lock files as it lets a name's locks go, what a process does
about a session's lock it tried, from who holds it, how long a rename waits for the names lock,
what a command's load leaves of the table, each name that holds a bidirectional control moved, what
a migration moves of an older linger's state and removes of it, what a sweep removes of the state
directory's files, the sessions whose records it keeps though no name leads to them and cannot
re-link, the entries its re-links place and the name records it writes, the writes it makes of
what it read and which it starts next, what it tells, the IDs a load and a sweep migrate the names
table over, the steps a rename that replaces a session makes, what a prune removes of the names
table, how a session's name record is placed on disk, what each change of an entry and each write
of a record flushes to the device, where a read of the names directory leads a name, which name a
listing shows a session by and which of its entries a read could not read. -/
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
  /-- The bytes a session's name record holds of the name that leads to it. -/
  recordBytes : String → List UInt8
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
  replaced, of what the listings of the state directory found and of what the sweep read of the
  bytes of their files. -/
  sweep : Read → List String → List String → Listing → Contents → List Migrate.File
  /-- The sessions whose records a sweep keeps though no name leads to them and which it cannot
  re-link, which it tells, of what a read of the names directory found, of the IDs of the sessions
  a rename replaced, of what the listings of the state directory found and of what the sweep read
  of the bytes of their files. -/
  orphans : Read → List String → Listing → Contents → List String
  /-- The entries a sweep's re-links place, each a name and the ID it leads to, of what it reads as
  `orphans` does, each of which it tells. -/
  relinks : Read → List String → Listing → Contents → Table
  /-- The name records a sweep writes, each an ID and the name its record carries, of what it reads
  as `orphans` does. -/
  records : Read → List String → Listing → Contents → List (String × String)
  /-- The writes a sweep makes, in order, of what its first look found without the names lock and
  of what it read holding the lock, `none` where it could not take it. -/
  writes : Reads → Option Reads → List Write
  /-- The write a sweep starts next and the writes it then has not started, of the time it took the
  names lock, the time now and the writes it has not started, `none` for none. -/
  nextWrite : Nat → Nat → List Write → Option (Write × List Write)
  /-- What a sweep tells, of what its first look found without the names lock, of what it read
  holding the lock, `none` where it took none, and of what came of each write it started, in
  order. -/
  told : Reads → Option Reads → List Outcome → Told
  /-- The IDs a command's load and a sweep migrate the names table over (`migrate`), of the files
  the listings of the state directory found. -/
  sessionIds : List Migrate.File → List String
  /-- The steps a rename that replaces a session makes, in order. -/
  replaces : List Rename.Step
  /-- What a prune removes of the names table, of what a read of the names directory found, of the
  IDs a live process holds a lock of and of what the listings of the state directory found. -/
  prune : Read → List String → Listing → Table
  /-- How a session's name record is placed on disk, of a temporary sibling of its writer's own
  that holds its bytes. -/
  recordCall : Call
  /-- What each change of an entry flushes to the device: its creation's, its move's and its
  removal's, and each write of a session's name record. -/
  flushes : Os.Place.Flushes
  /-- Where what a read of the names directory found leads a name, of what a read of the name
  record of the session whose ID is the name found, or why it tells nothing of it. -/
  lookup : Read → Os.Found (List UInt8) → String → Lookup
  /-- The name a listing shows the session with an ID by, of the names table it read and of what a
  read of the session's name record found, if any. -/
  shows : Table → Os.Found (List UInt8) → String → Option String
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

/-- **Where a name with no entry of its own leads, checked against its key's record**, of what a
read of the name record of the session whose ID is the name found (`record`) and of where `resolve`
leads the name (`found`): a name that leads to the ID that is itself, by its key, leads there where
that ID's record carries no name, or that name; nowhere where it carries another name, as a rename
gave that session the other name, whose entry has gone or cannot be read, so that the key reaches
the session it named no more, and a start under it gives it a fresh ID; and nowhere it can tell
where a newer linger wrote the record (`Unread.recordNewer`, `NameRecord.newer`), it holds no name
(`Unread.recordUndecodable`), which a sweep writes again with the name of an entry that leads to
the session, or else, where the session's checkpoint or end record is there, with the name it
re-links the session to, which it tells, and which it removes with the session's other files where
neither is, or its read failed (`Unread.recordFailed`). Any other name leads where `resolve` leads
it. -/
@[expose]
def keyed (name : String) (record : Os.Found (List UInt8)) (found : Option String) : Lookup :=
  if found = some name then
    match record with
    | .missing => .leads found
    | .found bytes =>
      match NameRecord.decode bytes with
      | some carried => if carried = name then .leads found else .leads none
      | none =>
        match NameRecord.newer bytes with
        | some format => .unread (.recordNewer name format)
        | none => .unread (.recordUndecodable name)
    | .failed why => .unread (.recordFailed name why)
  else .leads found

/-- **Where a read of the names directory leads a name**, of a names directory `N` and of what a
read of the name record of the session whose ID is the name found (`record`): nowhere it can tell
where the names directory could not be listed (`Unread.unlisted`), or where the name's entry, the
file whose name holds the name (`entryName`), holds no ID (`idOf`, `Unread.empty`) or could not be
read (`Unread.failed`); where the name's entry holds an ID, where `resolve` leads it in the table
of the entries the read could read (`readable`); and, for a name with no entry the read could read,
a names directory that is not there holding none and an entry that went as it was read leading as
one that is gone, where `resolve` leads it in that table, checked against its key's record
(`keyed`). -/
@[expose]
def lookupOf (N : Directory) (read : Read) (record : Os.Found (List UInt8)) (name : String) :
    Lookup :=
  match read with
  | .failed why => .unread (.unlisted why)
  | .missing => keyed name record (N.resolve [] name)
  | .found files =>
    match files.find? fun file => N.entryName file.1 == some name with
    | some (file, .found bytes) =>
      if (N.idOf bytes).isSome then .leads (N.resolve (readable N read) name)
      else .unread (.empty file)
    | some (file, .failed why) => .unread (.failed file why)
    | _ => keyed name record (N.resolve (readable N read) name)

/-- **The name a listing shows the session with ID `id` by**, of a names directory `N`, of the
names table the listing read (`t`) and of what a read of the session's name record found
(`record`): the name it shows in the table (`nameOf`) where an entry leads to it, or where its
record lets its key lead to it (`keeps`), carrying no name or that key; and none where the record
carries another name, which a sweep re-links it to, or tells nothing, so that a listing shows a
session by no name that a command leads elsewhere, or refuses. -/
@[expose]
def shownOf (N : Directory) (t : Table) (record : Os.Found (List UInt8)) (id : String) :
    Option String :=
  (N.nameOf t id).filter fun _ => t.any (·.2 == id) || keeps (Carried.of record) id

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

/-- **The writes a sweep makes of what it read holding the names lock**, of a names directory `N`
and of those reads (`reads`), in order: each entry its re-links place (`relinks`), as their walk
gives them; each name record it writes (`records`); and then the files of each ID it sweeps, each
ID once, in order (`sortIds`, `sweep`), so that a session is named and its name carried before any
file of another goes. -/
@[expose]
def writesOf (N : Directory) (reads : Reads) : List Write :=
  (N.relinks reads.read [] reads.listing reads.contents).map (fun e => Write.relink e.1 e.2) ++
    (N.records reads.read [] reads.listing reads.contents).map (fun r => Write.record r.1 r.2) ++
    (sortIds
          ((N.sweep reads.read [] [] reads.listing reads.contents).filterMap
              Migrate.File.id).eraseDups).map
      Write.remove

/-- **What a sweep tells**, of a names directory `N`, of what its first look found without the
names lock (`first`), of what it read holding the lock, `none` where it took none, and of what came
of each write it started, in the order it started them: of the reads it took holding the lock, the
sessions it keeps and cannot re-link (`orphans`), the entries of the re-links among its writes that
were made, the writes that failed, each with why, and the writes it did not start, each once; none
of a write that gave way to a start (`Outcome.yielded`); and, where it took no lock, the sessions
its first look found it keeps and cannot re-link, and nothing else, so that it tells no re-link it
did not place, nor one of a read a rename may have made stale. -/
@[expose]
def toldOf (N : Directory) (first : Reads) : Option Reads → List Outcome → Told
  | none, _ =>
    { orphans := N.orphans first.read [] first.listing first.contents
      relinked := []
      failed := []
      left := [] }
  | some held, outcomes =>
    { orphans := N.orphans held.read [] held.listing held.contents
      relinked :=
        ((writesOf N held).zip outcomes).filterMap fun p =>
          match p with
          | (.relink name id, .made) => some (name, id)
          | _ => none
      failed :=
        ((writesOf N held).zip outcomes).filterMap fun p =>
          match p.2 with
          | .failed why => some (p.1, why)
          | _ => none
      left := (writesOf N held).drop outcomes.length }

/-- **Whether two listings of the state directory found the same files**, each in an order of its
own: both whole, with the same files, each as often, in any order (`filesOf`), or neither whole. -/
@[expose]
def Listing.Same (a b : Listing) : Prop :=
  match (filesOf a).toOption, (filesOf b).toOption with
  | some fa, some fb => fa.Perm fb
  | none, none => True
  | _, _ => False

/-- What a read of the names directory finds once an entry was placed in the file `file`, holding
`bytes`: that file after the others, in a names directory that was not there too. -/
@[expose]
def Read.placed (file : String) (bytes : List UInt8) : Read → Read
  | .missing => .found [(file, .found bytes)]
  | .found files => .found (files ++ [(file, .found bytes)])
  | .failed why => .failed why

/-- What the listings of the state directory find once the file `name` was written at its top: the
top's listing holds it after the others, unless it held it already, in a top that was not there
too. -/
@[expose]
def Listing.wrote (name : String) : Listing → Listing
  | [] => [("", .found [name])]
  | (dir, found) :: rest =>
    if dir == "" then
      (dir,
          match found with
          | .found names => .found (if names.contains name then names else names ++ [name])
          | .missing => .found [name]
          | .failed why => .failed why) ::
        rest
    else (dir, found) :: Listing.wrote name rest

/-- What the listings of the state directory find once every file of the ID `id` went
(`Migrate.File.id`). -/
@[expose]
def Listing.removed (id : String) (listing : Listing) : Listing :=
  listing.map fun d =>
    (d.1,
      match d.2 with
      | .found names =>
        .found (names.filter fun name => Migrate.File.id { dir := d.1, name := name } != some id)
      | found => found)

/-- **What a sweep reads once it made the write `w`**, of a names directory `N`, of what it read
before (`reads`), where nothing else changed the names directory or the state directory: of a
re-link, the names directory holds the entry's file (`entryFile`) with the bytes of its ID
(`entryBytes`); of a record, the top of the state directory holds the ID's name record, whose read
finds the bytes that carry the name (`recordBytes`); and of a removal, no file of the ID is left. -/
@[expose]
def Reads.wrote (N : Directory) (reads : Reads) : Write → Reads
  | .relink name id =>
    { reads with read := Read.placed (N.entryFile name) (N.entryBytes id) reads.read }
  | .record id name =>
    { reads with
      listing := Listing.wrote (id ++ ".name") reads.listing
      contents :=
        ({ dir := "", name := id ++ ".name" }, .found (N.recordBytes name)) :: reads.contents }
  | .remove id => { reads with listing := Listing.removed id reads.listing }

/-- What a sweep reads once it made the writes `writes`, one after another, of what it read before
(`reads`), as `Reads.wrote` says of each. -/
@[expose]
def Reads.after (N : Directory) (reads : Reads) (writes : List Write) : Reads :=
  writes.foldl (Reads.wrote N) reads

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

/-- **No record outlives every name that leads to its session, but an orphan's, and each orphan
is re-linked to the name its records carry**, of a names directory `N`: in a table linger keeps
(`Wf`), an ID is named (`named`) exactly when some name leads to it (`resolve`); a sweep removes
exactly the files `swept` says of the names table a read of the names directory found whole, of the
files the listings of the state directory found whole (`wholeOf`, `filesOf`) and of what it read of
their bytes, and none where either is not whole, as when an entry holds no ID or could not be read,
or a directory could not be listed, so that no file of a session goes for a name its read could not
see; of a session no name leads to as its records carry it (`linked`), an orphan (`orphan`), whose
checkpoint or end record is there (`there`), or whose name record a newer linger wrote or a read
could not read, no file goes, its log and its lock files staying with its records, since an entry
can be lost, but every file of one that holds only a dismissed end record (`dismissedOnly`), as a
kill left it; it re-links exactly the orphans `relinked` says, each to the name its records carry,
or to its key or the digits of its fresh ID where they carry none or hold none, or, where another
session holds that name now, to the first of its candidates no session holds, `-2`, `-3` and so on,
a live session included, and none whose records are not there, as a start's before it places its
entry, and tells each; it writes exactly the name records `restored` says, each entry's, as a load
migrates its name, and each re-link's, whose record carries another name, none or holds none, and
none a newer linger wrote or a read could not read, so that every session a name leads to carries
it, a session an older linger started too; it tells exactly the orphans `orphaned` says whose
records it keeps and cannot re-link, those whose name record a newer linger wrote or a read could
not read, so that such a record is seen; and it re-links, writes and tells none where either read
is not whole. Its writes are exactly those of what it read holding the names lock (`writesOf`),
re-links, then records, then removals, never of what it read before it took the lock, and none
where it could not take it; and it starts each next as `writeNext` says, none once `sweepMs` has
passed since it took the lock. It tells exactly what `toldOf` says: each write it planned is made,
gives way to a start untold, or is told once, as failed or as not started, and each re-link it
tells it placed, of the reads it took holding the lock. A load and a sweep migrate the names table
over one set of IDs, those of every file the listings of the state directory found (`idsIn`). The
order the listings found the files in changes none of its writes (`Listing.Same`), and a sweep over
the reads a sweep's writes left (`Reads.after`) writes nothing, a table with two entries that lead
to one ID included, of a names table that holds no name with a bidirectional control, as a load
leaves it. -/
@[expose]
def RecordsNamed (N : Directory) : Prop :=
  (∀ t, Wf t → ∀ id, named t id = true ↔ ∃ name, N.resolve t name = some id) ∧
    (∀ read held replaced listing contents,
      N.sweep read held replaced listing contents =
        ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
              (filesOf listing).toOption.map fun files => swept t held replaced files contents).getD
          []) ∧
    (∀ read replaced listing contents,
      N.orphans read replaced listing contents =
        ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
              (filesOf listing).toOption.map fun files => orphaned t replaced files contents).getD
          []) ∧
    (∀ read replaced listing contents,
      N.relinks read replaced listing contents =
        ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
              (filesOf listing).toOption.map fun files => relinked t replaced files contents).getD
          []) ∧
    (∀ read replaced listing contents,
      N.records read replaced listing contents =
        ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
              (filesOf listing).toOption.map fun files => restored t replaced files contents).getD
          []) ∧
    (∀ first held, N.writes first held = (held.map (writesOf N)).getD []) ∧
    (∀ since now left, N.nextWrite since now left = writeNext since now left) ∧
    (∀ first held outcomes, N.told first held outcomes = toldOf N first held outcomes) ∧
    (∀ files, N.sessionIds files = idsIn files) ∧
    (∀ reads listing,
      Listing.Same reads.listing listing → writesOf N { reads with listing } = writesOf N reads) ∧
    ∀ reads,
      (∀ t, wholeOf N.entryName N.idOf reads.read = .ok t → ∀ e ∈ t, holdsBidi e.1 = false) →
        writesOf N (Reads.after N reads (writesOf N reads)) = []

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
leads to where the change placed them and nothing where it removed them; and a process writes a
session's name record whole, renaming a temporary sibling of its own over it, as rename(2) replaces
(`recordCall`), so that no reader finds part of one, and flushing the same, so that once the write
returned a crash leaves the name it carries; so that a power cut takes no name from the session it
leads to, and a sweep after it finds every entry and every record whole. -/
@[expose]
def EntriesDurable (N : Directory)
    (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray) :
    Prop := N.recordCall = .replace ∧ ∀ old new, afterCrash N.flushes old new = new

/-- **What the listings of the state directory find of what it holds throughout them**, of a
listing `listed`, as `Os.Dir.Whole` speaks of it, and of each directory of the state directory,
its top as `""`, `logs` and `.locks`, with the names it holds throughout the listings (`held`):
each directory and what its listing reports. -/
@[expose]
def listingOf (listed : List String → Os.Found (List String)) (held : List (String × List String)) :
    Listing := held.map fun d => (d.1, listed d.2)

/-- **What a read of the names directory finds of what it holds throughout it**, of a listing
`listed`, as `Os.Dir.Whole` speaks of it, of the names of the files the names directory holds
throughout the read (`held`) and of what the read of each file's bytes found (`bytes`): each file
its listing reports, with what the read of its bytes found. -/
@[expose]
def readOfListing (listed : List String → Os.Found (List String)) (held : List String)
    (bytes : String → Os.Found (List UInt8)) : Read :=
  match listed held with
  | .missing => .missing
  | .found names => .found (names.map fun name => (name, bytes name))
  | .failed why => .failed why

/-- **No session loses a file or its name to a listing that missed what its directory holds**, of
a names directory `N` and of a listing `listed`, which the world claim `Os.Dir.Whole` constrains:
of a state directory whose directories hold `held` throughout a sweep's or a prune's listings, and
a names directory that holds the files `names` throughout its read, whatever else they find, and
whatever the reads of their bytes find, and whatever live processes hold: of a session whose
checkpoint the top holds throughout, or whose end record it holds throughout and no read found to
be a dismissal, a sweep removes no file and a prune no entry that leads to it; and of a session
an entry the names directory holds throughout leads to, as the read of its bytes found, a sweep
removes no file and re-links none to it. So a listing that failed partway, which linger reads as a
failure, never as the names it read before, costs no session a file or its name, and gives none a
second name. -/
@[expose]
def ListingsKeep (N : Directory) (listed : List String → Os.Found (List String)) : Prop :=
  (∀ (held : List (String × List String)) (names : List String)
      (bytes : String → Os.Found (List UInt8)) (live : List String) (contents : Contents)
      (top : List String) (id : String),
      ("", top) ∈ held →
        (id ++ ".ckpt" ∈ top ∨
          id ++ ".end" ∈ top ∧
            ∀ b,
              contents.lookup { dir := "", name := id ++ ".end" } = some (.found b) →
                Record.decode b ≠ some .dismissed) →
        (∀ f ∈ N.sweep (readOfListing listed names bytes) live [] (listingOf listed held) contents,
            Migrate.File.id f ≠ some id) ∧
          ∀ e ∈ N.prune (readOfListing listed names bytes) live (listingOf listed held), e.2 ≠ id) ∧
    ∀ (held : List (String × List String)) (names : List String)
      (bytes : String → Os.Found (List UInt8)) (live : List String) (contents : Contents)
      (file name : String) (b : List UInt8) (id : String),
      file ∈ names →
        N.entryName file = some name →
        bytes file = .found b →
        N.idOf b = some id →
        (∀ f ∈ N.sweep (readOfListing listed names bytes) live [] (listingOf listed held) contents,
            Migrate.File.id f ≠ some id) ∧
          ∀ e ∈ N.relinks (readOfListing listed names bytes) [] (listingOf listed held) contents,
            e.2 ≠ id

/-- **A session a rename replaced never comes back, wherever the rename stopped**, of a names
directory `N`: of a rename of the session with ID `id`, which `old` leads to, to `new`, which led
to the session with ID `gone`, which a name leads to as its records carry it (`linked`) and whose
checkpoint is not there, as a rename replaces no session a live process holds or that was saved
(`held`): whatever steps of its replacement (`replaces`) it made before it stopped, as a crash or a
failed step stops it, and whatever files of the state directory the step it was making had left
(`left`), as a crash partway through its sweep leaves some, a sweep re-links no name to `gone`, the
new one or another with `-2`, so that no name brings it back; and once it made every step, no file
of `gone` is left, so that neither that name nor the session's ID leads to it again, and the names
table is the one a rename leaves (`rename`) of the table without the entry of `new`, so that the
steps move the entry. -/
@[expose]
def ReplacedGone (N : Directory) : Prop :=
  (∀ (old new id gone : String) (t : Table) (files left : List Migrate.File) (contents : Contents)
      (k : Nat),
      linked t (carriedIn files contents) gone = true →
        ({ dir := "", name := gone ++ ".ckpt" } : Migrate.File) ∉ files →
        left ⊆ (Rename.runAll old new id gone (N.replaces.take k) (t, files)).2 →
        (relinked (Rename.runAll old new id gone (N.replaces.take k) (t, files)).1 [] left
              contents).all
          (·.2 != gone)) ∧
    (∀ (old new id gone : String) (t : Table) (files : List Migrate.File),
      (Rename.runAll old new id gone N.replaces (t, files)).2.all fun f =>
        Migrate.File.id f != some gone) ∧
    ∀ (old new id gone : String) (t : Table) (files : List Migrate.File),
      (Rename.runAll old new id gone N.replaces (t, files)).1 =
        N.rename (t.filter (·.1 != new)) old new id

/-- **No command takes a name it cannot read for one that leads nowhere, nor a key for a session a
rename named otherwise, and no listing drops it unseen or shows a session by such a key**, of a
names directory `N`: what a read of the names directory found, and what a read of the name record of
the session whose ID is the name found, lead a name where `lookupOf` says, where `resolve` leads it
in the entries the read could read, and nowhere it can tell where the name's entry holds no ID or
could not be read, or the names directory could not be listed, so that a command that names it
refuses, saying which entry and why, and never takes it for a name that leads nowhere, or starts
anything over it; a key no readable entry has leads to the session whose ID it is only where that
session's name record carries no name or that key, nowhere where it carries another, as a rename
gave it, whose entry broke or went, and nowhere it can tell where a newer linger wrote the record,
which a command names as newer, the record holds no name, or it could not be read (`keyed`), so
that no command reaches a session by the key a rename took from it, and a start under that key
gives it a fresh ID; a listing shows a session by the name `shownOf` says, a key only where its
record lets it lead to the session, as a command reads it; and what a listing of every session
tells of the read is exactly the entries it found but could not read, each name and why
(`unreadOf`), so that a person learns of a name whose entry a crash, a failing disk or a person
broke. -/
@[expose]
def UnreadRefused (N : Directory) : Prop :=
  (∀ read record name, N.lookup read record name = lookupOf N read record name) ∧
    (∀ t record id, N.shows t record id = shownOf N t record id) ∧
    ∀ read, N.unread read = unreadOf N read

end Linger.Session.Names
