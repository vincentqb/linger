module

public section

/-! # What a migration reads of an older linger's state

Where HOME was unset or empty, an older linger kept its state below
`/tmp/linger-$UID/state/<host>`, where this one keeps it in the account's home
(`Os.Env.stateOf`). A migration reads the old place one session ID at a time, a group of files and
of the names its names entries give it, and what the target, the state directory they move to,
holds, and plans what moves, under which names, and what goes; `Linger.Session.CoreSpec`, which
imports this module, states what such a plan does (`Migrate.MovesWhole`). Bodies are exposed: each
definition here is its own specification. -/

namespace Linger.Session.Migrate

/-- A file of a state directory: the directory below the state directory that holds it, `""` for
the state directory itself, and its name there. -/
structure File where
  /-- The directory below the state directory that holds the file, `.locks` or `logs`, and `""`
  for the state directory itself. -/
  dir : String
  /-- The file's name in that directory. -/
  name : String
  deriving DecidableEq, Repr

/-- What the old place holds of one session ID, as a migration reads it. -/
structure Group where
  /-- The ID. -/
  id : String
  /-- The names the session goes by there, as the old place's names table resolves them: the name
  of each names entry that leads to the ID, and the ID itself where no entry leads to it, it is a
  key and no entry has it. -/
  names : List String
  /-- Its records: its checkpoint, end record and final screen, its logs and reports, and the
  temporary siblings of each. Its names entries are its `names`. -/
  records : List File
  /-- Its lock files: its checkpoint lock and its daemon lock. -/
  locks : List File
  /-- Whether a live process holds one of its locks. -/
  held : Bool
  deriving DecidableEq, Repr

/-- A group's files: its records, then its lock files. -/
@[expose]
def Group.files (g : Group) : List File := g.records ++ g.locks

/-- What the target, the state directory the old place's files move to, holds as a migration reads
it. -/
structure Target where
  /-- Its files. -/
  files : List File
  /-- The IDs its sessions have: the ID of each of its files, and the ID each of its names entries
  leads to. -/
  ids : List String
  /-- The names its sessions go by: the name of each of its names entries, and the ID of each of
  its sessions that no entry leads to. -/
  names : List String
  deriving DecidableEq, Repr

/-- What the target's sessions go by, as a name or an ID, which no name a migration gives may
be. -/
@[expose]
def Target.taken (t : Target) : List String := t.names ++ t.ids

/-- Whether the target already holds a group's session: a file of the name of one of the group's
files, or the group's ID among its sessions' IDs. A name it goes by does not block: the session
moves, and takes another name (`MovesWhole`). -/
@[expose]
def Group.blocked (g : Group) (target : Target) : Bool :=
  g.files.any target.files.contains || target.ids.contains g.id

/-- Whether a group moves to the target: no process holds it, it has records, and the target does
not already hold its session (`Group.blocked`). -/
@[expose]
def Group.moving (g : Group) (target : Target) : Bool :=
  !g.held && !g.records.isEmpty && !g.blocked target

/-- What a migration does: the files that move, each to the same name in the target, the names
entries that move with them, the files it removes, and the names entries it removes. -/
structure Plan where
  /-- The files that move, each to the same name in the same directory below the target. -/
  moves : List File
  /-- The names the moved sessions take in the target, in the order the migration gives them: for
  each name a moved session went by in the old place, that name and the name it takes there. Each
  moves the session's entry: the old place's entry of the first name goes, where it has one, and
  the target gains an entry of the second that leads to the session's ID, unless that name is the
  ID. -/
  names : List (String × String)
  /-- The files it removes. -/
  removes : List File
  /-- The names whose entries in the old place it removes with no entry in their place: those of
  a session that has nothing left but lock files, which lead nowhere. -/
  unnames : List String
  deriving DecidableEq, Repr

end Linger.Session.Migrate
