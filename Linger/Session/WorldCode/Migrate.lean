module

public import Linger.Session.WorldCode.Paths
public import Os.WorldCode
import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Migrate
import Linger.Session.CoreCode.Names
import Linger.Session.WorldCode.Names
import Linger.Target.CoreCode.Name

public section

/-! # Linger.Session.Shell.Migrate — an older linger's sessions, moved into this one's state

An older linger run where HOME was unset or empty kept its state below
`/tmp/linger-$UID/state/<host>`, where this one keeps it in the account's home (`Paths.home`). A
command whose state directory is the account's home's moves what such a linger left there into it
as it starts (`atStart`), one session ID at a time and each whole, as the names directory plans it
(`Linger.Session.names.relocate`, `state_moves_whole`), and says on standard error what it did not
move and why, and what it moved (`run`):

* It judges each directory of the old place before it reads anything in it, outermost first
  (`Migrate.judge`): one where nothing is holds nothing to move, and one that is not a directory of
  the user's own that no one else may write in, it does not read.
* It makes nothing of the old place but the `names` and `.locks` its locks need, inside a state
  directory there that it judged, and removes each directory of the old place once empty, but
  `/tmp/linger-$UID`, which holds the sockets where there is no runtime directory.
* It holds the old place's names lock throughout, as an older linger's rename does, waiting for it
  as long as a rename waits (`lockWaitMs`), and the checkpoint and daemon locks of each session ID
  it moves or removes the locks of, taken at one attempt each, so that no process of an older
  linger uses what it moves: an ID whose locks it cannot take is held, and stays whole.
* Of an ID that moves, holding the target's names lock, taken after the old place's, so that no
  sweep of the files no name leads to finds its files there before its names, it places each file
  where no file is, a link on one file system and else a copy made whole and durably and linked
  into place (`Os.Shell.createFile`), the lock files first, holding their locks, then the records,
  and then the target's names entries, through the names directory's own write; then it removes
  the old place's entries, and last its files. A file or an entry that appeared in the
  target since its read keeps the ID whole: it takes back what it placed, and says what the target
  holds. A crash leaves at worst an ID whose files are in both places, which the next command tells
  of the same way.
-/

namespace Linger.Session.Shell.Migrate

open Linger.Session.Migrate (File Group Target)

/-- What `Os.Shell.openDir` finds at `path`, through no link there, as linger's environment policy
tells it (`Linger.Os.Env.Entry`); the descriptor of a directory it closes at once. -/
private def entryAt (path : String) : IO Linger.Os.Env.Entry := do
  match ← Os.Shell.openDir path false with
  | .missing =>
    return .missing
  | .link =>
    return .link
  | .other =>
    return .other
  | .directory fd owner mode =>
    Os.Shell.close fd
    return .directory owner mode

/-- The names of the entries of the directory at `path`, of a listing that reports a failure
partway (`Os.Shell.listFound`); none where no directory is; and a listing that failed throws,
saying why, so that a move reads no listing cut short as what the directory holds. -/
private def namesIn (path : String) : IO (List String) := do
  if !(← System.FilePath.isDir path) then
    return []
  match ← Os.Shell.listFound path with
  | .found names =>
    return names
  | .missing =>
    return []
  | .failed why =>
    throw (IO.userError s!"the directory {path} could not be listed: {why}")

/-- The path of the file `f` of the state directory `dir`. -/
private def pathOf (dir : String) (f : File) : String :=
  if f.dir.isEmpty then s!"{dir}/{f.name}" else s!"{dir}/{f.dir}/{f.name}"

/-- The file `f` as a message names it, below its state directory, as `logs/main.log`. -/
private def shownFile (f : File) : String := if f.dir.isEmpty then f.name else s!"{f.dir}/{f.name}"

/-- What a state directory holds, as a migration reads it (`contents`). -/
structure Contents where
  /-- Each file of the directory, of its `logs` and of its `.locks`. -/
  files : List File
  /-- Its names table. -/
  table : Linger.Session.Names.Table
  /-- The file of each entry of its names directory. -/
  entries : List String

/-- What the state directory at `dir` holds (`Contents`): the files of the directory, of its `logs`
and of its `.locks`, and its names table, as `Session.Names.readOf` reads the names directory's
files through the names directory `names_one_to_one` states (`Linger.Session.names`), each file
whose name holds a name (`entryName`) with its bytes, which hold its ID (`idOf`). A file removed or
unreadable while this reads is left out, and a directory that is not there holds none. -/
def contents (dir : String) : IO Contents := do
  let mut files : List File := []
  for sub in ["", "logs", ".locks"] do
    for name in ← namesIn (if sub.isEmpty then dir else s!"{dir}/{sub}") do
      files := files ++ [{ dir := sub, name }]
  let mut entries : List String := []
  let mut read : List (String × List UInt8) := []
  for name in ← namesIn s!"{dir}/names" do
    if (Linger.Session.names.entryName name).isSome then
      if let .ok bytes← (IO.FS.readBinFile s!"{dir}/names/{name}").toBaseIO then
        entries := entries ++ [name]
        read := read ++ [(name, bytes.data.toList)]
  return { files, table := Linger.Session.Names.readOf Linger.Session.names read, entries }

/-- **The groups of the old place**, of what it holds, `c`, and of the IDs whose locks this process
holds, `locked`: one for each session ID of a file of it (`File.id`) or of an entry, in the order
of their first file or entry, with the files of that ID, its lock files apart, and its names, those
of the entries that lead to it, each the first entry of its name, or else the ID itself, where it
is a name that no entry has (`Names.nameOf`); held unless this process holds its locks. -/
def groupsOf (c : Contents) (locked : List String) : List Group :=
  let ids :=
    (c.files.filterMap (·.id) ++ (c.table.map (·.2)).filter Linger.Session.Names.validKey).eraseDups
  ids.map fun id =>
    let mine := c.files.filter (·.id == some id)
    let named := (c.table.map (·.1)).eraseDups.filter fun n => c.table.lookup n == some id
    { id
      names := if named.isEmpty then (Linger.Session.names.nameOf c.table id).toList else named
      records := mine.filter (·.dir != ".locks")
      locks := mine.filter (·.dir == ".locks")
      held := !locked.contains id }

/-- **What the target holds**, of its contents `c`, as a migration reads it (`Migrate.Target`): its
files, the IDs of its files and of its entries, and the names its sessions go by: each entry's, and
each ID's that no entry leads to, where it shows as itself (`Names.nameOf`). -/
def targetOf (c : Contents) : Target :=
  let ids := (c.files.filterMap (·.id) ++ c.table.map (·.2)).eraseDups
  { files := c.files
    ids
    names :=
      (c.table.map (·.1) ++
          ids.filterMap fun id =>
            if c.table.any (·.2 == id) then none
            else Linger.Session.names.nameOf c.table id).eraseDups }

/-- What the target, of its contents `c`, already holds of the group `g` that keeps it in the old
place (`Group.blocked`): the first of its files the target holds, else the first file of its ID
there, else the first name there that leads to its ID. -/
def blockedWhat (g : Group) (c : Contents) : String :=
  match g.files.find? c.files.contains with
  | some f => shownFile f
  | none =>
    match c.files.find? (·.id == some g.id) with
    | some f => shownFile f
    | none =>
      match c.table.find? (·.2 == g.id) with
      | some entry => s!"the name '{Linger.Target.Name.shown entry.1}', which leads to its ID"
      | none => s!"its ID {g.id}"

/-- A lock of a session ID of the old place that this migration holds: the ID, its file, the path
it took it at, the descriptor that holds it, and whether this made its file, which the listing
before it took it did not hold. -/
private structure Lock where
  /-- The session ID. -/
  id : String
  /-- The lock's file. -/
  file : File
  /-- The path this took it at. -/
  path : String
  /-- The descriptor that holds it. -/
  fd : UInt32
  /-- Whether this made its file. -/
  made : Bool

/-- Let the lock `l` go, deleting its file first, holding it, where this made it or `drop` says,
as only a holder deletes a lock file (`Os.Shell.unlinkHeld`). -/
private def Lock.release (l : Lock) (drop : Bool) : IO Unit := do
  try
    if l.made || drop then
      Os.Shell.unlinkHeld l.fd l.path
  finally
    Os.Shell.close l.fd

/-- Take the checkpoint lock and then the daemon lock of the session `id` in the old place `old`'s
`.locks`, at one attempt each, as an older linger's daemon holds both for its life and its offline
readers the first while they read, of the files `present` the listing before held: both locks, or
none, holding neither, when another process holds one. -/
private def take (old : String) (present : List File) (id : String) : IO (Option (List Lock)) := do
  let mut taken : List Lock := []
  for suffix in [".lock", ".daemon"] do
    let file : File := { dir := ".locks", name := id ++ suffix }
    let path := pathOf old file
    let fd ← Os.Shell.flock Linger.Os.Env.fileMode path
    if fd < 0 then
      for l in taken do
        l.release false
      return none
    taken :=
      taken ++ [{ id, file, path, fd := fd.toUInt64.toUInt32, made := !present.contains file }]
  return some taken

/-- A file this migration placed in the target: its path, the descriptor that holds its lock where
it is a lock file, and whether that descriptor is the placement's own, a copy's, which it closes. -/
private structure Placed where
  /-- The path it placed. -/
  path : String
  /-- The descriptor that holds its lock, a lock file's. -/
  holder : Option UInt32
  /-- Whether `holder` locks a copy, which this placement made and closes. -/
  own : Bool

/-- **Place the old file at `src` at `dst`, where no file is**: a link to it through `link`, as
`Os.Shell.linkNew` makes one, where both are on one file system, else, where the link fails, as
it does across file systems, a copy made whole and durably and linked into place
(`Os.Shell.createFile`), with the bytes of a record and none of a lock file, whose lock `lock`
holds at `src`, and whose copy this locks too, so that no process takes it before its session has
moved: none when a file is at `dst` already, or another process took the copy's lock, and `dst`
stays as it is. -/
private def place (src dst : String) (lock : Option UInt32) (link : String → String → IO Bool) :
    IO (Option Placed) := do
  match ← (link src dst).toBaseIO with
  | .ok true =>
    return some { path := dst, holder := lock, own := false }
  | .ok false =>
    return none
  | .error _ =>
    let bytes ←
      if lock.isSome then
        pure ByteArray.empty
      else
        IO.FS.readBinFile src
    unless ← Os.Shell.createFile Linger.Os.Env.fileMode dst bytes do
      return none
    if lock.isNone then
      return some { path := dst, holder := none, own := false }
    let fd ← Os.Shell.flock Linger.Os.Env.fileMode dst
    if fd < 0 then
      return none
    return some { path := dst, holder := some fd.toUInt64.toUInt32, own := true }

/-- Take back what this migration placed, `placed`, the last first: a record's file goes, and a lock
file's, holding its lock (`Os.Shell.unlinkHeld`), whose copy's descriptor it then closes. -/
private def undo (placed : List Placed) : IO Unit := do
  for p in placed.reverse do
    try
      match p.holder with
      | some fd =>
        try
          Os.Shell.unlinkHeld fd p.path
        finally
          if p.own then
            Os.Shell.close fd
      | none =>
        IO.FS.removeFile p.path
    catch _ =>
      pure ()

/-- What became of a session ID that the plan moves (`moveGroup`). -/
private inductive Outcome where
  /-- It moved, whole; what the old place kept of it, a file or an entry it could not remove, as
  a message says why. -/
  | moved (left : Option String)
  /-- It stays, whole, since the target already holds this of it, as a message names it. -/
  | stays (what : String)
  /-- It stays, whole, since its move failed, for this reason. -/
  | failed (why : String)

/-- Place the files `files` of the session ID `id` from the old place `old` into the target
`target`, holding the target's names lock throughout, so that no sweep of the files no name leads
to finds them there before the session's names (`Shell.Names.sweep`): its lock files first, which
`locks` holds, then its records (`place`, through `link`), and then the entries of the names it
takes there, of the pairs `names`, each one that leads to its ID unless that name is its ID,
through the names directory's own write (`Shell.Names.create`): what the target already holds by
then, a file or a name, and none once all are placed. What it placed, `placed` holds, and the
entries it placed go again where one is held. -/
private def placeAll (old : String) (target : Paths.Dirs) (id : String) (files : List File)
    (names : List (String × String)) (locks : List Lock) (placed : IO.Ref (List Placed))
    (link : String → String → IO Bool) : IO (Option String) := do
  Paths.withDirs target <|
      Shell.Names.withLock do
        for sub in (files.map (·.dir)).eraseDups do
          Paths.ensureDir (if sub.isEmpty then target.state else s!"{target.state}/{sub}")
        for f in files.filter (·.dir == ".locks") ++ files.filter (·.dir != ".locks") do
          let lock := (locks.find? (·.file == f)).map (·.fd)
          match ← place (pathOf old f) (pathOf target.state f) lock link with
          | some p =>
            placed.modify (· ++ [p])
          | none =>
            return some (shownFile f)
        let made ← IO.mkRef ([] : List String)
        try
          for (_, new) in names.filter (·.2 != id) do
            unless ← Shell.Names.create new id do
              for n in ← made.get do
                Shell.Names.remove n
              return some s!"the name '{new}'"
            made.modify (· ++ [new])
          return none
        catch err =>
          for n in ← made.get do
            discard <| (Shell.Names.remove n).toBaseIO
          throw err

/-- **Move the session ID `g` from the old place `old` into the target `target`**, as the plan
says, of what the old place holds, `c`, and of the locks of its ID this process holds, `locks`:
each of its files `files` to the same name in the target, through `link`, and each name it takes
there, of the pairs `names` (`placeAll`); then the old place's entries of its names go, and last
its files. A file or an entry that the target holds by then, or a failure before every one is
placed, keeps the ID in the old place, whole: what it placed goes again (`undo`). -/
private def moveGroup (old : String) (target : Paths.Dirs) (c : Contents) (g : Group)
    (files : List File) (names : List (String × String)) (locks : List Lock)
    (link : String → String → IO Bool) : IO Outcome := do
  let placed ← IO.mkRef ([] : List Placed)
  match ← (placeAll old target g.id files names locks placed link).toBaseIO with
  | .error err =>
    undo (← placed.get)
    return .failed (toString err)
  | .ok (some what) =>
    undo (← placed.get)
    return .stays what
  | .ok none =>
    pure ()
  let mut left : Option String := none
  for (name, _) in names do
    for file in c.entries.filter (Linger.Session.names.entryName · == some name) do
      if let .error err← (IO.FS.removeFile s!"{old}/names/{file}").toBaseIO then
        left := left <|> some s!"names/{file}: {err}"
  for f in files.filter (·.dir != ".locks") do
    if let .error err← (IO.FS.removeFile (pathOf old f)).toBaseIO then
      left := left <|> some s!"{shownFile f}: {err}"
  for l in locks.reverse do
    if let .error err← (Os.Shell.unlinkHeld l.fd l.path).toBaseIO then
      left := left <|> some s!"{shownFile l.file}: {err}"
  for p in ← placed.get do
    if let some fd := p.holder then
      if p.own then
        Os.Shell.close fd
  return .moved left

/-- **The migration, holding the old place's names lock**: take the locks of each session ID the
old place `old` holds a file or an entry of (`take`), read it again, and do what the names
directory plans of its groups (`groupsOf`) and of what the target holds (`targetOf`,
`Linger.Session.names.relocate`), as `look` reads the target: each ID that moves, whole, each of
its files placed through `link` (`moveGroup`), and the lock files and entries of each ID that has
nothing else, which lead nowhere, go; what it tells, in order. Every lock it took it lets go, each
daemon lock before its checkpoint lock, as a daemon lets them go, deleting each file it made that
stays in the old place. -/
private def moveHeld (old : String) (target : Paths.Dirs) (look : String → IO Contents)
    (link : String → String → IO Bool) : IO (List String) := do
  let first ← contents old
  let ids :=
    (first.files.filterMap (·.id) ++
        (first.table.map (·.2)).filter Linger.Session.Names.validKey).eraseDups
  let locks ← IO.mkRef ([] : List Lock)
  try
    for id in ids do
      if let some taken← take old first.files id then
        locks.modify (· ++ taken)
    let now ← contents old
    let groups := groupsOf now ((← locks.get).map (·.id))
    let theirs ← look target.state
    let plan := Linger.Session.names.relocate groups (targetOf theirs)
    let mut told : List String := []
    let mut moved := 0
    for g in groups do
      let mine := (← locks.get).filter (·.id == g.id)
      let shown := Linger.Target.Name.shown (g.names.head?.getD g.id)
      let files := plan.moves.filter g.files.contains
      let names := plan.names.filter (g.names.contains ·.1)
      if g.held then
        told := told ++ [Linger.Session.Migrate.heldTell shown old]
      else
        if !files.isEmpty then
          match ← moveGroup old target now g files names mine link with
          | .moved left =>
            moved := moved + 1
            for (name, new) in names do
              if new != Linger.Target.Name.shown name then
                told :=
                  told ++
                    [Linger.Session.Migrate.renamedTell (Linger.Target.Name.shown name) new
                        target.state]
            if let some what := left then
              told := told ++ [Linger.Session.Migrate.leftTell shown old what]
          | .stays what =>
            told := told ++ [Linger.Session.Migrate.blockedTell shown old target.state what]
          | .failed why =>
            told := told ++ [Linger.Session.Migrate.failedTell shown old why]
        else
          if g.records.isEmpty then
            try
              for name in plan.unnames.filter g.names.contains do
                for file in now.entries.filter (Linger.Session.names.entryName · == some name) do
                  IO.FS.removeFile s!"{old}/names/{file}"
              for l in mine.reverse do
                if plan.removes.contains l.file then
                  Os.Shell.unlinkHeld l.fd l.path
            catch err =>
              told := told ++ [Linger.Session.Migrate.failedTell shown old (toString err)]
          else
            told :=
              told ++
                [Linger.Session.Migrate.blockedTell shown old target.state (blockedWhat g theirs)]
    if moved > 0 then
      told := told ++ [Linger.Session.Migrate.movedTell moved old target.state]
    return told
  finally
    for l in (← locks.get).reverse do
      l.release false

/-- Remove each directory of the old place that is empty: its `.locks`, `logs` and `names`, then
each of `levels` from the old place up, but the first, `/tmp/linger-$UID`, which holds the sockets
where there is no runtime directory, stopping at the first that is not empty, as rmdir(2) removes
only an empty directory. -/
private def removeEmpty (levels : List String) (old : String) : IO Unit := do
  for sub in [".locks", "logs", "names"] do
    discard <| (IO.FS.removeDir s!"{old}/{sub}").toBaseIO
  for dir in (levels.drop 1).reverse do
    if let .error _← (IO.FS.removeDir dir).toBaseIO then
      return

/-- **Move an older linger's sessions** from the old place, the last of `levels`, each directory
below the one before it, into the state directory of `target`, and say what it did not move and
why, and what it moved, in order: each line a command writes to its standard error (`atStart`).
It judges each of `levels`, then the old place's `.locks`, `logs` and `names`, before it reads
anything in it (`Migrate.judge`), and moves nothing where nothing is or one fails the judgment;
where the old place holds anything of a session, it makes its `names` and `.locks` where they are
missing and takes its names lock (`moveHeld`), which another process may hold for as long as a
rename waits for it (`lockWaitMs`); and it removes each directory of it that is empty
(`removeEmpty`). It reads the target through `look`, as `contents` reads it, and links each file
into it through `link`, as `Os.Shell.linkNew` links one, where a check changes what is there once
it is read, or fails each link as one across file systems fails. -/
def run (levels : List String) (target : Paths.Dirs) (look : String → IO Contents := contents)
    (link : String → String → IO Bool := Os.Shell.linkNew) : IO (List String) := do
  let uid ← Os.Shell.getuid
  let some old := levels.getLast? | return []
  for dir in levels do
    match Linger.Session.Migrate.judge uid dir (← entryAt dir) with
    | .read =>
      pure ()
    | .absent =>
      return []
    | .skip why =>
      return [Linger.Session.Migrate.skipTell dir why]
  for sub in [".locks", "logs", "names"] do
    let dir := s!"{old}/{sub}"
    if let .skip why := Linger.Session.Migrate.judge uid dir (← entryAt dir) then
      return [Linger.Session.Migrate.skipTell dir why]
  let first ← contents old
  if first.files.all (·.id.isNone) && first.entries.isEmpty then
    removeEmpty levels old
    return []
  for sub in ["names", ".locks"] do
    discard <| Os.Shell.makeDir Linger.Os.Env.dirMode s!"{old}/{sub}"
  let lock := s!"{old}/names/.lock"
  let deadline := (← Os.Shell.monotonicMs) + Linger.Session.names.lockWaitMs
  let mut fd ← Os.Shell.flock Linger.Os.Env.fileMode lock
  while fd < 0 do
    unless ← Os.Shell.nap deadline 10 do
      break
    fd ← Os.Shell.flock Linger.Os.Env.fileMode lock
  if fd < 0 then
    removeEmpty levels old
    return [Linger.Session.Migrate.busyTell old]
  let held := fd.toUInt64.toUInt32
  let told ←
    try
      moveHeld old target look link
    finally
      try
        Os.Shell.unlinkHeld held lock
      finally
        Os.Shell.close held
  removeEmpty levels old
  return told

/-- **Move an older linger's sessions into this command's state**, as it starts (`run`), where no
caller named its namespace (`Paths.withDirs`) and its state directory is the account's home's,
`<home>/.local/state/linger/<host>`, of the account database's home, an absolute path
(`Paths.entryHome`): from `/tmp/linger-$UID/state/<host>`, where an older linger run with HOME unset
or empty kept it, judging `/tmp/linger-$UID` and its `state` first, and writing to standard error
what it did not move and why, and what it moved. It throws nothing: it tells a failure, and the
command goes on. -/
def atStart : IO Unit := do
  try
    if ← Paths.isNamed then
      return
    let home ← Paths.entryHome
    unless home.startsWith "/" do
      return
    let .ok state ← Paths.stateDir.toBaseIO | return
    let host := Linger.Target.Name.sanitize (← Os.Shell.gethostname)
    unless state == s!"{home}/.local/state/linger/{host}" do
      return
    let sockets ← Paths.socketDir
    let top := s!"/tmp/linger-{← Os.Shell.getuid}"
    for line in ← run [top, s!"{top}/state", s!"{top}/state/{host}"] { sockets, state } do
      IO.eprintln line
  catch err =>
    IO.eprintln s!"linger: not moving an older linger's sessions: {err}"

end Linger.Session.Shell.Migrate
