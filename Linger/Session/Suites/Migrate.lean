module

import Linger.Os.CoreCode.Env
import Linger.Session.CoreCode.Migrate
import Linger.Session.CoreCode.Names
import Linger.Session.WorldCode.Migrate
import Linger.Session.WorldCode.Paths
import Linger.Target.CoreCode.Name
import Verify.Harness

public section

/-! # Linger.Session.Suites.Migrate — an older linger's sessions, moved into this one's state

Each check runs this process's move of an older linger's sessions (`Shell.Migrate.run`) from an
old place of three directories, as `/tmp/linger-$UID`, its `state` and its `<host>` are, in a
scratch directory of its own, into a target state directory there, and looks at both places and at
each line the move tells. The old place's files are as an older linger wrote them: a session's
checkpoint, log and checkpoint lock, named by its ID, and its names entries
(`Names.entryFile`, `Names.entryBytes`). A check that changes the target, or the old place, once the
move read the target does so as the move's look at the target (`Shell.Migrate.run`'s `look`); the
check of a move across file systems fails each link as one across them fails, since the suites'
scratch is one file system, the check of a failed move fails the log's so as it makes the target's
`logs` a file, and the check of what the move holds as it places a file looks at the target's names
lock, each as the move's link (`Shell.Migrate.run`'s `link`). As root, whom no mode stops, the
check of a file the old place keeps fails. -/

namespace Linger.Session.Suites.Migrate

open Verify.Harness
open Linger.Session.Migrate (skipTell heldTell blockedTell renamedTell failedTell leftTell movedTell
  busyTell)

/-- One check's places: the old place's outermost directory, as `/tmp/linger-$UID`, the old place,
its `state/<host>`, and the target, whose state directory nothing made before the move. -/
private structure Places where
  /-- The old place's outermost directory. -/
  top : System.FilePath
  /-- The old place, `state/<host>` below `top`. -/
  old : System.FilePath
  /-- The namespace whose state directory the sessions move to. -/
  target : Linger.Session.Shell.Paths.Dirs

/-- The directories of the old place, outermost first, as the move judges them. -/
private def Places.levels (p : Places) : List String :=
  [p.top.toString, (p.top / "state").toString, p.old.toString]

/-- The target's state directory. -/
private def Places.state (p : Places) : System.FilePath := p.target.state

/-- A directory at `path`, given the mode `mode` whatever the umask. -/
private def dirAt (path : System.FilePath) (mode : UInt32) : IO Unit := do
  IO.FS.createDir path
  Os.Shell.chmod path.toString mode

/-- The places of a check below `root`, the old place's directories each made 0700 down to the
`levels`-th: none, `top`, `top/state` or all three. -/
private def placesIn (root : System.FilePath) (levels : Nat := 3) : IO Places := do
  IO.FS.createDirAll root
  let top := root / "linger-old"
  let old := top / "state" / "host"
  for dir in [top, top / "state", old].take levels do
    dirAt dir 0o700
  let target : Linger.Session.Shell.Paths.Dirs :=
    { sockets := (root / "run").toString,
      state := (root / "home" / ".local" / "state" / "linger" / "host").toString }
  return { top, old, target }

/-- The target's state directory, made 0700 as linger makes one, with the directories above it. -/
private def makeTarget (p : Places) : IO Unit := do
  if let some above := p.state.parent then
    IO.FS.createDirAll above
  unless ← p.state.isDir do
    dirAt p.state 0o700

/-- Write the entry of `name` that leads to `id` in the names directory of the state directory
`state`, as every linger that kept a names directory wrote one. -/
private def entry (state : System.FilePath) (name id : String) : IO Unit := do
  IO.FS.createDirAll (state / "names")
  IO.FS.writeBinFile (state / "names" / Linger.Session.names.entryFile name)
      (ByteArray.mk (Linger.Session.names.entryBytes id).toArray)

/-- Write a session an older linger kept in the state directory `state`: its checkpoint and its
log, which say whose they are, where `records`, its checkpoint lock, and an entry of each of `names`
that leads to its ID, `id`. -/
private def session (state : System.FilePath) (id : String) (names : List String)
    (records : Bool := true) : IO Unit := do
  for dir in ["logs", ".locks"] do
    IO.FS.createDirAll (state / dir)
  if records then
    IO.FS.writeFile (state / s!"{id}.ckpt") s!"checkpoint of {id}"
    IO.FS.writeFile (state / "logs" / s!"{id}.log") s!"log of {id}"
  IO.FS.writeFile (state / ".locks" / s!"{id}.lock") ""
  for name in names do
    entry state name id

/-- The text of the file at `path`, none where none is. -/
private def textAt (path : System.FilePath) : IO (Option String) := do
  if ← path.pathExists then
    return some (← IO.FS.readFile path)
  return none

/-- Whether the state directory `state` holds the records of the session `id`, as `session` wrote
them, and its checkpoint lock. -/
private def holds (state : System.FilePath) (id : String) : IO Bool := do
  return (← textAt (state / s!"{id}.ckpt")) == some s!"checkpoint of {id}" &&
      (← textAt (state / "logs" / s!"{id}.log")) == some s!"log of {id}" &&
      (← (state / ".locks" / s!"{id}.lock").pathExists)

/-- Whether the state directory `state` holds none of the files of the session `id`. -/
private def holdsNone (state : System.FilePath) (id : String) : IO Bool := do
  return !(← (state / s!"{id}.ckpt").pathExists) &&
      !(← (state / "logs" / s!"{id}.log").pathExists) &&
      !(← (state / ".locks" / s!"{id}.lock").pathExists)

/-- The names table of the state directory `state`, as the move reads it. -/
private def tableOf (state : System.FilePath) : IO Linger.Session.Names.Table := do
  return (← Linger.Session.Shell.Migrate.contents state.toString).table

/-- The move of the old place of `p` into its target, through the look `look` at the target and
the link `link` of each file into it. -/
private def migrate (p : Places)
    (look : String → IO Linger.Session.Shell.Migrate.Contents :=
      Linger.Session.Shell.Migrate.contents)
    (link : String → String → IO Bool := Os.Shell.linkNew) : IO (List String) :=
  Linger.Session.Shell.Migrate.run p.levels p.target look link

/-- A look at the target, as the move reads it, after which `change` changes what is there, as
another process might once the move read it. -/
private def thenChange (change : IO Unit) (dir : String) :
    IO Linger.Session.Shell.Migrate.Contents := do
  let read ← Linger.Session.Shell.Migrate.contents dir
  change
  return read

/-- Session IDs, as `Names` draws them: a dot and 16 hexadecimal digits. -/
private def alpha : String := ".00000000000000a1"

private def theirs : String := ".00000000000000b2"

private def gamma : String := ".00000000000000c3"

/-- Where the old place is not there, nothing at its outermost directory, below it or at its
`<host>`, the move tells nothing and makes nothing: neither the old place nor the target. -/
private def absent (root : System.FilePath) : IO Unit := do
  let mut seen : List (Nat × List String × Bool) := []
  for levels in [0, 1, 2] do
    let p ← placesIn (root / toString levels) levels
    let told ← migrate p
    let made :=
      (←
          (if levels == 0 then p.top
              else if levels == 1 then p.top / "state" else p.old).pathExists) ||
        (← p.state.pathExists)
    seen := seen ++ [(levels, told, made)]
  expect (seen.all fun (_, told, made) => told.isEmpty && !made)
      s!"with no old place, the move tells nothing and makes neither it nor the target ({seen})"

/-- A lock file of an ID with no record, as a crash leaves `saved.name.lock`, goes, telling nothing,
and so do the emptied directories of the old place, but its outermost, which holds the sockets
where there is no runtime directory; the target is not made. -/
private def staleLock (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  IO.FS.createDirAll (p.old / ".locks")
  IO.FS.writeFile (p.old / ".locks" / "saved.name.lock") ""
  let told ← migrate p
  expect
      (told.isEmpty && !(← (p.top / "state").pathExists) && (← p.top.isDir) &&
        !(← p.state.pathExists))
      s!"a stale lock of an ID with no record goes, silently, with the emptied old place ({told})"

/-- The entry and the lock file of an ID with nothing else, which lead nowhere, go, telling nothing,
and no entry of its name appears in the target. -/
private def staleEntry (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old gamma ["gamma"] (records := false)
  let told ← migrate p
  expect (told.isEmpty && !(← p.old.pathExists) && !(← p.state.pathExists))
      s!"the entry and the lock of an ID with no record go, silently, and move nowhere ({told})"

/-- Two sessions move whole, each file to its name in the target and the entry of a name with it,
and the old place's entry goes; the move tells that it moved two, from where to where, and removes
the emptied old place, but its outermost directory. -/
private def movesWhole (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  session p.old "beta" []
  let told ← migrate p
  let table ← tableOf p.state
  expect
      (told == [movedTell 2 p.old.toString p.state.toString] && (← holds p.state alpha) &&
        (← holds p.state "beta") &&
        table == [("alpha", alpha)] &&
        !(← (p.top / "state").pathExists) &&
        (← p.top.isDir))
      s!"two sessions move whole with their entries, and the move says so ({told}, {table})"

/-- A session whose name the target already goes by moves under the first free candidate name
(`Names.candidate`), and the move says so; the target's session keeps its name. -/
private def renamed (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  makeTarget p
  session p.state theirs ["alpha"]
  let told ← migrate p
  let table ← tableOf p.state
  let next := Linger.Session.Names.candidate "alpha" 2
  expect
      (told ==
          [renamedTell "alpha" next p.state.toString,
            movedTell 1 p.old.toString p.state.toString] &&
        (← holds p.state alpha) &&
        table.lookup "alpha" == some theirs &&
        table.lookup next == some alpha &&
        !(← p.old.pathExists))
      s!"a session whose name the target has moves as {next}, and the move says so ({told}, \
        {table})"

/-- A session of which the target already holds a file, as a move that a crash ended leaves it,
stays whole in the old place, and the move names the file. -/
private def blockedByFile (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  makeTarget p
  IO.FS.writeFile (p.state / s!"{alpha}.ckpt") "the target's"
  let told ← migrate p
  expect
      (told == [blockedTell "alpha" p.old.toString p.state.toString s!"{alpha}.ckpt"] &&
        (← holds p.old alpha) &&
        (← tableOf p.old) == [("alpha", alpha)] &&
        (← textAt (p.state / s!"{alpha}.ckpt")) == some "the target's")
      s!"a session of which the target holds a file stays whole, and the move names it ({told})"

/-- A session to whose ID a name of the target leads stays whole in the old place, and the move
names that name. -/
private def blockedByEntry (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  makeTarget p
  entry p.state "other" alpha
  let told ← migrate p
  expect
      (told ==
          [blockedTell "alpha" p.old.toString p.state.toString
              "the name 'other', which leads to its ID"] &&
        (← holds p.old alpha) &&
        (← holdsNone p.state alpha))
      s!"a session to whose ID a name of the target leads stays whole, and the move names it \
        ({told})"

/-- A session whose checkpoint lock, or daemon lock, another process holds stays whole in the old
place, and the move says that it moves once that process ends. -/
private def held (root : System.FilePath) : IO Unit := do
  let mut seen : List (String × List String × Bool) := []
  for (suffix, dir) in [(".lock", "lock"), (".daemon", "daemon")] do
    let p ← placesIn (root / dir)
    session p.old alpha ["alpha"]
    let lock := p.old / ".locks" / s!"{alpha}{suffix}"
    let fd ← Os.Shell.flock Linger.Os.Env.fileMode lock.toString
    let told ←
      try
        migrate p
      finally
        if 0 ≤ fd then
          Os.Shell.close fd.toUInt64.toUInt32
    let stayed :=
      0 ≤ fd && told == [heldTell "alpha" p.old.toString] && (← holds p.old alpha) &&
        (← holdsNone p.state alpha)
    seen := seen ++ [(suffix, told, stayed)]
  expect (seen.all (·.2.2))
      s!"a session whose lock another process holds stays whole, and the move says when it moves \
        ({seen})"

/-- While another process holds the old place's names lock for as long as a rename waits for it,
the move reads nothing there, and says that a later command moves its sessions. -/
private def busy (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  let lock := p.old / "names" / ".lock"
  let fd ← Os.Shell.flock Linger.Os.Env.fileMode lock.toString
  let told ←
    try
      migrate p
    finally
      if 0 ≤ fd then
        Os.Shell.close fd.toUInt64.toUInt32
  expect
      (0 ≤ fd && told == [busyTell p.old.toString] && (← holds p.old alpha) &&
        (← tableOf p.old) == [("alpha", alpha)] &&
        !(← p.state.pathExists))
      s!"while another process holds the old place's names lock, the move reads nothing there and \
        says so ({told})"

/-- A file that appears in the target once the move read it keeps the session whole: the move never
replaces it, takes back what it placed, and names the file. -/
private def placedFile (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  let told ←
    migrate p <|
        thenChange do
          makeTarget p
          IO.FS.writeFile (p.state / s!"{alpha}.ckpt") "the target's"
  expect
      (told == [blockedTell "alpha" p.old.toString p.state.toString s!"{alpha}.ckpt"] &&
        (← textAt (p.state / s!"{alpha}.ckpt")) == some "the target's" &&
        !(← (p.state / ".locks" / s!"{alpha}.lock").pathExists) &&
        (← holds p.old alpha) &&
        (← tableOf p.old) == [("alpha", alpha)])
      s!"a file that appears in the target as the move places a session keeps it whole, and the \
        move takes back what it placed ({told})"

/-- An entry that appears in the target once the move read it keeps the session whole: the move
takes back each file it placed, and names the entry's name. -/
private def placedEntry (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  let told ←
    migrate p <|
        thenChange do
          makeTarget p
          entry p.state "alpha" theirs
  expect
      (told == [blockedTell "alpha" p.old.toString p.state.toString "the name 'alpha'"] &&
        (← holdsNone p.state alpha) &&
        (← tableOf p.state) == [("alpha", theirs)] &&
        (← holds p.old alpha) &&
        (← tableOf p.old) == [("alpha", alpha)])
      s!"an entry that appears in the target as the move names a session keeps it whole, and the \
        move takes back what it placed ({told})"

/-- A session moves whole even where the old place keeps a file of it the move cannot remove, here
a log in a directory its owner may not write in once the move read the target: the move says what
the old place keeps, and that it moved it. As root, whom no mode stops, it keeps none, and this
fails. -/
private def keptFile (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  let logs := p.old / "logs"
  let told ←
    try
      migrate p (thenChange (Os.Shell.chmod logs.toString 0o500))
    finally
      Os.Shell.chmod logs.toString 0o700
  let kept := leftTell "alpha" p.old.toString s!"logs/{alpha}.log: "
  expect
      (told.length == 2 && (told.head?.any (·.startsWith kept)) &&
        told.getLast? == some (movedTell 1 p.old.toString p.state.toString) &&
        (← holds p.state alpha) &&
        (← tableOf p.state) == [("alpha", alpha)] &&
        (← (p.old / "logs" / s!"{alpha}.log").pathExists))
      s!"a session moves whole where the old place keeps a file of it, and the move names the file \
        ({told})"

/-- A session whose move fails stays whole in the old place, and the move says why: here since the
target's `logs` is a file before the move places any file, and since it becomes one as the move
copies the session's log there, as across file systems, once the move placed the session's lock,
which it takes back, so that the target keeps none of the session's files. -/
private def failed (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  makeTarget p
  IO.FS.writeFile (p.state / "logs") "not a directory"
  let told ← migrate p
  let said := failedTell "alpha" p.old.toString ""
  let q ← placesIn (root / "placed")
  session q.old alpha ["alpha"]
  let logs := q.state / "logs"
  let tried ← IO.mkRef ([] : List String)
  let replace : String → String → IO Bool := fun src dst => do
    unless dst.endsWith ".log" do
      return ← Os.Shell.linkNew src dst
    tried.modify (· ++ [dst])
    IO.FS.removeDirAll logs
    IO.FS.writeFile logs "not a directory"
    throw (IO.Error.unsupportedOperation 0 "link: Invalid cross-device link")
  let undone ← migrate q (link := replace)
  let copies ← tried.get
  expect
      (told.length == 1 && told.all (fun line => line.startsWith said && has line "logs") &&
        (← holds p.old alpha) &&
        (← tableOf p.old) == [("alpha", alpha)] &&
        !(← (p.state / s!"{alpha}.ckpt").pathExists) &&
        undone.length == 1 &&
        undone.all (·.startsWith (failedTell "alpha" q.old.toString "")) &&
        copies.length == 1 &&
        copies.all (·.endsWith s!"/logs/{alpha}.log") &&
        (← holds q.old alpha) &&
        (← tableOf q.old) == [("alpha", alpha)] &&
        (← holdsNone q.state alpha))
      s!"a session whose move fails stays whole, the move takes back what it placed, and it says \
        why ({told}, then {undone}, copies tried {copies})"

/-- A session's name that holds a bidirectional control moves cleaned, each such control as `_`
(`Names.candidate`), with no line of a name the target goes by. -/
private def cleaned (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  let name := String.ofList ['b', 'i', Char.ofNat 0x202E, 'd', 'i']
  session p.old alpha [name]
  let told ← migrate p
  let table ← tableOf p.state
  expect
      (told == [movedTell 1 p.old.toString p.state.toString] && (← holds p.state alpha) &&
        table == [(Linger.Session.Names.candidate name 1, alpha)] &&
        Linger.Session.Names.candidate name 1 == "bi_di")
      s!"a name with a bidirectional control moves cleaned ({told}, {table})"

/-- Where each link fails as one across file systems does, as from `/tmp` into a home on another
file system, which Lean's runtime reads as an unsupported operation, the move copies each file of a
session whole and durably into the target and links the copy into place (`Os.Shell.createFile`):
the session moves whole through copies alone, its lock file free once it moved and no temporary
copy left, and the move says so. -/
private def copied (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  let tried ← IO.mkRef ([] : List String)
  let across := fun (_ dst : String) => do
    tried.modify (· ++ [dst])
    throw (IO.Error.unsupportedOperation 0 "link: Invalid cross-device link")
  let told ← migrate p (link := across)
  let lock := p.state / ".locks" / s!"{alpha}.lock"
  let linked ← tried.get
  let copies :=
    [lock, p.state / s!"{alpha}.ckpt", p.state / "logs" / s!"{alpha}.log"].map (·.toString)
  let whole ← holds p.state alpha
  let fd ← Os.Shell.flock Linger.Os.Env.fileMode lock.toString
  if 0 ≤ fd then
    Os.Shell.close fd.toUInt64.toUInt32
  let left :=
    ((← Linger.Session.Shell.Migrate.contents p.state.toString).files.map (·.name)).filter
      (·.endsWith ".new")
  expect
      (told == [movedTell 1 p.old.toString p.state.toString] && whole &&
        copies.all linked.contains &&
        (← tableOf p.state) == [("alpha", alpha)] &&
        0 ≤ fd &&
        left.isEmpty &&
        !(← (p.top / "state").pathExists) &&
        (← p.top.isDir))
      s!"where each link fails as across file systems, a session moves whole through copies, and \
        the move says so ({told}, whole {whole}, links tried {linked}, temporary copies {left})"

/-- The move places each file of a session in the target holding the target's names lock, as it
places the session's entries there, so that nothing that holds that lock, as a listing's sweep of
the files no name leads to does, finds a session's files there before its names. -/
private def placesLocked (root : System.FilePath) : IO Unit := do
  let p ← placesIn root
  session p.old alpha ["alpha"]
  let unlocked ← IO.mkRef ([] : List String)
  let linked ← IO.mkRef ([] : List String)
  let watched := fun (src dst : String) => do
    unless ← Os.Shell.lockHeld (p.state / "names" / ".lock").toString do
      unlocked.modify (· ++ [dst])
    linked.modify (· ++ [dst])
    Os.Shell.linkNew src dst
  let told ← migrate p (link := watched)
  expect
      (told == [movedTell 1 p.old.toString p.state.toString] && (← holds p.state alpha) &&
        !(← linked.get).isEmpty &&
        (← unlocked.get).isEmpty)
      s!"the move places every file of a session holding the target's names lock ({told}, \
        placed without it {← unlocked.get})"

/-- What the move tells of a directory of the old place, `dir`, that is `entry`, as it judges one
(`Migrate.judge`). -/
private def skipped (dir : String) (entry : Linger.Os.Env.Entry) : IO String := do
  match Linger.Session.Migrate.judge (← Os.Shell.getuid) dir entry with
  | .skip why =>
    return skipTell dir why
  | _ =>
    return ""

/-- A directory of the old place that is not a directory of the user's own that no one else may
write in, a link, a file, one its group may write in, one its owner may not write in, a link at its
`.locks` and `/`, which root owns, the move does not read: it says why, and moves nothing and makes
nothing there. As root, who owns `/`, the last has no directory of another user's to judge, so
there it judges nothing and fails. -/
private def skips (root : System.FilePath) : IO Unit := do
  let uid ← Os.Shell.getuid
  let mut seen : List (String × List String × String × Bool) := []
  for (label, plant) in
    [("link", fun (p : Places) => do
        IO.FS.createDirAll (root / "elsewhere")
        IO.FS.removeDirAll p.top
        let made ←
          IO.Process.output
              { cmd := "ln", args := #["-s", (root / "elsewhere").toString, p.top.toString] }
        unless made.exitCode == 0 do
          throw (IO.userError s!"ln -s: {made.stderr}")
        skipped p.top.toString .link),
      ("file", fun p => do
        IO.FS.removeDirAll (p.top / "state")
        IO.FS.writeFile (p.top / "state") "a file"
        skipped (p.top / "state").toString .other),
      ("group", fun p => do
        Os.Shell.chmod p.old.toString 0o770
        skipped p.old.toString (.directory uid 0o770)),
      ("unwritable", fun p => do
        Os.Shell.chmod p.old.toString 0o500
        skipped p.old.toString (.directory uid 0o500)),
      ("locks", fun p => do
        IO.FS.removeDirAll (p.old / ".locks")
        IO.FS.createDirAll (root / "locks elsewhere")
        let made ←
          IO.Process.output
              { cmd := "ln",
                args := #["-s", (root / "locks elsewhere").toString, (p.old / ".locks").toString] }
        unless made.exitCode == 0 do
          throw (IO.userError s!"ln -s: {made.stderr}")
        skipped (p.old / ".locks").toString .link)] do
    let p ← placesIn (root / label)
    if label != "link" && label != "file" then
      session p.old alpha ["alpha"]
    let expected ← plant p
    let told ←
      try
        migrate p
      finally
        if label == "group" || label == "unwritable" then
          Os.Shell.chmod p.old.toString 0o700
    let untouched :=
      !(← p.state.pathExists) &&
        (label == "link" || label == "file" ||
          (← textAt (p.old / s!"{alpha}.ckpt")) == some s!"checkpoint of {alpha}" &&
            (← textAt (p.old / "logs" / s!"{alpha}.log")) == some s!"log of {alpha}")
    seen := seen ++ [(label, told, expected, untouched)]
  let rootTold ←
    if uid == 0 then
      pure ["(not run as root)"]
    else
      Linger.Session.Shell.Migrate.run ["/"]
          { sockets := (root / "run").toString, state := (root / "target").toString }
  let rootSaid :=
    skipTell "/" s!"it is {(Linger.Os.Env.Refusal.owner 0).words}, who may have planted it"
  expect
      (seen.all
          (fun (_, told, expected, untouched) =>
            !expected.isEmpty && told == [expected] && untouched) &&
        rootTold == [rootSaid] &&
        !(← (root / "target").pathExists) &&
        (← (root / "elsewhere").readDir).isEmpty &&
        (← (root / "locks elsewhere").readDir).isEmpty)
      s!"the move reads no directory of the old place that is not the user's own alone to write \
        in, and says why ({seen}, {rootTold})"

/-- The checks of the move of an older linger's sessions, each in a scratch directory of its own. -/
def run : IO Unit := do
  for (name, check) in
    [("absent", absent), ("stale lock", staleLock), ("stale entry", staleEntry),
      ("moves whole", movesWhole), ("renamed", renamed), ("blocked by file", blockedByFile),
      ("blocked by entry", blockedByEntry), ("held", held), ("busy", busy),
      ("placed file", placedFile), ("placed entry", placedEntry), ("kept file", keptFile),
      ("failed", failed), ("cleaned", cleaned), ("copied", copied), ("places locked", placesLocked),
      ("skips", skips)] do
    IO.FS.withTempDir fun root => do
        try
          check (← IO.FS.realPath root)
        catch err =>
          expect false s!"the move's check {name} threw: {err}"

end Linger.Session.Suites.Migrate
