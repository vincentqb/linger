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

namespace Linger.Session.Shell.Paths

open Linger.Target.Name (sanitize)

structure Dirs where
  sockets : String
  state : String
  deriving Repr, DecidableEq

private initialize named : IO.Ref (Option Dirs) ←
  IO.mkRef none

def readPath (policy : Option (List UInt8) → Linger.Os.Env.PathRead) (name : String) :
    IO Linger.Os.Env.PathRead := do
  return policy
      (Linger.Session.Start.valueOf ((← Os.Shell.environ).toList.map (·.data.toList)) name)

private def valueAs (policy : Option (List UInt8) → Linger.Os.Env.PathRead) (name : String) :
    IO (Option String) := do
  match (← readPath policy name).value name with
  | .ok value =>
    return value
  | .error why =>
    throw (IO.userError why)

def pathVar (name : String) : IO (Option String) := valueAs Linger.Os.Env.pathOf name

def xdgVar (name : String) : IO (Option String) := valueAs Linger.Os.Env.xdgOf name

structure Place where
  base : String
  named : Bool
  chosen : List String
  deriving Repr, DecidableEq

def Place.ofNamed (dir : String) : Place := { base := dir, named := true, chosen := [] }

def Place.path (p : Place) : String := p.chosen.foldl (fun dir name => s!"{dir}/{name}") p.base

def Place.below (p : Place) (name : String) : Place := { p with chosen := p.chosen ++ [name] }

def Place.ofSockets (dir runtime : Option String) (uid : UInt32) : Place :=
  match dir, runtime with
  | some dir, _ => .ofNamed dir
  | none, some runtime => { base := runtime, named := false, chosen := ["linger"] }
  | none, none => { base := "/tmp", named := false, chosen := [s!"linger-{uid}"] }

private def socketPlace : IO Place := do
  let dir ← pathVar "LINGER_DIR"
  let runtime ←
    if dir.isSome then
      pure none
    else
      xdgVar "XDG_RUNTIME_DIR"
  return Place.ofSockets dir runtime (← Os.Shell.getuid)

private initialize entryRef : IO.Ref (Option String) ←
  IO.mkRef none

def entryHome : IO String := do
  if let some home← entryRef.get then
    return home
  let home ← Os.Shell.accountHome
  entryRef.set (some home)
  return home

def home : IO (Option String) := do
  return Linger.Os.Env.homeDir (← pathVar "HOME") (some (← entryHome))

def Place.ofState : Option Linger.Os.Env.StateDir → Except String Place
  | some (.named dir) => .ok (.ofNamed dir)
  | some (.chosen base host) => .ok { base, named := false, chosen := [host] }
  | none => .error Linger.Os.Env.stateRefusal

def socketDir : IO String := do
  if let some d← named.get then
    return d.sockets
  return (← socketPlace).path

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

def stateDir : IO String := do
  if let some d← named.get then
    return d.state
  return (← statePlace).path

def dirs : IO Dirs := do
  return { sockets := ← socketDir, state := ← stateDir }

def withDirs {α : Type} (d : Dirs) (action : IO α) : IO α := do
  let before ← named.get
  named.set (some d)
  try
    action
  finally
    named.set before

def childArgs : IO (List String) := do
  return Session.talk.within ((← named.get).map fun d => (d.sockets, d.state))

private def entryOf (follow : Bool) : Os.Shell.DirFound → Linger.Os.Env.Entry
  | .missing => if follow then .other else .missing
  | .link => .link
  | .other => .other
  | .directory _ owner mode => .directory owner mode

private def makeAbove (path : String) : IO Unit := do
  let mut above := if path.startsWith "/" then "/" else ""
  for name in ((path.splitOn "/").filter (!·.isEmpty)).dropLast do
    above := if above.isEmpty || above == "/" then above ++ name else above ++ "/" ++ name
    unless ← System.FilePath.isDir above do
      unless ← Os.Shell.makeDir Linger.Os.Env.dirMode above do
        unless ← System.FilePath.isDir above do
          throw (IO.userError s!"{above} is not a directory")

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

def ensurePlace (p : Place) : IO Unit := do
  let uid ← Os.Shell.getuid
  if p.named then
    settle uid true p.base
  let mut dir := p.base
  for name in p.chosen do
    dir := s!"{dir}/{name}"
    settle uid false dir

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

def ensureDir (d : String) : IO Unit := do
  ensurePlace (← placeOf d)

def nameRule : String :=
  s!"text of at most {Linger.Target.Name.maxBytes} bytes, not blank, with no control \
    character, bidirectional control or @, not starting with -"

private def checkName (key : String) : IO String := do
  if Linger.Session.Names.validKey key then
    return key
  throw (IO.userError s!"invalid session name (use {nameRule})")

private def swapCase (s : String) : String :=
  s.map fun c => if c.isLower then c.toUpper else if c.isUpper then c.toLower else c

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

structure Listed where private mk ::
  name : String

private def pathIn (dir name suffix : String) (listed : Bool) : IO String := do
  if listed then
    return s!"{dir}/{name}{suffix}"
  let name ← checkName name
  ensureDir dir
  let path := s!"{dir}/{name}{suffix}"
  checkSpelling path
  return path

private def namedPath (dir name suffix : String) : IO String := pathIn dir name suffix false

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

def socketPath (name : String) : IO String := socketIn name .clients false

def keysPath (name : String) : IO String := socketIn name .keys false

def Listed.keysPath (n : Listed) : IO String := socketIn n.name .keys true

def notifyPath (name : String) : IO String := socketIn name .notify false

def Listed.notifyPath (n : Listed) : IO String := socketIn n.name .notify true

def ckptPath (name : String) : IO String := do
  namedPath (← stateDir) name ".ckpt"

def recordPath (name : String) : IO String := do
  namedPath (← stateDir) name ".end"

def finalPath (name : String) : IO String := do
  namedPath (← stateDir) name ".final"

def namePath (id : String) : IO String := do
  namedPath (← stateDir) id ".name"

def lockPath (name : String) : IO String := do
  namedPath (← socketDir) name ".lock"

def stateLockPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/.locks") name ".lock"

def daemonLockPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/.locks") name ".daemon"

def logPath (name : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name ".log"

def startReportPath (name nonce : String) : IO String := do
  namedPath ((← stateDir) ++ "/logs") name s!".start-{nonce}"

def Listed.socketPath (n : Listed) : IO String := socketIn n.name .clients true

def Listed.recordPath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".end" true

def Listed.ckptPath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".ckpt" true

def Listed.namePath (n : Listed) : IO String := do
  pathIn (← stateDir) n.name ".name" true

def Listed.daemonLockPath (n : Listed) : IO String := do
  pathIn ((← stateDir) ++ "/.locks") n.name ".daemon" true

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

private def withLockRetrying {α : Type} (path : String) (retry : IO Bool) (action : IO α)
    (listed : Bool := false) : IO α := do
  let some fd ←
    acquire path retry
        listed | throw (IO.userError s!"session is owned by another process ({path})")
  try
    action
  finally
    Os.Shell.close fd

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

def namesTable : IO Linger.Session.Names.Table := do
  match ← namesRead with
  | .failed why =>
    throw (IO.userError s!"the names directory could not be listed: {why}")
  | read =>
    return Linger.Session.Names.readable Linger.Session.names read

private def entryLeadsTo (id : String) : IO Bool := do
  match
    Linger.Session.Names.wholeOf Linger.Session.names.entryName Linger.Session.names.idOf
      (← namesRead) with
  | .ok table =>
    return table.any (·.2 == id)
  | .error _ =>
    return true

def thereAt (path : String) : IO Bool := do
  return !((← Os.Shell.lookFound path) matches .missing)

private def lockFilesGo (name socket notify checkpoint ending : String) : IO Bool := do
  let only := fun (present : Bool) => if present then [name] else []
  let files : Linger.Session.Records :=
    { sockets := only (← thereAt socket), notifies := only (← thereAt notify),
      checkpoints := only (← thereAt checkpoint), endings := only (← thereAt ending),
      locks := [name] }
  let records ←
    if files.holds name then
      pure files
    else
      pure { files with entries := only (← entryLeadsTo name) }
  return !(Linger.Session.names.release records name).locks.contains name

private def dropDaemonLock (path : String) : IO Unit := do
  try
    IO.FS.removeFile path
  catch _ =>
    pure ()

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

def withLock {α : Type} (path : String) (action : IO α) : IO α :=
  withLockRetrying path (pure false) action

private def release (name : String) : IO Bool := do
  lockFilesGo name (← socketPath name) (← notifyPath name) (← ckptPath name) (← recordPath name)

def withSessionLockRetrying {α : Type} (name : String) (retry : IO Bool) (action : IO α) : IO α :=
  do
  withOwnership (← lockPath name) (stateLockPath name) (daemonLockPath name) retry false
      (release name) fun _ => action

def withSessionLockHeld {α : Type} (name : String) (retry : IO Bool) (action : List UInt32 → IO α) :
    IO α := do
  withOwnership (← lockPath name) (stateLockPath name) (daemonLockPath name) retry false
      (release name) action

def withSessionLock {α : Type} (name : String) (action : IO α) : IO α :=
  withSessionLockRetrying name (pure false) action

private def heldWords : String := "session is owned by another process ("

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

def holderAt (sockPath daemonPath : String) : IO Linger.Session.Claim.Holder := do
  if ← Os.Shell.lockHeld daemonPath then
    return .daemon
  match ← Os.Shell.unixConnect sockPath true with
  | .ok live =>
    Os.Shell.close live
    return .daemon
  | .error failure =>
    return if Linger.Session.process.unreached failure == .absent then .transient else .daemon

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

def takeDaemonLock (name : String) : IO (Option UInt32) := do
  let path ← daemonLockPath name
  let deadline := (← Os.Shell.monotonicMs) + Os.hangMs
  acquire path (Os.Shell.nap deadline 10) false

def heldMove (sockPath daemonPath : String) (deadline : Nat) : IO Linger.Session.Claim.Move := do
  let holder ← holderAt sockPath daemonPath
  return Linger.Session.names.onLock (some holder) ((← Os.Shell.monotonicMs) ≥ deadline)

private def heldRetry (sockPath daemonPath : String) (deadline : Nat) : IO Bool := do
  match ← heldMove sockPath daemonPath deadline with
  | .wait =>
    Os.Shell.nap deadline 10
  | _ =>
    return false

def withSessionLockBy {α : Type} (name : String) (deadline : Nat) (action : IO α) : IO α := do
  withSessionLockRetrying name (heldRetry (← socketPath name) (← daemonLockPath name) deadline)
      action

def Listed.withLock {α : Type} (n : Listed) (action : IO α) : IO α := do
  withLockRetrying (← pathIn (← socketDir) n.name ".lock" true) (pure false) action (listed := true)

def Listed.withLockBy {α : Type} (n : Listed) (deadline : Nat) (action : IO α) : IO α := do
  let path ← pathIn (← socketDir) n.name ".lock" true
  withLockRetrying path (heldRetry (← n.socketPath) (← n.daemonLockPath) deadline) action (listed :=
      true)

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

def Listed.withSessionLock {α : Type} (n : Listed) (action : IO α) : IO α :=
  n.withSessionLockRetrying (pure false) action

def Listed.withSessionLockBy {α : Type} (n : Listed) (deadline : Nat) (action : IO α) : IO α := do
  n.withSessionLockRetrying (heldRetry (← n.socketPath) (← n.daemonLockPath) deadline) action

def Listed.heldBy (n : Listed) (deadline : Nat) : IO Bool := do
  try
    let locks :=
      [← pathIn (← socketDir) n.name ".lock" true,
        ← pathIn ((← stateDir) ++ "/.locks") n.name ".lock" true]
    let retry := heldRetry (← n.socketPath) (← n.daemonLockPath) deadline
    let mut held := true
    while held do
      held ← locks.anyM Os.Shell.lockHeld
      if held then
        unless ← retry do
          break
    return held
  catch _ =>
    return true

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

def listSocketNames : IO (List Listed) := do
  listNames (← socketDir) Linger.Session.socketSuffix

def listCkptNames : IO (List Listed) := do
  listNames (← stateDir) ".ckpt"

def listRecordNames : IO (List Listed) := do
  listNames (← stateDir) ".end"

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
