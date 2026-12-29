module

public import Linger.Session.CoreSpec.Frozen
public import Linger.Session.CoreSpec.Values
public import Linger.Target.CoreSpec
public import Os.CoreSpec

public section

namespace Linger.Session.Claim

structure Lease where
  socket : Nat
  checkpoint : Nat
  deriving DecidableEq

@[expose]
def Lease.Uses (lease : Lease) (resource : Nat) : Prop :=
  resource = lease.socket ∨ resource = lease.checkpoint

structure State where
  locks : Nat → Option Nat
  active : Nat → Option Lease

@[expose]
def initial : State := ⟨fun _ => none, fun _ => none⟩

@[expose]
def put {α : Type} (map : Nat → α) (key : Nat) (value : α) : Nat → α := fun index =>
  if index = key then value else map index

@[expose]
def entersOf (socket checkpoint : Bool) : Bool := socket && checkpoint

inductive Step (grant : State → Nat → Nat → Bool) (enters : Bool → Bool → Bool) :
    State → State → Prop where
  |
  acquire (s : State) (actor resource : Nat) (granted : grant s actor resource = true) :
    Step grant enters s { s with locks := put s.locks resource (some actor) }
  |
  enter (s : State) (actor : Nat) (lease : Lease) (idle : s.active actor = none)
    (decided :
      enters (s.locks lease.socket == some actor) (s.locks lease.checkpoint == some actor) = true) :
    Step grant enters s { s with active := put s.active actor (some lease) }
  |
  leave (s : State) (actor : Nat) : Step grant enters s { s with active := put s.active actor none }
  |
  release (s : State) (actor resource : Nat) (owned : s.locks resource = some actor)
    (idle : s.active actor = none) :
    Step grant enters s { s with locks := put s.locks resource none }
  | unchanged (s : State) : Step grant enters s s

inductive Reachable (grant : State → Nat → Nat → Bool) (enters : Bool → Bool → Bool) :
    State → Prop where
  | initial : Reachable grant enters initial
  |
  next {before after} (reached : Reachable grant enters before)
    (step : Step grant enters before after) : Reachable grant enters after

inductive Holder where
  | daemon
  | transient
  deriving DecidableEq, Repr

inductive Move where
  | proceed
  | wait
  | live
  deriving DecidableEq, Repr

@[expose]
def moveOf : Option Holder → Bool → Move
  | none, _ => .proceed
  | some .daemon, _ => .live
  | some .transient, false => .wait
  | some .transient, true => .live

end Linger.Session.Claim

namespace Linger.Session.Names

abbrev Table : Type := List (String × String)

@[expose]
def hexDigit (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

@[expose]
def Fresh (id : String) : Prop :=
  ∃ digits : List Char, id.toList = '.' :: digits ∧ digits ≠ [] ∧ ∀ c ∈ digits, hexDigit c = true

@[expose]
def isFresh (id : String) : Bool :=
  match id.toList with
  | '.' :: digits => !digits.isEmpty && digits.all hexDigit
  | _ => false

@[expose]
def validKey (key : String) : Bool := decide (Target.Name.Valid key) || isFresh key

@[expose]
def trimmed (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

@[expose]
def idOf (bytes : List UInt8) : Option String :=
  (String.fromUTF8? (ByteArray.mk bytes.toArray)).bind fun text =>
    if validKey text then some text
    else
      let bare := String.ofList (trimmed text.toList)
      if validKey bare then some bare else none

@[expose]
def Wf (t : Table) : Prop := (t.map (·.1)).Nodup ∧ (t.map (·.2)).Nodup

inductive Op where
  | create
  | move
  deriving DecidableEq, Repr

inductive Call where
  | link
  | renameNew
  | replace
  deriving DecidableEq, Repr

@[expose]
def Call.run
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)) :
    Call → (String → Option Nat) → String → String → Option (String → Option Nat)
  | .link, names, src, dst => placed false names src dst
  | .renameNew, names, src, dst => placed true names src dst
  | .replace, names, src, dst =>
    some fun p => if p = dst then names src else if p = src then none else names p

structure File where
  dir : String
  name : String
  deriving DecidableEq, Repr

@[expose]
def dropRev (suffix : String) (r : List Char) : Option (List Char) :=
  if suffix.toList.reverse.isPrefixOf r then some (r.drop suffix.length) else none

@[expose]
def dropDigitsRev (r : List Char) : Option (List Char) :=
  let rest := r.dropWhile Char.isDigit
  if rest.length < r.length then some rest else none

@[expose]
def dropNonceRev (r : List Char) : Option (List Char) :=
  (dropDigitsRev r).bind fun r => (dropRev "-" r).bind dropDigitsRev

@[expose]
def ownersRev (r : List Char) : List (List Char) :=
  r ::
    [dropRev ".tmp" r, dropRev ".ticket" r, dropRev ".wait" r,
          ((dropRev ".new" r).bind dropNonceRev).bind (dropRev ".")].filterMap
      id

@[expose]
def File.id (f : File) : Option String :=
  let r := f.name.toList.reverse
  let found : List (List Char) :=
    if f.dir.isEmpty then
      (ownersRev r).flatMap fun o => [".ckpt", ".end", ".final", ".name"].filterMap (dropRev · o)
    else
      if f.dir == "logs" then
        (dropRev ".log" r).toList ++
          (ownersRev r).filterMap fun o => (dropNonceRev o).bind (dropRev ".start-")
      else if f.dir == ".locks" then [".lock", ".daemon"].filterMap (dropRev · r) else []
  ((found.map fun r => String.ofList r.reverse).filter validKey).foldl
    (fun best id => if best.all (·.length < id.length) then some id else best) none

@[expose]
def NameRecord.version : Nat := 1

@[expose]
def NameRecord.formats : List Nat := List.range' 1 NameRecord.version

@[expose]
def NameRecord.header (v : Nat) : List UInt8 := [0x4C, 0x4E, 0x47, 0x4E, UInt8.ofNat v]

@[expose]
def NameRecord.headed (v : Nat) (bytes : List UInt8) : Bool :=
  bytes.take (NameRecord.header v).length == NameRecord.header v

@[expose]
def NameRecord.decode (bytes : List UInt8) : Option String :=
  if NameRecord.headed 1 bytes then
    (String.fromUTF8? (ByteArray.mk (bytes.drop (NameRecord.header 1).length).toArray)).filter
      fun name => decide (Target.Name.Accepted name)
  else none

@[expose]
def NameRecord.newer (bytes : List UInt8) : Option Nat :=
  ((bytes.drop 4).head?.map (·.toNat)).filter fun v =>
    decide (NameRecord.version < v) && NameRecord.headed v bytes

structure NameRecord.Reference where
  format : Nat
  bytes : List UInt8
  name : String

@[expose]
def NameRecord.references : List NameRecord.Reference :=
  [{ format := 1, bytes := Frozen.nameRecord1, name := "r ✓" }]

inductive Carried where
  | absent
  | name (name : String)
  | newer (format : Nat)
  | undecodable
  | failed
  deriving DecidableEq, Repr

@[expose]
def Carried.of : Os.Found (List UInt8) → Carried
  | .missing => .absent
  | .found bytes =>
    match NameRecord.decode bytes with
    | some carried => .name carried
    | none => ((NameRecord.newer bytes).map .newer).getD .undecodable
  | .failed _ => .failed

@[expose]
def Carried.unreadable : Carried → Bool
  | .newer _ => true
  | .failed => true
  | _ => false

@[expose]
def Carried.named : Carried → Bool
  | .name _ => true
  | _ => false

@[expose]
def keeps (carried : Carried) (id : String) : Bool :=
  match carried with
  | .absent => true
  | .name name => name == id
  | _ => false

abbrev Contents : Type := List (File × Os.Found (List UInt8))

@[expose]
def carriedIn (files : List File) (contents : Contents) (id : String) : Carried :=
  if files.contains ⟨"", id ++ ".name"⟩ then
    ((contents.lookup ⟨"", id ++ ".name"⟩).map Carried.of).getD .failed
  else .absent

@[expose]
def idsIn (files : List File) : List String := (files.filterMap File.id).eraseDups

@[expose]
def dismissedOnly (files : List File) (contents : Contents) (id : String) : Bool :=
  !files.contains ⟨"", id ++ ".ckpt"⟩ && files.contains ⟨"", id ++ ".end"⟩ &&
    match contents.lookup ⟨"", id ++ ".end"⟩ with
    | some (.found bytes) => Record.decode bytes == some .dismissed
    | _ => false

@[expose]
def named (t : Table) (id : String) : Bool :=
  t.any (·.2 == id) || (decide (Target.Name.Valid id) && !t.any (·.1 == id))

@[expose]
def linked (t : Table) (carried : String → Carried) (id : String) : Bool :=
  t.any (·.2 == id) ||
    (decide (Target.Name.Valid id) && keeps (carried id) id && !t.any (·.1 == id))

@[expose]
def orphan (t : Table) (carried : String → Carried) (replaced : List String) (id : String) : Bool :=
  !replaced.contains id && !linked t carried id

@[expose]
def there (held : List String) (files : List File) (id : String) : Bool :=
  held.contains id || files.contains ⟨"", id ++ ".ckpt"⟩ || files.contains ⟨"", id ++ ".end"⟩

@[expose]
def keptWhole (files : List File) (contents : Contents) (id : String) : Bool :=
  (carriedIn files contents id).unreadable ||
    (there [] files id && !dismissedOnly files contents id)

@[expose]
def swept (t : Table) (held replaced : List String) (files : List File) (contents : Contents) :
    List File :=
  files.filter fun f =>
    (File.id f).any fun id =>
      !held.contains id && (replaced.contains id || !linked t (carriedIn files contents) id) &&
        !(orphan t (carriedIn files contents) replaced id && keptWhole files contents id)

@[expose]
def pruned (t : Table) (held : List String) (files : List File) : Table :=
  t.filter fun e => there held files e.2

@[expose]
def insertId (id : String) : List String → List String
  | [] => [id]
  | first :: rest => if id < first then id :: first :: rest else first :: insertId id rest

@[expose]
def sortIds (ids : List String) : List String := ids.foldr insertId []

@[expose]
def orphaned (t : Table) (replaced : List String) (files : List File) (contents : Contents) :
    List String :=
  sortIds
    ((idsIn files).filter fun id =>
      orphan t (carriedIn files contents) replaced id && (carriedIn files contents id).unreadable)

@[expose]
def relinkOrder (files : List File) (contents : Contents) (ids : List String) : List String :=
  sortIds (ids.filter fun id => (carriedIn files contents id).named) ++
    sortIds
      (ids.filter fun id =>
        !(carriedIn files contents id).named && decide (Target.Name.Valid id)) ++
    sortIds
      (ids.filter fun id => !(carriedIn files contents id).named && !decide (Target.Name.Valid id))

@[expose]
def relinkable (t : Table) (replaced : List String) (files : List File) (contents : Contents) :
    List String :=
  relinkOrder files contents
    ((idsIn files).filter fun id =>
      orphan t (carriedIn files contents) replaced id &&
        !(carriedIn files contents id).unreadable &&
        keptWhole files contents id)

@[expose]
def relinkBase (carried : Carried) (id : String) : String :=
  match carried with
  | .name name => name
  | _ =>
    if decide (Target.Name.Valid id) then id
    else String.ofList ((id.toList.drop 1).take Target.Name.maxLen)

end Linger.Session.Names

namespace Linger.Session.Names.Rename

inductive Refusal where
  | invalid
  | missing
  | taken
  | older
  deriving DecidableEq, Repr

inductive Plan where
  | refuse (why : Refusal)
  | move
  deriving DecidableEq, Repr

@[expose]
def planOf (valid oldHeld older newHeld : Bool) : Plan :=
  if !valid then .refuse .invalid
  else
    if !oldHeld then .refuse .missing
    else if newHeld then .refuse .taken else if older then .refuse .older else .move

inductive Step where
  | forget
  | unname
  | place
  | sweep
  deriving DecidableEq, Repr

@[expose]
def Step.run (old new id gone : String) (state : Table × List File) : Step → Table × List File
  | .forget => (state.1, state.2.filter (· != ({ dir := "", name := gone ++ ".end" } : File)))
  | .unname => (state.1.filter (·.1 != new), state.2)
  | .place => ((new, id) :: state.1.filter (·.1 != old), state.2)
  | .sweep => (state.1, state.2.filter fun f => File.id f != some gone)

@[expose]
def runAll (old new id gone : String) (steps : List Step) (state : Table × List File) :
    Table × List File := steps.foldl (Step.run old new id gone) state

end Linger.Session.Names.Rename

namespace Linger.Session.Names

@[expose]
def taken (ids : List String) (carried : String → Carried) (t : Table) (name : String) : Bool :=
  (t.lookup name).isSome ||
    (decide (Target.Name.Valid name) && !t.any (·.2 == name) && ids.contains name &&
      (keeps (carried name) name || (carried name).unreadable))

@[expose]
def relinkCandidate (base : String) (k : Nat) : String :=
  if k < 2 then base
  else
    (if decide (Target.Name.Valid base) then
        String.ofList (base.toList.take (Target.Name.maxLen - 1 - (toString k).length))
      else
        String.ofList
          (Terminal.Vt.Ref.glyphsWithin Char.utf8Size
            (Target.Name.maxBytes - 1 - (toString k).length) base.toList)) ++
      "-" ++
      toString k

@[expose]
def relinkLast (id : String) : String :=
  if decide (Target.Name.Valid id) then id else String.ofList (id.toList.take Target.Name.maxBytes)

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

@[expose]
def relinked (t : Table) (replaced : List String) (files : List File) (contents : Contents) :
    Table :=
  relinkFrom (idsIn files) (carriedIn files contents) t [] (relinkable t replaced files contents)

@[expose]
def leastName (names : List String) : Option String :=
  names.foldl (fun best name => some ((best.filter fun b => decide (b < name)).getD name)) none

@[expose]
def restored (t : Table) (replaced : List String) (files : List File) (contents : Contents) :
    List (String × String) :=
  (sortIds (idsIn files)).filterMap fun id =>
    (leastName
          ((t ++ relinked t replaced files contents).filterMap fun e =>
            if e.2 == id then some e.1 else none)).bind
      fun name =>
      if carriedIn files contents id != .name name && !(carriedIn files contents id).unreadable then
        some (id, name)
      else none

@[expose]
def lockWaitMs : Nat := Os.hangMs

abbrev Read : Type := Os.Found (List (String × Os.Found (List UInt8)))

abbrev Listing : Type := List (String × Os.Found (List String))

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

@[expose]
def wholeOf (entryName : String → Option String) (idOf : List UInt8 → Option String) :
    Read → Except String Table
  | .missing => .ok []
  | .found files => (files.mapM (entryOf entryName idOf)).map (·.filterMap id)
  | .failed why => .error s!"the names directory could not be listed: {why}"

@[expose]
def filesOf : Listing → Except String (List File)
  | [] => .ok []
  | (dir, found) :: rest =>
    match found with
    | .missing => filesOf rest
    | .found names =>
      (filesOf rest).map fun files =>
        names.map (fun name => ({ dir := dir, name := name } : File)) ++ files
    | .failed why => .error s!"a listing of the state directory failed: {why}"

inductive Unread where
  | empty (file : String)
  | failed (file why : String)
  | unlisted (why : String)
  | recordNewer (id : String) (format : Nat)
  | recordUndecodable (id : String)
  | recordFailed (id why : String)
  deriving Repr, DecidableEq

inductive Lookup where
  | leads (id : Option String)
  | unread (why : Unread)
  deriving Repr, DecidableEq

structure Reads where
  read : Read
  listing : Listing
  contents : Contents

inductive Write where
  | relink (name id : String)
  | record (id name : String)
  | remove (id : String)
  deriving DecidableEq, Repr

@[expose]
def sweepMs : Nat := lockWaitMs / 2

@[expose]
def writeWithin (budget since now : Nat) : List Write → Option (Write × List Write)
  | [] => none
  | w :: rest => if now < since + budget then some (w, rest) else none

@[expose]
def writeNext (since now : Nat) (left : List Write) : Option (Write × List Write) :=
  writeWithin sweepMs since now left

inductive Outcome where
  | made
  | yielded
  | failed (why : String)
  deriving DecidableEq, Repr

structure Told where
  orphans : List String
  relinked : Table
  failed : List (Write × String)
  left : List Write
  deriving DecidableEq, Repr

structure Directory where
  resolve : Table → String → Option String
  nameOf : Table → String → Option String
  claim : Table → String → String → Table
  rename : Table → String → String → String → Table
  renamePlan : Bool → Bool → Bool → Bool → Rename.Plan
  call : Op → Call
  entryFile : String → String
  entryName : String → Option String
  entryBytes : String → List UInt8
  idOf : List UInt8 → Option String
  recordBytes : String → List UInt8
  enters : Bool → Bool → Bool
  release : Records → String → Records
  onLock : Option Claim.Holder → Bool → Claim.Move
  lockWaitMs : Nat
  sweep : Read → List String → List String → Listing → Contents → List File
  orphans : Read → List String → Listing → Contents → List String
  relinks : Read → List String → Listing → Contents → Table
  records : Read → List String → Listing → Contents → List (String × String)
  writes : Reads → Option Reads → List Write
  nextWrite : Nat → Nat → List Write → Option (Write × List Write)
  told : Reads → Option Reads → List Outcome → Told
  replaces : List Rename.Step
  prune : Read → List String → Listing → Table
  recordCall : Call
  flushes : Os.Place.Flushes
  lookup : Read → Os.Found (List UInt8) → String → Lookup
  shows : Table → Os.Found (List UInt8) → String → Option String
  unread : Read → List (String × Unread)

@[expose]
def readOf (N : Directory) (files : List (String × List UInt8)) : Table :=
  files.filterMap fun file => (N.entryName file.1).bind fun name => (N.idOf file.2).map (name, ·)

@[expose]
def readable (N : Directory) : Read → Table
  | .found files =>
    readOf N
      (files.filterMap fun file =>
        match file.2 with
        | .found bytes => some (file.1, bytes)
        | _ => none)
  | _ => []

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

@[expose]
def shownOf (N : Directory) (t : Table) (record : Os.Found (List UInt8)) (id : String) :
    Option String :=
  (N.nameOf t id).filter fun _ => t.any (·.2 == id) || keeps (Carried.of record) id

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

@[expose]
def writesOf (N : Directory) (reads : Reads) : List Write :=
  (N.relinks reads.read [] reads.listing reads.contents).map (fun e => Write.relink e.1 e.2) ++
    (N.records reads.read [] reads.listing reads.contents).map (fun r => Write.record r.1 r.2) ++
    (sortIds
          ((N.sweep reads.read [] [] reads.listing reads.contents).filterMap File.id).eraseDups).map
      Write.remove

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

@[expose]
def Listing.Same (a b : Listing) : Prop :=
  match (filesOf a).toOption, (filesOf b).toOption with
  | some fa, some fb => fa.Perm fb
  | none, none => True
  | _, _ => False

@[expose]
def Read.placed (file : String) (bytes : List UInt8) : Read → Read
  | .missing => .found [(file, .found bytes)]
  | .found files => .found (files ++ [(file, .found bytes)])
  | .failed why => .failed why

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

@[expose]
def Listing.removed (id : String) (listing : Listing) : Listing :=
  listing.map fun d =>
    (d.1,
      match d.2 with
      | .found names =>
        .found (names.filter fun name => File.id { dir := d.1, name := name } != some id)
      | found => found)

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

@[expose]
def Reads.after (N : Directory) (reads : Reads) (writes : List Write) : Reads :=
  writes.foldl (Reads.wrote N) reads

structure Reference where
  files : List (String × List UInt8)
  table : Table

@[expose]
def references : List Reference :=
  [{ files := Frozen.names439,
     table := [("p439", ".b6e7f287e8cb47b0"), ("q439", "p439"), ("r 439 ✓", ".1ad258f6a13c0176")] },
    { files := Frozen.names439Dash, table := [("-s439", ".6e4b85ddb17dbf0c"), ("t439", "-s439")] }]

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
    (∀ reads listing,
      Listing.Same reads.listing listing → writesOf N { reads with listing } = writesOf N reads) ∧
    ∀ reads, writesOf N (Reads.after N reads (writesOf N reads)) = []

@[expose]
def EntriesRecorded (N : Directory) : Prop :=
  ∀ read held listing,
    N.prune read held listing =
      ((wholeOf N.entryName N.idOf read).toOption.bind fun t =>
            (filesOf listing).toOption.map fun files => t.removeAll (pruned t held files)).getD
        []

@[expose]
def EntriesDurable (N : Directory)
    (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray) :
    Prop := N.recordCall = .replace ∧ ∀ old new, afterCrash N.flushes old new = new

@[expose]
def listingOf (listed : List String → Os.Found (List String)) (held : List (String × List String)) :
    Listing := held.map fun d => (d.1, listed d.2)

@[expose]
def readOfListing (listed : List String → Os.Found (List String)) (held : List String)
    (bytes : String → Os.Found (List UInt8)) : Read :=
  match listed held with
  | .missing => .missing
  | .found names => .found (names.map fun name => (name, bytes name))
  | .failed why => .failed why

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
            File.id f ≠ some id) ∧
          ∀ e ∈ N.prune (readOfListing listed names bytes) live (listingOf listed held), e.2 ≠ id) ∧
    ∀ (held : List (String × List String)) (names : List String)
      (bytes : String → Os.Found (List UInt8)) (live : List String) (contents : Contents)
      (file name : String) (b : List UInt8) (id : String),
      file ∈ names →
        N.entryName file = some name →
        bytes file = .found b →
        N.idOf b = some id →
        (∀ f ∈ N.sweep (readOfListing listed names bytes) live [] (listingOf listed held) contents,
            File.id f ≠ some id) ∧
          ∀ e ∈ N.relinks (readOfListing listed names bytes) [] (listingOf listed held) contents,
            e.2 ≠ id

@[expose]
def ReplacedGone (N : Directory) : Prop :=
  (∀ (old new id gone : String) (t : Table) (files left : List File) (contents : Contents)
      (k : Nat),
      linked t (carriedIn files contents) gone = true →
        ({ dir := "", name := gone ++ ".ckpt" } : File) ∉ files →
        left ⊆ (Rename.runAll old new id gone (N.replaces.take k) (t, files)).2 →
        (relinked (Rename.runAll old new id gone (N.replaces.take k) (t, files)).1 [] left
              contents).all
          (·.2 != gone)) ∧
    (∀ (old new id gone : String) (t : Table) (files : List File),
      (Rename.runAll old new id gone N.replaces (t, files)).2.all fun f => File.id f != some gone) ∧
    ∀ (old new id gone : String) (t : Table) (files : List File),
      (Rename.runAll old new id gone N.replaces (t, files)).1 =
        N.rename (t.filter (·.1 != new)) old new id

@[expose]
def UnreadRefused (N : Directory) : Prop :=
  (∀ read record name, N.lookup read record name = lookupOf N read record name) ∧
    (∀ t record id, N.shows t record id = shownOf N t record id) ∧
    ∀ read, N.unread read = unreadOf N read

end Linger.Session.Names
