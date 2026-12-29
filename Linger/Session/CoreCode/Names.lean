module

public import Linger.Session.CoreCode.Claim
import Linger.Target.CoreCode.Remote

public section

namespace Linger.Session.Names

def hexChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexChars (bytes : List UInt8) : List Char :=
  bytes.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

def encodeWord (word : String) : String := String.ofList ('x' :: hexChars word.toUTF8.data.toList)

def digitValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

def unhex : List Char → List UInt8 → Option (List UInt8)
  | [], done => some done.reverse
  | high :: low :: rest, done =>
    match digitValue high, digitValue low with
    | some h, some l => unhex rest (UInt8.ofNat (16 * h + l) :: done)
    | _, _ => none
  | [_], _ => none

def decodeWord (word : String) : Option String :=
  match word.toList with
  | 'x' :: digits =>
    (unhex digits []).bind fun bytes => String.fromUTF8? (ByteArray.mk bytes.toArray)
  | _ => none

def entryFile (name : String) : String :=
  if (Linger.Target.Name.check name).isSome then name else "=" ++ encodeWord name

def entryName (file : String) : Option String :=
  if (Linger.Target.Name.check file).isSome then some file
  else
    match file.toList with
    | '=' :: rest => (decodeWord (String.ofList rest)).bind Linger.Target.Name.accept
    | _ => none

def entryBytes (id : String) : List UInt8 := id.toUTF8.data.toList

def resolve (t : Table) (name : String) : Option String :=
  match t.lookup name with
  | some id => some id
  | none =>
    if (Linger.Target.Name.check name).isSome && !t.any (fun e => e.2 == name) then some name
    else none

def nameOf (t : Table) (id : String) : Option String :=
  match t.find? (fun e => e.2 == id) with
  | some e => some e.1
  | none =>
    if (Linger.Target.Name.check id).isSome && !t.any (fun e => e.1 == id) then some id else none

def claim (t : Table) (name id : String) : Table := (name, id) :: t

def rename (t : Table) (old new id : String) : Table := (new, id) :: t.filter (fun e => e.1 != old)

def call : Op → Call
  | .create => .link
  | .move => .renameNew

def Rename.plan (valid oldHeld older newHeld : Bool) : Rename.Plan :=
  if !valid then .refuse .invalid
  else
    if !oldHeld then .refuse .missing
    else if newHeld then .refuse .taken else if older then .refuse .older else .move

def recordBytes (name : String) : List UInt8 :=
  NameRecord.header NameRecord.version ++ name.toUTF8.data.toList

def sweepOf (read : Read) (held replaced : List String) (listing : Listing) (contents : Contents) :
    List File :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => swept t held replaced files contents).getD
    []

def orphansOf (read : Read) (replaced : List String) (listing : Listing) (contents : Contents) :
    List String :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => orphaned t replaced files contents).getD
    []

def relinksOf (read : Read) (replaced : List String) (listing : Listing) (contents : Contents) :
    Table :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => relinked t replaced files contents).getD
    []

@[expose]
def restoredOnce (t : Table) (replaced : List String) (files : List File) (contents : Contents) :
    List (String × String) :=
  let entries := t ++ relinked t replaced files contents
  (sortIds (idsIn files)).filterMap fun id =>
    (leastName (entries.filterMap fun e => if e.2 == id then some e.1 else none)).bind fun name =>
      if carriedIn files contents id != .name name && !(carriedIn files contents id).unreadable then
        some (id, name)
      else none

theorem restored_eq_restoredOnce : @restored = @restoredOnce := rfl

attribute [local csimp] restored_eq_restoredOnce

def recordsOf (read : Read) (replaced : List String) (listing : Listing) (contents : Contents) :
    List (String × String) :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => restored t replaced files contents).getD
    []

def writesIn (held : Reads) : List Write :=
  (relinksOf held.read [] held.listing held.contents).map (fun e => Write.relink e.1 e.2) ++
    (recordsOf held.read [] held.listing held.contents).map (fun r => Write.record r.1 r.2) ++
    (sortIds ((sweepOf held.read [] [] held.listing held.contents).filterMap File.id).eraseDups).map
      Write.remove

def writesFor (_first : Reads) (held : Option Reads) : List Write := (held.map writesIn).getD []

def toldIn (first : Reads) : Option Reads → List Outcome → Told
  | none, _ =>
    { orphans := orphansOf first.read [] first.listing first.contents
      relinked := []
      failed := []
      left := [] }
  | some held, outcomes =>
    { orphans := orphansOf held.read [] held.listing held.contents
      relinked :=
        ((writesIn held).zip outcomes).filterMap fun p =>
          match p with
          | (.relink name id, .made) => some (name, id)
          | _ => none
      failed :=
        ((writesIn held).zip outcomes).filterMap fun p =>
          match p.2 with
          | .failed why => some (p.1, why)
          | _ => none
      left := (writesIn held).drop outcomes.length }

def replaceSteps : List Rename.Step := [.forget, .unname, .place, .sweep]

def recordCall : Call := .replace

def pruneOf (read : Read) (held : List String) (listing : Listing) : Table :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => t.removeAll (pruned t held files)).getD
    []

def flushes : Os.Place.Flushes := { bytes := true, directory := true }

def readTable (files : List (String × Os.Found (List UInt8))) : Table :=
  (files.filterMap fun file =>
        match file.2 with
        | .found bytes => some (file.1, bytes)
        | _ => none).filterMap
    fun file => (entryName file.1).bind fun name => (idOf file.2).map (name, ·)

def lookupIn (read : Read) (record : Os.Found (List UInt8)) (name : String) : Lookup :=
  match read with
  | .failed why => .unread (.unlisted why)
  | .missing => keyed name record (resolve [] name)
  | .found files =>
    match files.find? fun file => entryName file.1 == some name with
    | some (file, .found bytes) =>
      if (idOf bytes).isSome then .leads (resolve (readTable files) name) else .unread (.empty file)
    | some (file, .failed why) => .unread (.failed file why)
    | _ => keyed name record (resolve (readTable files) name)

def shownIn (t : Table) (record : Os.Found (List UInt8)) (id : String) : Option String :=
  (nameOf t id).filter fun _ => t.any (·.2 == id) || keeps (Carried.of record) id

def unreadIn : Read → List (String × Unread)
  | .found files =>
    files.filterMap fun file =>
      (entryName file.1).bind fun name =>
        match file.2 with
        | .found bytes => if (idOf bytes).isSome then none else some (name, .empty file.1)
        | .failed why => some (name, .failed file.1 why)
        | .missing => none
  | _ => []

end Linger.Session.Names

namespace Linger.Session

@[expose]
def names : Names.Directory where
  resolve := Names.resolve
  nameOf := Names.nameOf
  claim := Names.claim
  rename := Names.rename
  renamePlan := Names.Rename.plan
  call := Names.call
  entryFile := Names.entryFile
  entryName := Names.entryName
  entryBytes := Names.entryBytes
  idOf := Names.idOf
  recordBytes := Names.recordBytes
  enters := Claim.enters
  release := Locks.release
  onLock := Claim.move
  lockWaitMs := Names.lockWaitMs
  sweep := Names.sweepOf
  orphans := Names.orphansOf
  relinks := Names.relinksOf
  records := Names.recordsOf
  prune := Names.pruneOf
  flushes := Names.flushes
  lookup := Names.lookupIn
  writes := Names.writesFor
  nextWrite := Names.writeNext
  told := Names.toldIn
  replaces := Names.replaceSteps
  recordCall := Names.recordCall
  shows := Names.shownIn
  unread := Names.unreadIn

end Linger.Session
