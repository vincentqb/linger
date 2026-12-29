module

public import Linger.Session.CoreCode.Claim
import Linger.Target.CoreCode.Remote

public section

/-! # Linger.Session.Names — which ID a name leads to

The names table (`Names.Table`) holds an entry for each session whose name is not its ID. A
name leads to its entry's ID, or else to the ID that is the name, unless an entry leads to that
ID (`resolve`); an ID shows as the name of its entry, or else as itself when it is a name that
no entry holds (`nameOf`), never as a fresh ID. A start that finds its name leading nowhere makes
a fresh ID and an entry for it (`claim`); a rename moves the session's entry, or makes one for a
session whose name is its ID (`rename`), refused as `Rename.plan` says, and places it on disk
without replacing a name (`call`). -/

namespace Linger.Session.Names

/-! ## A name in hexadecimal

A name that is no key is spelled in the names directory as an `x` and the lowercase hex of its UTF-8
bytes (`encodeWord`), which reads back as exactly the name (`decodeWord_encodeWord`). -/

/-- The hex digit of `n`, which is below 16: `0`–`9`, then `a`–`f`. -/
def hexChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Each byte as two hex digits, the high one first. -/
def hexChars (bytes : List UInt8) : List Char :=
  bytes.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

/-- One word, spelled: an `x`, so that the empty word is a word too, then the hex digits of its
UTF-8 bytes. -/
def encodeWord (word : String) : String := String.ofList ('x' :: hexChars word.toUTF8.data.toList)

/-- The value of a lowercase hex digit, or `none` for any other character. -/
def digitValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none

/-- The bytes that pairs of lowercase hex digits spell, after the bytes `done` holds in reverse,
or `none` for an odd digit or any other character. -/
def unhex : List Char → List UInt8 → Option (List UInt8)
  | [], done => some done.reverse
  | high :: low :: rest, done =>
    match digitValue high, digitValue low with
    | some h, some l => unhex rest (UInt8.ofNat (16 * h + l) :: done)
    | _, _ => none
  | [_], _ => none

/-- The word a spelled word spells, or `none` when it does not start with `x`, its digits do not
spell bytes, or the bytes are not UTF-8. -/
def decodeWord (word : String) : Option String :=
  match word.toList with
  | 'x' :: digits =>
    (unhex digits []).bind fun bytes => String.fromUTF8? (ByteArray.mk bytes.toArray)
  | _ => none

/-- The file a name's entry is in the names directory: the name itself when it is a key, and
otherwise `=` and the name spelled in hexadecimal (`encodeWord`), which no key can be, since `=` is
no `Name.okChar` (`entryName_entryFile`). -/
def entryFile (name : String) : String :=
  if (Linger.Target.Name.check name).isSome then name else "=" ++ encodeWord name

/-- The name an entry's file holds, the inverse of `entryFile`: `none` for a file that is neither a
key nor `=` and the hexadecimal of a name. -/
def entryName (file : String) : Option String :=
  if (Linger.Target.Name.check file).isSome then some file
  else
    match file.toList with
    | '=' :: rest => (decodeWord (String.ofList rest)).bind Linger.Target.Name.accept
    | _ => none

/-- The bytes an entry's file holds of the ID `id`: its UTF-8, with no newline, as every linger
that kept a names directory wrote them, which `idOf` reads back (`idOf_entryBytes`). -/
def entryBytes (id : String) : List UInt8 := id.toUTF8.data.toList

/-- The ID `name` leads to: its entry's, else the name itself when it is a valid name and no entry
leads to it; `none` when a rename gave the session whose ID is the name another name, or the name
is not valid. -/
def resolve (t : Table) (name : String) : Option String :=
  match t.lookup name with
  | some id => some id
  | none =>
    if (Linger.Target.Name.check name).isSome && !t.any (fun e => e.2 == name) then some name
    else none

/-- The name the session with ID `id` shows: its entry's, else the ID itself when it is a valid
name that no entry holds; `none` for an ID no name leads to. -/
def nameOf (t : Table) (id : String) : Option String :=
  match t.find? (fun e => e.2 == id) with
  | some e => some e.1
  | none =>
    if (Linger.Target.Name.check id).isSome && !t.any (fun e => e.1 == id) then some id else none

/-- The table once a start gave `name`, which leads nowhere, the fresh ID `id`. -/
def claim (t : Table) (name id : String) : Table := (name, id) :: t

/-- The table once the session with ID `id`, which `old` leads to, is renamed `new`: `new` leads
to `id`, and `old` has no entry. -/
def rename (t : Table) (old new id : String) : Table := (new, id) :: t.filter (fun e => e.1 != old)

/-- How each operation places a name on disk: an entry is created by linking a temporary file
that holds its ID, and moved by a rename that may not replace. -/
def call : Op → Call
  | .create => .link
  | .move => .renameNew

/-- What `rename` does, from whether the new name is valid, whether a live or saved session has
the old name, whether its daemon was started by a linger whose wire this one does not speak, and
whether a live or saved session has the new name: it refuses an invalid new name, a missing old
one, a new one taken, and such a daemon, in that order, and otherwise moves the name. -/
def Rename.plan (valid oldHeld older newHeld : Bool) : Rename.Plan :=
  if !valid then .refuse .invalid
  else
    if !oldHeld then .refuse .missing
    else if newHeld then .refuse .taken else if older then .refuse .older else .move

/-- The bytes a session's name record holds of the name `name`: the header of the format this
version writes (`NameRecord.header`), then the name's UTF-8, which `NameRecord.decode` reads
back. -/
def recordBytes (name : String) : List UInt8 :=
  NameRecord.header NameRecord.version ++ name.toUTF8.data.toList

/-- What a sweep removes of the state directory's files, of what a read of the names directory
and the listings of the state directory found and of what it read of their bytes: the files
`swept` says of the names table and the files they found whole (`wholeOf`, `filesOf`), and none
otherwise. -/
def sweepOf (read : Read) (held replaced : List String) (listing : Listing) (contents : Contents) :
    List File :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => swept t held replaced files contents).getD
    []

/-- The sessions whose records a sweep keeps though no name leads to them and which it cannot
re-link, of what a read of the names directory and the listings of the state directory found and
of what it read of their bytes: those `orphaned` says of the names table and the files they found
whole (`wholeOf`, `filesOf`), and none otherwise. -/
def orphansOf (read : Read) (replaced : List String) (listing : Listing) (contents : Contents) :
    List String :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => orphaned t replaced files contents).getD
    []

/-- The entries a sweep's re-links place, of what it reads as `orphansOf` does: those `relinked`
says of the names table and the files the reads found whole (`wholeOf`, `filesOf`), and none
otherwise. -/
def relinksOf (read : Read) (replaced : List String) (listing : Listing) (contents : Contents) :
    Table :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => relinked t replaced files contents).getD
    []

/-- `restored`, which finds the entries its re-links place once and not again for each ID, so that a
listing of many ended sessions ends as soon as it showed them. -/
@[expose]
def restoredOnce (t : Table) (replaced : List String) (files : List File) (contents : Contents) :
    List (String × String) :=
  let entries := t ++ relinked t replaced files contents
  (sortIds (idsIn files)).filterMap fun id =>
    (leastName (entries.filterMap fun e => if e.2 == id then some e.1 else none)).bind fun name =>
      if carriedIn files contents id != .name name && !(carriedIn files contents id).unreadable then
        some (id, name)
      else none

/-- `restored` and `restoredOnce` are the same function, so compiled code runs the latter. -/
theorem restored_eq_restoredOnce : @restored = @restoredOnce := rfl

attribute [local csimp] restored_eq_restoredOnce

/-- The name records a sweep writes, of what it reads as `orphansOf` does: those `restored` says of
the names table and the files the reads found whole (`wholeOf`, `filesOf`), and none otherwise. -/
def recordsOf (read : Read) (replaced : List String) (listing : Listing) (contents : Contents) :
    List (String × String) :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => restored t replaced files contents).getD
    []

/-- The writes a sweep makes of what it read holding the names lock (`held`): the entries its
re-links place (`relinksOf`), then the name records it writes (`recordsOf`), and then the removal
of the files of each ID it sweeps (`sweepOf`), each ID once, in order (`sortIds`). -/
def writesIn (held : Reads) : List Write :=
  (relinksOf held.read [] held.listing held.contents).map (fun e => Write.relink e.1 e.2) ++
    (recordsOf held.read [] held.listing held.contents).map (fun r => Write.record r.1 r.2) ++
    (sortIds ((sweepOf held.read [] [] held.listing held.contents).filterMap File.id).eraseDups).map
      Write.remove

/-- The writes a sweep makes, of what its first look found without the names lock and of what it
read holding it, `none` where it took none: those of what it read holding the lock (`writesIn`),
and none where it took no lock, whatever its first look found. -/
def writesFor (_first : Reads) (held : Option Reads) : List Write := (held.map writesIn).getD []

/-- What a sweep tells, of what its first look found without the names lock (`first`), of what it
read holding the lock, `none` where it took none, and of what came of each write it started, in
order (`outcomes`): of the reads it took holding the lock, the sessions it keeps and cannot re-link
(`orphansOf`), the entries of the re-links among its writes that were made, the writes that failed,
each with why, and the writes it did not start; and, where it took no lock, the sessions its first
look found it keeps and cannot re-link, and nothing else. -/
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

/-- The steps a rename that replaces a session makes, in order: the replaced session's end record
goes first, so that none of its records is there and no sweep re-links it, then the new name's
entry, then the new name's entry is placed, and then every file of the replaced session goes. -/
def replaceSteps : List Rename.Step := [.forget, .unname, .place, .sweep]

/-- How a session's name record is placed on disk: a rename that replaces, as rename(2) does, of
a temporary sibling of its writer's own that holds its bytes, so that no reader finds part of
one. -/
def recordCall : Call := .replace

/-- What a prune removes of the names table, of what a read of the names directory and the
listings of the state directory found: each entry `pruned` does not keep of the names table and
the files they found whole (`wholeOf`, `filesOf`), and none otherwise. -/
def pruneOf (read : Read) (held : List String) (listing : Listing) : Table :=
  ((wholeOf entryName idOf read).toOption.bind fun t =>
        (filesOf listing).toOption.map fun files => t.removeAll (pruned t held files)).getD
    []

/-- What each change of an entry flushes to the device: the bytes it places, before placing them,
and the directory, once the change returned. -/
def flushes : Os.Place.Flushes := { bytes := true, directory := true }

/-- The names table of the entries `files` holds whose bytes a read found, as `entryName` and
`idOf` read them. -/
def readTable (files : List (String × Os.Found (List UInt8))) : Table :=
  (files.filterMap fun file =>
        match file.2 with
        | .found bytes => some (file.1, bytes)
        | _ => none).filterMap
    fun file => (entryName file.1).bind fun name => (idOf file.2).map (name, ·)

/-- Where what a read of the names directory found leads `name`, of what a read of the name record
of the session whose ID is the name found (`record`): nowhere it can tell where the names directory
could not be listed, or where the name's entry holds no ID or could not be read; where `resolve`
leads it in the entries the read could read (`readTable`), where its entry holds an ID; and, for a
name with no entry the read could read, where `resolve` leads it there, checked against its key's
record (`keyed`). -/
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

/-- The name a listing shows the session with ID `id` by, of the names table it read, `t`, and of
what a read of the session's name record found, `record`: the name it shows in the table
(`nameOf`), where an entry leads to it or its record lets its key lead to it (`keeps`), and none
otherwise. -/
def shownIn (t : Table) (record : Os.Found (List UInt8)) (id : String) : Option String :=
  (nameOf t id).filter fun _ => t.any (·.2 == id) || keeps (Carried.of record) id

/-- The entries a read of the names directory found but could not read, each name and why: each
file of a listing whose name holds a name, its bytes holding no ID or its read having failed, and
none otherwise. -/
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

/-- **linger's names directory**, the bundle `names_one_to_one`, `one_owner` and `patient` state:
each field is the function of its name in `Linger.Session.Names`, `renamePlan` its `Rename.plan`,
`enters`, `release` and `onLock` `Claim.enters`, `Locks.release` and `Claim.move`
(`Linger/Session/CoreCode/Claim.lean`), which the pure code calls by those names and the runtime
through the bundle, `recordBytes` the bytes of a session's name record (`Names.recordBytes`), placed
as `recordCall` says (`Names.recordCall`), `sweep` and `prune` the specification's `Names.swept` and
`Names.pruned` of reads found whole (`sweepOf`, `pruneOf`), which a sweep of the files no name leads
to and a prune of the names no session holds plan by, `orphans`, `relinks` and `records` its
`Names.orphaned`, `Names.relinked` and `Names.restored` of such reads (`orphansOf`, `relinksOf`,
`recordsOf`), which a sweep tells, places and writes, `writes` and `told` the writes a sweep makes
of what it read holding the names lock and what it tells of them (`Names.writesFor`,
`Names.toldIn`), `nextWrite` the specification's `Names.writeNext`, which a sweep starts each write
by, `replaces` the steps of a rename that replaces a session (`Names.replaceSteps`), `flushes` what
each change of an entry flushes (`Names.flushes`), `lookup` where a read of the names directory
leads a name, checked against its key's record (`Names.lookupIn`), which a command's resolution of a
name goes by, `shows` the name a listing shows a session by (`Names.shownIn`), and `unread` the
entries such a read could not read (`Names.unreadIn`), which a listing of every session tells. -/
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
