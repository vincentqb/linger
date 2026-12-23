module

public import Linger.App.CoreSpec
public import Os.WorldSpec
import all Linger.Session.CoreCode.Names
import all Linger.Target.CoreCode.Name
import all Linger.Target.CoreCode.Remote
import Linger.Session.Proofs.Names
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote

/-! # Names and sessions are one to one

`names_one_to_one` states how a names directory leads names to sessions' IDs through the names
table, how a start claims a name and a rename moves one, how an entry is placed and read back, its
name from its file and its ID from its bytes, as every names directory an older linger left reads
(`names_read_as_written`), how a name is checked and accepted, how a command's target is read and
how hosts are checked, as `Linger.App.NamesOneToOne`. The headlines it took the place of are
derived here of any parts that meet it, and it is proved of linger's own, where the operating
system never replaces a name (`Os.Place.NoReplace`). -/

public section

namespace Linger.App

variable {placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)}
  {N : Session.Names.Directory} {T : Target.Targets}

/-- **The table's `names_one_to_one`, which the new `names_one_to_one` took in**: of any parts that
meet it, in a table linger keeps two names that lead to one ID are one, a name leads to an ID
exactly when the ID shows as that name, and with no entries every name leads to its check. -/
theorem NamesOneToOne.names_one_to_one (h : NamesOneToOne placed N T) (t : Session.Names.Table)
    (wf : Session.Names.Wf t) (a b id : String) :
    (N.resolve t a = some id → N.resolve t b = some id → a = b) ∧
      (N.resolve t a = some id ↔ N.nameOf t id = some a) ∧ N.resolve [] a = T.check a :=
  ⟨(h.1 t wf a b id).1, (h.1 t wf a b id).2, h.2.1 a⟩

/-- **`rename_moves`, which `names_one_to_one` replaced**: of any parts that meet it, a rename of a
name that leads to an ID to a free name keeps the table one linger keeps, leads the new name to
the ID and the old one elsewhere, and leaves every other name. -/
theorem NamesOneToOne.rename_moves (h : NamesOneToOne placed N T) (t : Session.Names.Table)
    (wf : Session.Names.Wf t) (old new id : String) (found : N.resolve t old = some id)
    (free : t.lookup new = none) (other : old ≠ new) :
    Session.Names.Wf (N.rename t old new id) ∧
      N.resolve (N.rename t old new id) new = some id ∧
      N.resolve (N.rename t old new id) old ≠ some id ∧
      ∀ n, n ≠ old → n ≠ new → N.resolve (N.rename t old new id) n = N.resolve t n :=
  h.2.2.1 t wf old new id found free other

/-- **`claim_fresh`, which `names_one_to_one` replaced**: of any parts that meet it, a start's
claim of a name that leads nowhere for a fresh ID no entry holds keeps the table one linger keeps,
leads the name to the ID, and leaves every other name. -/
theorem NamesOneToOne.claim_fresh (h : NamesOneToOne placed N T) (t : Session.Names.Table)
    (wf : Session.Names.Wf t) (name id : String) (unnamed : N.resolve t name = none)
    (fresh : Session.Names.Fresh id) (unused : id ∉ t.map (·.2)) :
    Session.Names.Wf (N.claim t name id) ∧
      N.resolve (N.claim t name id) name = some id ∧
      ∀ n, n ≠ name → N.resolve (N.claim t name id) n = N.resolve t n :=
  h.2.2.2.1 t wf name id unnamed fresh unused

/-- **`nameOf_shown`, which `names_one_to_one` replaced**: of any parts that meet it, a name an ID
shows as is its entry's, or the ID itself, checked. -/
theorem NamesOneToOne.nameOf_shown (h : NamesOneToOne placed N T) (t : Session.Names.Table)
    (id name : String) (shown : N.nameOf t id = some name) :
    (name, id) ∈ t ∨ T.check id = some name := h.2.2.2.2.1 t id name shown

/-- **`rename_plan`, which `names_one_to_one` replaced**: of any parts that meet it, a rename
refuses an invalid new name, a missing old one, a new one taken and a daemon that keeps no name
but its ID, in that order, and otherwise moves the name. -/
theorem NamesOneToOne.rename_plan (h : NamesOneToOne placed N T)
    (valid oldHeld older newHeld : Bool) :
    (N.renamePlan valid oldHeld older newHeld = .move ↔
        valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = false) ∧
      (N.renamePlan valid oldHeld older newHeld = .refuse .invalid ↔ valid = false) ∧
      (N.renamePlan valid oldHeld older newHeld = .refuse .missing ↔
        valid = true ∧ oldHeld = false) ∧
      (N.renamePlan valid oldHeld older newHeld = .refuse .taken ↔
        valid = true ∧ oldHeld = true ∧ newHeld = true) ∧
      (N.renamePlan valid oldHeld older newHeld = .refuse .older ↔
        valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = true) := by
  rw [h.2.2.2.2.2.1]
  cases valid <;> cases oldHeld <;> cases older <;> cases newHeld <;>
    simp [Session.Names.Rename.planOf]

/-- **`one_name`, which `names_one_to_one` replaced**: of any parts that meet it, when the
operating system never replaces a name, of two placements of a name, once the first places a file
the name holds it and the second fails. -/
theorem NamesOneToOne.one_name (h : NamesOneToOne placed N T)
    (noReplace : Os.Place.NoReplace placed) (first second : Session.Names.Op)
    (names : String → Option Nat) (src src' dst : String) (file : Nat)
    (named : names src = some file) {after : String → Option Nat}
    (placedFirst : (N.call first).run placed names src dst = some after) :
    after dst = some file ∧ (N.call second).run placed after src' dst = none :=
  ⟨Session.Names.Call.run_keeps noReplace (N.call first) named placedFirst,
    h.2.2.2.2.2.2.1 first second names src src' dst file after named placedFirst⟩

/-- **`names_round_trip`, which `names_one_to_one` replaced**: of any parts that meet it, a name is
accepted exactly as itself, clean text as an older linger took it or a key, such a name reads back
from a command's target words and from its entry file, and clean text with spaces and symbols is a
name. -/
theorem NamesOneToOne.names_round_trip (h : NamesOneToOne placed N T) (s name : String) :
    (T.accept s = some name ↔ name = s ∧ Target.Name.Accepted s) ∧
      (Target.Name.Kept name →
        T.targetArgs ["--", name] = some (name, []) ∧ N.entryName (N.entryFile name) = some name) ∧
      T.accept "build · ✓ tests" = some "build · ✓ tests" :=
  ⟨(h.2.2.2.2.2.2.2.1 s name).1, (h.2.2.2.2.2.2.2.1 s name).2, h.2.2.2.2.2.2.2.2.1⟩

/-- **`check_eq_some_iff`, which `names_one_to_one` replaced**: of any parts that meet it, a name
checks exactly as itself, when it is a key. -/
theorem NamesOneToOne.check_eq_some_iff
    (h : NamesOneToOne placed N T)
    (s result : String) : T.check s = some result ↔ result = s ∧ Target.Name.Valid s :=
  h.2.2.2.2.2.2.2.2.2.1 s result

/-- **`checkHosts_ok_iff`, which `names_one_to_one` replaced**: of any parts that meet it, a list
of hosts checks exactly as itself, when no host repeats and each is clean. -/
theorem NamesOneToOne.checkHosts_ok_iff
    (h : NamesOneToOne placed N T)
    (hosts result : List String) :
    T.checkHosts hosts = .ok result ↔
      result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, Target.Remote.hostClean x = true :=
  h.2.2.2.2.2.2.2.2.2.2.1 hosts result

end Linger.App

end

namespace Linger.App

/-! ## linger's names -/

/-- linger's rename plans as `Session.Names.Rename.planOf` says. -/
theorem plan_planOf (valid oldHeld older newHeld : Bool) :
    Session.Names.Rename.plan valid oldHeld older newHeld =
      Session.Names.Rename.planOf valid oldHeld older newHeld := rfl

/-- linger's targets are valid by the one target grammar over how it accepts a name. -/
theorem targetValid_validOf (target : String) :
    Target.Remote.targetValid target = Target.Remote.validOf Target.Name.accept target := rfl

/-- linger's names directory reads as every linger that kept one wrote it: every name a command
takes reads back from its entry's file, every ID a session may have from its entry's bytes, any
bytes as `Session.Names.idOf` reads them, each names directory an older linger left as the
table its sessions had, a command's load leaves the table `Session.Names.migrate` gives, every name
reads back from the name record that carries it, and each format of a name record has a frozen
record that reads as the name it holds. -/
theorem names_read_as_written : NamesReadAsWritten Session.names := by
  refine
    ⟨fun name accepted => ?_, fun id h => ?_, fun bytes => ?_, Session.Names.references_read,
      fun _ _ => rfl, fun name named => ?_, by decide, by decide +kernel⟩
  · rw [Session.names_entryName, Session.names_entryFile]
    exact Session.Names.entryName_entryFile_accepted name accepted
  · rw [Session.names_idOf, Session.names_entryBytes]
    exact Session.Names.idOf_entryBytes id h
  · rw [Session.names_idOf]
  · rw [Session.names_recordBytes]
    exact Session.Names.decode_recordBytes name named

/-- linger's names and sessions are one to one, where the operating system never replaces a
name. -/
theorem names_one_to_one_holds
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) :
    NamesOneToOne placed Session.names Target.impl := by
  unfold NamesOneToOne
  rw [Session.names_resolve, Session.names_nameOf, Session.names_claim, Session.names_rename,
    Session.names_renamePlan, Session.names_call, Session.names_entryFile, Session.names_entryName]
  exact ⟨fun _ wf a _ id =>
    ⟨Session.Names.resolve_injective wf, Session.Names.resolve_iff_nameOf wf a id⟩,
    Session.Names.resolve_nil, fun _ wf _ _ _ found free other =>
    Session.Names.rename_moves wf found free other, fun _ wf _ _ unnamed fresh unused =>
    Session.Names.claim_fresh wf unnamed fresh unused, Session.Names.nameOf_shown, plan_planOf,
    fun first second _ _ _ _ _ _ named placedFirst =>
    (Session.Names.call_second_fails noReplace first second named placedFirst).2, fun s name =>
    ⟨Target.Name.accept_eq_some_iff s name, fun kept =>
      ⟨Target.Remote.targetArgs_separated name [], Session.Names.entryName_entryFile name kept⟩⟩,
    (Target.Name.accept_eq_some_iff _ _).mpr
      ⟨rfl, .inl ((Target.Name.kept_iff _).mp (by decide))⟩,
    Target.Name.check_eq_some_iff, Target.Remote.checkHosts_ok_iff, targetValid_validOf,
    Target.Remote.targetArgs_spec, Target.Remote.parseTarget_spec, names_read_as_written⟩

/-! ## For the kills -/

/-- An operating system that places a name only where none is, and never onto itself. -/
def placeNew : Bool → (String → Option Nat) → String → String → Option (String → Option Nat) :=
  fun rename names src dst =>
  if (names dst).isSome ∨ src = dst then none
  else
    some fun p =>
      if p = dst then names src
      else if p = src then (if rename then none else names src) else names p

/-- An operating system that places a name only where none is never replaces a name. -/
theorem placeNew_noReplace : Os.Place.NoReplace placeNew := by
  intro rename names src dst
  refine ⟨fun taken => by simp [placeNew, taken], fun after placedOk => ?_⟩
  simp only [placeNew] at placedOk
  split at placedOk
  · cases placedOk
  · rename_i free
    cases placedOk
    have ne : src ≠ dst := fun e => free (Or.inr e)
    refine ⟨ne, by simp, by simp [ne], fun other h1 h2 => by simp [h1, h2]⟩

end Linger.App
