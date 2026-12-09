module

public import Linger.App.CoreSpec
import Os.WorldSpec
import all Linger.Session.CoreCode.Names
import all Linger.Target.CoreCode.Name
import all Linger.Target.CoreCode.Remote
import Linger.Session.Proofs.Names
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote

/-! # Names and sessions are one to one

`names_one_to_one` states how names lead to sessions' IDs through the names table, how a start
claims a name and a rename moves one, how an entry is placed and read back, how a name is checked
and accepted, how a command's target is read and how hosts are checked, as
`Linger.App.NamesOneToOne`. The headlines it took the place of are derived here of any parts that
meet it, and it is proved of linger's own, where the operating system never replaces a name
(`Os.Place.NoReplace`). -/

public section

namespace Linger.App

variable {placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)}
  {resolve nameOf : Session.Names.Table → String → Option String}
  {claim : Session.Names.Table → String → String → Session.Names.Table}
  {rename : Session.Names.Table → String → String → String → Session.Names.Table}
  {plan : Bool → Bool → Bool → Bool → Session.Names.Rename.Plan}
  {call : Session.Names.Op → Session.Names.Call} {entryFile : String → String}
  {entryName check accept : String → Option String} {targetValid : String → Bool}
  {targetArgs : List String → Option (String × List String)}
  {checkHosts : List String → Except String (List String)}

/-- **The table's `names_one_to_one`, which the new `names_one_to_one` took in**: of any parts that
meet it, in a table linger keeps two names that lead to one ID are one, a name leads to an ID
exactly when the ID shows as that name, and with no entries every name leads to its check. -/
theorem NamesOneToOne.names_one_to_one
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (t : Session.Names.Table) (wf : Session.Names.Wf t) (a b id : String) :
    (resolve t a = some id → resolve t b = some id → a = b) ∧
      (resolve t a = some id ↔ nameOf t id = some a) ∧ resolve [] a = check a :=
  ⟨(h.1 t wf a b id).1, (h.1 t wf a b id).2, h.2.1 a⟩

/-- **`rename_moves`, which `names_one_to_one` replaced**: of any parts that meet it, a rename of a
name that leads to an ID to a free name keeps the table one linger keeps, leads the new name to
the ID and the old one elsewhere, and leaves every other name. -/
theorem NamesOneToOne.rename_moves
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (t : Session.Names.Table) (wf : Session.Names.Wf t) (old new id : String)
    (found : resolve t old = some id) (free : t.lookup new = none) (other : old ≠ new) :
    Session.Names.Wf (rename t old new id) ∧
      resolve (rename t old new id) new = some id ∧
      resolve (rename t old new id) old ≠ some id ∧
      ∀ n, n ≠ old → n ≠ new → resolve (rename t old new id) n = resolve t n :=
  h.2.2.1 t wf old new id found free other

/-- **`claim_fresh`, which `names_one_to_one` replaced**: of any parts that meet it, a start's
claim of a name that leads nowhere for a fresh ID no entry holds keeps the table one linger keeps,
leads the name to the ID, and leaves every other name. -/
theorem NamesOneToOne.claim_fresh
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (t : Session.Names.Table) (wf : Session.Names.Wf t) (name id : String)
    (unnamed : resolve t name = none) (fresh : Session.Names.Fresh id) (unused : id ∉ t.map (·.2)) :
    Session.Names.Wf (claim t name id) ∧
      resolve (claim t name id) name = some id ∧
      ∀ n, n ≠ name → resolve (claim t name id) n = resolve t n :=
  h.2.2.2.1 t wf name id unnamed fresh unused

/-- **`nameOf_shown`, which `names_one_to_one` replaced**: of any parts that meet it, a name an ID
shows as is its entry's, or the ID itself, checked. -/
theorem NamesOneToOne.nameOf_shown
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (t : Session.Names.Table) (id name : String) (shown : nameOf t id = some name) :
    (name, id) ∈ t ∨ check id = some name := h.2.2.2.2.1 t id name shown

/-- **`rename_plan`, which `names_one_to_one` replaced**: of any parts that meet it, a rename
refuses an invalid new name, a missing old one, a new one taken and a daemon that keeps no name
but its ID, in that order, and otherwise moves the name. -/
theorem NamesOneToOne.rename_plan
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (valid oldHeld older newHeld : Bool) :
    (plan valid oldHeld older newHeld = .move ↔
        valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = false) ∧
      (plan valid oldHeld older newHeld = .refuse .invalid ↔ valid = false) ∧
      (plan valid oldHeld older newHeld = .refuse .missing ↔ valid = true ∧ oldHeld = false) ∧
      (plan valid oldHeld older newHeld = .refuse .taken ↔
        valid = true ∧ oldHeld = true ∧ newHeld = true) ∧
      (plan valid oldHeld older newHeld = .refuse .older ↔
        valid = true ∧ oldHeld = true ∧ newHeld = false ∧ older = true) := by
  rw [h.2.2.2.2.2.1]
  cases valid <;> cases oldHeld <;> cases older <;> cases newHeld <;>
    simp [Session.Names.Rename.planOf]

/-- **`one_name`, which `names_one_to_one` replaced**: of any parts that meet it, of two
placements of a name, once the first places a file the name holds it and the second fails. -/
theorem NamesOneToOne.one_name
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (first second : Session.Names.Op) (names : String → Option Nat) (src src' dst : String)
    (file : Nat) (named : names src = some file) {after : String → Option Nat}
    (placedFirst : (call first).run placed names src dst = some after) :
    after dst = some file ∧ (call second).run placed after src' dst = none :=
  h.2.2.2.2.2.2.1 first second names src src' dst file after named placedFirst

/-- **`names_round_trip`, which `names_one_to_one` replaced**: of any parts that meet it, a name is
accepted exactly as itself, clean text or a key, a usable name reads back from a command's target
words and from its entry file, and clean text with spaces and symbols is a name. -/
theorem NamesOneToOne.names_round_trip
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (s name : String) :
    (accept s = some name ↔ name = s ∧ Target.Name.Accepted s) ∧
      (Target.Name.Usable name →
        targetArgs ["--", name] = some (name, []) ∧ entryName (entryFile name) = some name) ∧
      accept "build · ✓ tests" = some "build · ✓ tests" :=
  ⟨(h.2.2.2.2.2.2.2.1 s name).1, (h.2.2.2.2.2.2.2.1 s name).2, h.2.2.2.2.2.2.2.2.1⟩

/-- **`check_eq_some_iff`, which `names_one_to_one` replaced**: of any parts that meet it, a name
checks exactly as itself, when it is a key. -/
theorem NamesOneToOne.check_eq_some_iff
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (s result : String) : check s = some result ↔ result = s ∧ Target.Name.Valid s :=
  h.2.2.2.2.2.2.2.2.2.1 s result

/-- **`checkHosts_ok_iff`, which `names_one_to_one` replaced**: of any parts that meet it, a list
of hosts checks exactly as itself, when no host repeats and each is clean. -/
theorem NamesOneToOne.checkHosts_ok_iff
    (h :
      NamesOneToOne placed resolve nameOf claim rename plan call entryFile entryName check accept
        targetValid targetArgs checkHosts)
    (hosts result : List String) :
    checkHosts hosts = .ok result ↔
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

/-- linger's names and sessions are one to one, where the operating system never replaces a
name. -/
theorem names_one_to_one_holds
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) :
    NamesOneToOne placed Session.Names.resolve Session.Names.nameOf Session.Names.claim
      Session.Names.rename Session.Names.Rename.plan Session.Names.call Session.Names.entryFile
      Session.Names.entryName Target.Name.check Target.Name.accept Target.Remote.targetValid
      Target.Remote.targetArgs Target.Remote.checkHosts :=
  ⟨fun _ wf a _ id =>
    ⟨Session.Names.resolve_injective wf, Session.Names.resolve_iff_nameOf wf a id⟩,
    Session.Names.resolve_nil, fun _ wf _ _ _ found free other =>
    Session.Names.rename_moves wf found free other, fun _ wf _ _ unnamed fresh unused =>
    Session.Names.claim_fresh wf unnamed fresh unused, Session.Names.nameOf_shown, plan_planOf,
    fun first second _ _ _ _ _ _ named placedFirst =>
    Session.Names.call_second_fails noReplace first second named placedFirst, fun s name =>
    ⟨Target.Name.accept_eq_some_iff s name, fun usable =>
      ⟨Target.Remote.targetArgs_separated name [], Session.Names.entryName_entryFile name usable⟩⟩,
    (Target.Name.accept_eq_some_iff _ _).mpr
      ⟨rfl, .inl ((Target.Name.usable_iff _).mp (by decide))⟩,
    Target.Name.check_eq_some_iff, Target.Remote.checkHosts_ok_iff, targetValid_validOf⟩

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
