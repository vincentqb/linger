module

public import Linger.Session.CoreSpec
public import Linger.Session.CoreSpec.Wrong
public import Linger.App.CoreSpec
public import Os.WorldSpec
public import Linger.Session.CoreCode.Names
public import Linger.Session.CoreCode.Process
public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec.Wrong
public import Linger.Session.WorldSpec
public import Linger.Import.CoreCode.Resurrect
public import Linger.Import.CoreSpec.Wrong
public import Linger.Session.CoreCode.Claim
public import Terminal.CoreCode.Mediation
public import Terminal.CoreSpec
import all Linger.App.Proofs.Api
import all Linger.App.Proofs.Capture
import all Linger.App.Proofs.Commands
import all Linger.App.Proofs.Entry
import all Linger.App.Proofs.Kill
import all Linger.App.Proofs.Recovery
import all Linger.App.Proofs.Serve
import all Linger.App.Proofs.Screen
import all Linger.App.Proofs.Wait
import Linger.Display.Proofs.Clean
import all Linger.App.Proofs.Fields
import all Linger.App.Proofs.Owned
import all Linger.Display.Proofs.Alert
import all Linger.Display.Proofs.Listing
import all Linger.Display.Proofs.Status
import all Linger.Display.Proofs.View
import all Linger.Import.Proofs.Resurrect
import all Linger.Selector.Proofs.Picker
import all Linger.Selector.Proofs.Fetch
import all Linger.Display.Proofs.Title
import all Linger.Os.Proofs.Answer
import all Linger.Os.Proofs.Env
import all Os.Proofs.Wait
import Linger.Target.Proofs.Name
import Linger.Target.Proofs.Remote
import all Linger.Session.CoreSpec
import all Linger.Session.CoreSpec.Migrate
import all Linger.Session.CoreSpec.Names
import all Linger.Session.CoreSpec.Values
import all Linger.Session.Proofs.Buf
import all Linger.Session.Proofs.Offloop
import all Linger.Session.Proofs.Present
import all Linger.Session.Proofs.Checkpoint
import all Linger.Session.Proofs.Handoff
import all Linger.Session.Proofs.Claim
import all Linger.Session.Proofs.Names
import Linger.Session.Proofs.Migrate
import Linger.Session.Proofs.Process
import Linger.Session.Proofs.Refresh
import Linger.Session.Proofs.Sweep
import all Linger.Session.Proofs.Driver
import all Linger.Session.Proofs.Record
import all Linger.Session.Proofs.Session
import all Linger.Session.Proofs.Start
import all Linger.Session.Proofs.Asked
import all Linger.App.Proofs.Owner
import all Linger.App.Proofs.Names
import all Linger.Session.Proofs.Wire
public import Linger.Session.CoreCode.Start
import all Terminal.CoreCode.Vt
import all Terminal.Proofs.Vt
import all Terminal.Proofs.Vt.History
import all Terminal.Proofs.Vt.Renderable
import all Terminal.Proofs.Render.Grid
import all Terminal.Proofs.Render.History
import all Terminal.Proofs.Render.PendingWrap
import all Terminal.Proofs.Render.Scrollback
import all Terminal.Proofs.Render.Sticky
import all Terminal.Proofs.Replay
import all Terminal.Proofs.Vt.State
import all Terminal.Proofs.Cut

/-! # Part 5 of `Challenge.lean`, program identity: the proofs of its headline theorems and their kills

`Challenge.lean` states them; each proof cites the component theorems it restates, and
`Theorems.Solution` gathers every part for `./lake comparator`. -/

public section

namespace Linger

open Linger.Display Linger.Session Linger.Target Terminal

theorem titles_load_cut : Checkpoint.TitlesCut Session.store Vt.Vt.windowTitle Vt.Vt.withTitle := by
  intro c t
  rw [Session.store_load, Session.store_save, Checkpoint.loadBytes_eq, Checkpoint.loadBytes_eq,
    Checkpoint.saveBytes_eq, Checkpoint.saveBytes_eq]
  dsimp only
  rw [show Vt.Vt.withTitle c.vt t = { c.vt with title := t } from rfl, Checkpoint.load_save_retitle]
  cases Checkpoint.load (Checkpoint.save c) with
  | none => rfl
  | some d => exact congrArg some (Vt.titleFit_eq t)

private theorem splits_load (c : Checkpoint.Ckpt Vt.Vt) :
    (Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store).load
        ((Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store).save c) =
      (Checkpoint.load (Checkpoint.save c)).map fun d =>
        { d with
          vt := { d.vt with title := Vt.Vt.titleFit (Checkpoint.splitTitle c.vt.title) } } := by
  rw [Checkpoint.Store.splitsTitles]
  dsimp only
  rw [Session.store_load, Session.store_save, Checkpoint.loadBytes_eq, Checkpoint.saveBytes_eq]
  dsimp only
  exact Checkpoint.load_save_retitle c (Checkpoint.splitTitle c.vt.title)

private theorem splits_title (c d : Checkpoint.Ckpt Vt.Vt) (t : String)
    (h0 : Checkpoint.load (Checkpoint.save c) = some d) :
    ((Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store).load
            ((Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store).save
              { c with vt := Vt.Vt.withTitle c.vt t })).map
        (fun d => Vt.Vt.windowTitle d.vt) =
      some (Vt.Vt.titleFit (Checkpoint.splitTitle t)) := by
  rw [splits_load, show Vt.Vt.withTitle c.vt t = { c.vt with title := t } from rfl,
    Checkpoint.load_save_retitle, h0]
  rfl

private theorem splits_saved (c d : Checkpoint.Ckpt Vt.Vt) (s : String)
    (h0 : Checkpoint.load (Checkpoint.save c) = some d) :
    ((Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store).load
            ((Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store).save
              c)).map
        (fun _ => s) =
      some s := by
  rw [splits_load, h0]
  rfl

private theorem as_utf8Size (k : Nat) : ((List.replicate k 'a').map Char.utf8Size).sum = k := by
  rw [List.map_replicate, List.sum_replicate_nat, show Char.utf8Size 'a' = 1 by decide, Nat.mul_one]

private theorem flag_sum (e : List Nat) :
    ((List.replicate 2038 'a' ++ e.map Char.ofNat).map Char.utf8Size).sum =
      2038 + ((e.map Char.ofNat).map Char.utf8Size).sum := by
  rw [List.map_append, List.sum_append, as_utf8Size]

private theorem flag_plain (k : Nat) (pts : List Nat)
    (h : ∀ p ∈ pts, Vt.Ref.titleStop (Char.ofNat p) = false) :
    ((List.replicate k 'a' ++ pts.map Char.ofNat).filter fun x => !Vt.Ref.titleStop x) =
      List.replicate k 'a' ++ pts.map Char.ofNat := by
  refine List.filter_eq_self.mpr fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · rw [List.eq_of_mem_replicate hx]
    decide
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [h p hp]
    rfl

private theorem flag_split :
    Checkpoint.splitTitle
        (String.ofList (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat)) =
      String.ofList (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat) := by
  have hl : (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat).length = 2040 := by
    rw [List.length_append, List.length_replicate, List.length_map]
    rfl
  have h39 :
    List.take 2039 (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat) =
      List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat := by
    rw [List.take_append,
      List.take_of_length_le (l := List.replicate 2038 'a') (i := 2039)
        (by
          rw [List.length_replicate]; omega),
      List.length_replicate]
    rfl
  have h40 :
    List.take 2040 (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat) =
      List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat :=
    List.take_of_length_le (Nat.le_of_eq hl)
  have hm :
    ((List.range ((List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat).length + 1)).filter
            fun n =>
            decide
              (((List.take n (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat)).map
                    Char.utf8Size).sum ≤
                Vt.Ref.titleCap)).foldl
        max 0 =
      2039 := by
    apply Cut.foldl_max_eq
    · simp only [List.mem_filter, List.mem_range, hl, h39, flag_sum]
      exact ⟨by omega, by decide⟩
    · intro x hx
      simp only [List.mem_filter, List.mem_range, hl] at hx
      obtain ⟨hlt, hp⟩ := hx
      by_cases h : x = 2040
      · subst h
        rw [h40, flag_sum] at hp
        exact absurd hp (by decide)
      · omega
  unfold Checkpoint.splitTitle
  rw [String.toList_ofList, hm, h39]

private theorem flag_fit :
    Vt.Vt.titleFit (String.ofList (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat)) =
      String.ofList (List.replicate 2038 'a' ++ [0x1F1EB].map Char.ofNat) := by
  rw [Vt.titleFit_eq, String.toList_ofList, flag_plain 2038 [0x1F1EB] (by decide), Vt.Ref.titleCut,
    ← Cut.glyphs_eq, Cut.glyphs_of_fits]
  rw [flag_sum]
  decide

theorem titles_load_cut_rejects_split :
    ¬Checkpoint.TitlesCut
        (Checkpoint.Store.splitsTitles Vt.Vt.windowTitle Vt.Vt.withTitle Session.store)
        Vt.Vt.windowTitle Vt.Vt.withTitle := by
  intro h
  have h0 := Checkpoint.load_save_live ⟨Vt.Vt.init 1 1, "", [], none⟩ (.init 1 1)
  have e :=
    h ⟨Vt.Vt.init 1 1, "", [], none⟩
      (String.ofList (List.replicate 2038 'a' ++ [0x1F1EB, 0x1F1F7].map Char.ofNat))
  rw [splits_title _ _ _ h0, splits_saved _ _ _ h0, flag_split, flag_fit, String.toList_ofList,
    flag_plain 2038 [0x1F1EB, 0x1F1F7] (by decide), Cut.titleCut_flag] at e
  have hl := congrArg String.length (Option.some.inj e)
  rw [String.length_ofList, String.length_ofList, List.length_append, List.length_replicate] at hl
  exact absurd hl (by decide)

theorem names_one_to_one
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) : App.NamesOneToOne placed Session.names Target.impl :=
  App.names_one_to_one_holds placed noReplace

theorem names_one_to_one_rejects_stale :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.stale Session.names) Target.impl := by
  intro h
  have wf : Names.Wf [("y", "x")] := by simp [Names.Wf]
  have :=
    ((h App.placeNew App.placeNew_noReplace).1 [("y", "x")] wf "x" "y" "x").1 (by decide)
      (by decide)
  exact absurd this (by decide)

theorem names_one_to_one_rejects_reid :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.reid Session.names) Target.impl := by
  intro h
  have valid : Name.check "a" = some "a" :=
    (Name.check_eq_some_iff "a" "a").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have found : Names.resolve [] "a" = some "a" := by rw [Names.resolve_nil, valid]
  have moved :=
    ((h App.placeNew App.placeNew_noReplace).2.2.1 [] (by simp [Names.Wf]) "a" "b" "a" found
        (by decide) (by decide)).2.1
  have :
    (Names.Directory.reid Session.names).resolve
        ((Names.Directory.reid Session.names).rename [] "a" "b" "a") "b" =
      some "b" := by
    simp [Names.Directory.reid, Names.renameReid, Names.resolve]
  rw [this] at moved
  exact absurd moved (by decide)

theorem names_one_to_one_rejects_self :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.selfClaimed Session.names) Target.impl := by
  intro h
  have unnamed : Names.resolve [("x", "n")] "n" = none := by simp [Names.resolve, List.lookup_cons]
  have fresh : Names.Fresh ".a" := ⟨['a'], rfl, by simp, by decide⟩
  have :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.1 [("x", "n")] (by simp [Names.Wf]) "n" ".a"
        unnamed fresh (by decide)).2.1
  simp [Names.Directory.selfClaimed, Names.claimSelf, Names.resolve] at this

theorem names_one_to_one_rejects_bare :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.bare Session.names) Target.impl := by
  intro h
  rcases (h App.placeNew App.placeNew_noReplace).2.2.2.2.1 [] ".a" ".a" rfl with mem | checked
  · simp at mem
  · have := ((Name.check_eq_some_iff ".a" ".a").mp checked).2
    exact absurd this.2.2.2 (by decide)

theorem names_one_to_one_rejects_move :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.alwaysMoves Session.names) Target.impl := by
  intro h
  have := (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.1 false true false false
  simp [Names.Directory.alwaysMoves, Names.Rename.planOf] at this

theorem names_one_to_one_rejects_replace :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.replacing Session.names) Target.impl := by
  intro h
  have :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.1 .create .create
      (fun p => if p = "s" then some 0 else none) "s" "s" "d" 0
      (fun p =>
        if p = "d" then (if "s" = "s" then some 0 else none)
        else if p = "s" then none else (if p = "s" then some 0 else none))
      (by simp) rfl)
  simp [Names.Directory.replacing, Names.Call.run] at this

theorem names_one_to_one_rejects_keyed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.keysOnly Target.impl) := by
  intro h
  have :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.1 "a b" "a b").1.mpr
      ⟨rfl, .inl ((Name.kept_iff _).mp (by decide))⟩
  revert this
  decide

theorem names_one_to_one_rejects_any_name :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyKey Target.impl) := by
  intro h
  exact
    absurd (((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.1 "" "").mp rfl).2.1
      (by simp)

theorem names_one_to_one_rejects_any_target :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyTarget Target.impl) := by
  intro h
  have := (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.1 ""
  simp [Target.anyTarget, Remote.validOf] at this

theorem names_one_to_one_rejects_any_hosts :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.anyHosts Target.impl) := by
  intro h
  have twice :=
    (((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.1 ["a", "a"] ["a", "a"]).mp
        rfl).2.1
  simp at twice

theorem names_one_to_one_rejects_unguarded :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.unguarded Session.names) Target.impl := by
  intro h
  have valid : Name.check "a" = some "a" :=
    (Name.check_eq_some_iff "a" "a").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have shows :=
    ((h App.placeNew App.placeNew_noReplace).1 [("a", ".1")] (by simp [Names.Wf]) "a" "a" "a").2
  simp [Names.Directory.unguarded, Session.names, Names.resolve, Names.nameOf, valid] at shows

theorem names_one_to_one_rejects_entries_only :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.entriesOnly Session.names) Target.impl := by
  intro h
  have valid : Name.check "a" = some "a" :=
    (Name.check_eq_some_iff "a" "a").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have led : (Names.Directory.entriesOnly Session.names).resolve [] "a" = Name.check "a" :=
    (h App.placeNew App.placeNew_noReplace).2.1 "a"
  rw [valid] at led
  simp [Names.Directory.entriesOnly] at led

theorem names_one_to_one_rejects_kept_old :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.keepsOld Session.names) Target.impl := by
  intro h
  have kept :=
    ((h App.placeNew App.placeNew_noReplace).2.2.1 [("a", ".1")] (by simp [Names.Wf]) "a" "b" ".1"
        (by simp [Names.Directory.keepsOld, Session.names, Names.resolve]) (by decide)
        (by decide)).1
  simp [Names.Directory.keepsOld, Names.Wf] at kept

theorem names_one_to_one_rejects_dropped_id :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.dropsId Session.names) Target.impl := by
  intro h
  have valid : Name.check "z" = some "z" :=
    (Name.check_eq_some_iff "z" "z").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have moved :=
    ((h App.placeNew App.placeNew_noReplace).2.2.1 [("a", ".1"), ("z", "a")] (by simp [Names.Wf])
          "a" "b" ".1" (by simp [Names.Directory.dropsId, Session.names, Names.resolve]) (by decide)
          (by decide)).2.2.2
      "z" (by decide) (by decide)
  simp [Names.Directory.dropsId, Session.names, Names.resolve, List.lookup_cons, valid] at moved

theorem names_one_to_one_rejects_reserving :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.reserving Session.names) Target.impl := by
  intro h
  have unnamed : Names.resolve [("x", "n")] "n" = none := by simp [Names.resolve, List.lookup_cons]
  have fresh : Names.Fresh ".a" := ⟨['a'], rfl, by simp, by decide⟩
  have claimed :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.1 [("x", "n")] (by simp [Names.Wf]) "n" ".a"
        unnamed fresh (by decide)).1
  simp [Names.Directory.reserving, Names.Wf] at claimed

theorem names_one_to_one_rejects_evicting :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.evicting Session.names) Target.impl := by
  intro h
  have valid : Name.check "x" = some "x" :=
    (Name.check_eq_some_iff "x" "x").mpr
      ⟨rfl, by
        unfold Name.Valid; decide⟩
  have unnamed : Names.resolve [("x", "n")] "n" = none := by simp [Names.resolve, List.lookup_cons]
  have fresh : Names.Fresh ".a" := ⟨['a'], rfl, by simp, by decide⟩
  have claimed :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.1 [("x", "n")] (by simp [Names.Wf]) "n" ".a"
          unnamed fresh (by decide)).2.2
      "x" (by decide)
  simp [Names.Directory.evicting, Session.names, Names.resolve, valid] at claimed

theorem names_one_to_one_rejects_no_separator :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.noSeparator Target.impl) := by
  intro h
  have read :=
    (((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.1 "a" "a").2
        ((Name.kept_iff _).mp (by decide))).1
  simp [Target.noSeparator] at read

theorem names_one_to_one_rejects_reversed_rest :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.reversedRest Target.impl) := by
  intro h
  have read := (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.1 ["a", "x", "y"]
  simp [Target.reversedRest, Target.impl, Target.Remote.operand] at read

theorem names_one_to_one_rejects_unspelled :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.unspelled Session.names) Target.impl := by
  intro h
  have invalid : (Name.check "a b").isSome = false := by
    cases hc : Name.check "a b" with
    | none => rfl
    | some r =>
      exact
        absurd ((Name.check_eq_some_iff "a b" r).mp hc).2
          (by
            unfold Name.Valid; decide)
  have read :=
    (((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.1 "a b" "a b").2
        ((Name.kept_iff _).mp (by decide))).2
  simp [Names.Directory.unspelled, Session.names, Names.entryName, invalid] at read

theorem names_one_to_one_rejects_local_only :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.localOnly Target.impl) := by
  intro h
  exact
    Target.Remote.parseTarget_rejects_local_only
      ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.1 "work@dev")

theorem names_one_to_one_rejects_unchecked :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed Session.names (Target.unchecked Target.impl) := by
  intro h
  exact
    Target.Remote.parseTarget_rejects_unchecked
      ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.1 "")

theorem names_one_to_one_rejects_dashless :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.dashless Session.names) Target.impl :=
  fun h =>
  Names.dashless_misreads
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem names_one_to_one_rejects_prefixed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.prefixed Session.names) Target.impl :=
  fun h =>
  Names.prefixed_misreads
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem names_one_to_one_rejects_fresh_only :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.freshOnly Session.names) Target.impl :=
  fun h =>
  Names.freshOnly_misreads
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem names_one_to_one_rejects_newlined :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.newlined Session.names) Target.impl :=
  fun h =>
  Names.newlined_misreads
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem names_one_to_one_rejects_untrimmed :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.untrimmed Session.names) Target.impl :=
  fun h =>
  Names.untrimmed_misreads (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem names_one_to_one_rejects_keeps_bidi :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.keepsBidi Session.names) Target.impl := by
  intro h
  have kept :=
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 []
      [("a\u202Eb", ".1")]
  revert kept
  decide +kernel

theorem names_one_to_one_rejects_drops_migrated :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.dropsMigrated Session.names) Target.impl := by
  intro h
  have dropped :=
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 []
      [("a\u202Eb", ".1")]
  revert dropped
  decide +kernel

theorem names_one_to_one_rejects_takes_in_use :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.takesInUse Session.names) Target.impl := by
  intro h
  have taken :=
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 []
      [("a\u202Eb", ".1"), ("a_b", ".2")]
  revert taken
  decide +kernel

/-- A name of 111 `a`s, U+202E and the flag of France, which a title shows as `shownFlag`. -/
private def bidiFlag : String := String.ofList (List.replicate 111 'a' ++ ['\u202E', '🇫', '🇷'])

/-- `bidiFlag` as a title shows it, with `_` for U+202E: 120 bytes, more than
`Target.Name.maxBytes` leaves for `-2`, so that its second candidate cuts it. -/
private def shownFlag : String := String.ofList (List.replicate 111 'a' ++ ['_', '🇫', '🇷'])

private theorem shown_bidiFlag : Target.Name.shown bidiFlag = shownFlag := by
  rw [Target.Name.shown, bidiFlag, shownFlag, String.toList_ofList]
  exact congrArg String.ofList (by decide +kernel)

private theorem glyphs_shownFlag :
    Terminal.Vt.Ref.glyphsWithin Char.utf8Size 118 shownFlag.toList =
      List.replicate 111 'a' ++ ['_'] := by
  have len : (List.replicate 111 'a' ++ ['_', '🇫', '🇷']).length = 114 := by decide +kernel
  have long : Cut.Longest Char.utf8Size 118 (List.replicate 111 'a' ++ ['_', '🇫', '🇷']) 112 :=
    ⟨by omega, by decide +kernel, by decide +kernel, fun n above within fits => by
      rcases (by omega : n = 113 ∨ n = 114) with rfl | rfl
      · decide +kernel
      · exact absurd fits (by decide +kernel)⟩
  rw [shownFlag, String.toList_ofList, Cut.glyphsWithin_eq_take long]
  decide +kernel

private theorem candidate_bidiFlag_one : Names.candidate bidiFlag 1 = shownFlag := by
  rw [Names.candidate, ite_eq_left (by decide : 1 < 2), shown_bidiFlag]

private theorem candidate_bidiFlag_two :
    Names.candidate bidiFlag 2 =
      String.ofList (List.replicate 111 'a' ++ ['_']) ++ "-" ++ toString 2 := by
  rw [Names.candidate, ite_eq_right (by decide : ¬2 < 2), shown_bidiFlag,
    show Target.Name.maxBytes - 1 - (toString 2).length = 118 by decide +kernel, glyphs_shownFlag]

private theorem splitCandidate_bidiFlag_one : Names.splitCandidate bidiFlag 1 = shownFlag := by
  rw [Names.splitCandidate, ite_eq_left (by decide : 1 < 2), shown_bidiFlag]

private theorem splitCandidate_bidiFlag_two :
    Names.splitCandidate bidiFlag 2 =
      String.ofList (List.replicate 111 'a' ++ ['_', '🇫']) ++ "-" ++ toString 2 := by
  have len : (List.replicate 111 'a' ++ ['_', '🇫', '🇷']).length = 114 := by decide +kernel
  have most :
    ((List.range ((List.replicate 111 'a' ++ ['_', '🇫', '🇷']).length + 1)).filter fun n =>
            decide
              ((((List.replicate 111 'a' ++ ['_', '🇫', '🇷']).take n).map Char.utf8Size).sum ≤
                Target.Name.maxBytes - 1 - (toString 2).length)).foldl
        max 0 =
      113 := by
    refine
      Cut.foldl_max_eq (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by decide +kernel⟩)
        fun x mem => ?_
    obtain ⟨range, fits⟩ := List.mem_filter.mp mem
    have below := List.mem_range.mp range
    rcases (by omega : x ≤ 113 ∨ x = 114) with low | rfl
    · exact low
    · exact absurd fits (by decide +kernel)
  rw [Names.splitCandidate, ite_eq_right (by decide : ¬2 < 2), shown_bidiFlag, shownFlag,
    String.toList_ofList, most,
    show (List.replicate 111 'a' ++ ['_', '🇫', '🇷']).take 113 = List.replicate 111 'a' ++ ['_', '🇫']
      by decide +kernel]

private theorem holdsBidi_bidiFlag : Names.holdsBidi bidiFlag = true := by
  rw [Names.holdsBidi, bidiFlag, String.toList_ofList]
  decide +kernel

private theorem holdsBidi_shownFlag : Names.holdsBidi shownFlag = false := by
  rw [Names.holdsBidi, shownFlag, String.toList_ofList]
  decide +kernel

private theorem inUse_shownFlag :
    Names.inUse [] [(bidiFlag, ".1"), (shownFlag, ".2")] shownFlag = true := by decide +kernel

private theorem inUse_of_lookup {name : String}
    (other : ([(bidiFlag, ".1"), (shownFlag, ".2")] : Names.Table).lookup name = none) :
    Names.inUse [] [(bidiFlag, ".1"), (shownFlag, ".2")] name = false := by
  simp only [Names.inUse, other, List.contains_nil, Bool.and_false, Bool.or_false]
  rfl

private theorem range_three : List.range 3 = [0, 1, 2] := rfl

private theorem migrate_bidiFlag :
    Names.migrate [] [(bidiFlag, ".1"), (shownFlag, ".2")] =
      [(String.ofList (List.replicate 111 'a' ++ ['_']) ++ "-" ++ toString 2, ".1"),
        (shownFlag, ".2")] := by
  have free :
    Names.inUse [] [(bidiFlag, ".1"), (shownFlag, ".2")]
        (String.ofList (List.replicate 111 'a' ++ ['_']) ++ "-" ++ toString 2) =
      false :=
    inUse_of_lookup (by decide +kernel)
  simp only [Names.migrate, Names.migrateFrom, holdsBidi_bidiFlag, holdsBidi_shownFlag,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons, List.length_nil,
    Nat.reduceAdd, range_three, List.map_cons, List.map_nil, candidate_bidiFlag_one,
    candidate_bidiFlag_two, List.find?_cons, inUse_shownFlag, free, Bool.not_true, Bool.not_false,
    Option.getD_some, List.cons_append]

private theorem migrateSplitFrom_bidiFlag :
    Names.migrateSplitFrom [] [] [(bidiFlag, ".1"), (shownFlag, ".2")] =
      [(String.ofList (List.replicate 111 'a' ++ ['_', '🇫']) ++ "-" ++ toString 2, ".1"),
        (shownFlag, ".2")] := by
  have free :
    Names.inUse [] [(bidiFlag, ".1"), (shownFlag, ".2")]
        (String.ofList (List.replicate 111 'a' ++ ['_', '🇫']) ++ "-" ++ toString 2) =
      false :=
    inUse_of_lookup (by decide +kernel)
  simp only [Names.migrateSplitFrom, holdsBidi_bidiFlag, holdsBidi_shownFlag, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, range_three,
    List.map_cons, List.map_nil, splitCandidate_bidiFlag_one, splitCandidate_bidiFlag_two,
    List.find?_cons, inUse_shownFlag, free, Bool.not_true, Bool.not_false, Option.getD_some,
    List.cons_append]

theorem names_one_to_one_rejects_split :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.splitsMigrated Session.names) Target.impl := by
  intro h
  have split :=
    (h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 []
      [(bidiFlag, ".1"), (shownFlag, ".2")]
  simp only [Names.Directory.splitsMigrated, migrateSplitFrom_bidiFlag, migrate_bidiFlag] at split
  revert split
  decide +kernel

theorem names_one_to_one_rejects_headless :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          App.NamesOneToOne placed (Names.Directory.recordsHeadless Session.names) Target.impl := by
  intro h
  have read :=
    ((h App.placeNew App.placeNew_noReplace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 "a"
        (Or.inr
          (by
            unfold Name.Valid; decide))).1
  exact absurd read (by decide)

theorem one_owner (grant : Claim.State → Nat → Nat → Bool) (exclusive : Claim.Exclusive grant) :
    App.OneOwner grant Session.names Session.process Import.impl :=
  App.one_owner_holds grant exclusive

theorem one_owner_rejects_socket :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.socketOnly Session.names) Session.process
            Import.impl := by
  intro h
  let s1 : Claim.State := { Claim.initial with locks := Claim.put Claim.initial.locks 1 (some 1) }
  let s2 : Claim.State := { s1 with active := Claim.put s1.active 1 (some ⟨1, 3⟩) }
  let s3 : Claim.State := { s2 with locks := Claim.put s2.locks 2 (some 2) }
  let s4 : Claim.State := { s3 with locks := Claim.put s3.locks 3 (some 2) }
  let s5 : Claim.State := { s4 with active := Claim.put s4.active 2 (some ⟨2, 3⟩) }
  have reached : Claim.Reachable App.freeGrant (fun (socket _ : Bool) => socket) s5 :=
    ((((Claim.Reachable.initial.next (.acquire _ 1 1 rfl)).next (.enter _ 1 ⟨1, 3⟩ rfl rfl)).next
              (.acquire _ 2 2 rfl)).next
          (.acquire _ 2 3 rfl)).next
      (.enter _ 2 ⟨2, 3⟩ rfl rfl)
  have same :=
    (h _ App.freeGrant_exclusive).1 s5 reached 1 2 3 ⟨1, 3⟩ ⟨2, 3⟩ rfl rfl (.inr rfl) (.inr rfl)
  exact absurd same (by decide)

theorem one_owner_rejects_saved :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.ignoresSaved Session.process) Import.impl := by
  intro h
  have taken := (h _ App.freeGrant_exclusive).2.1.2.1 .nobody true none
  simp [Process.ignoresSaved, App.result_expected, Start.expected, Start.planOf] at taken

theorem one_owner_rejects_takes_ending :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.takesEnding Session.process) Import.impl := by
  intro h
  have taken := (h _ App.freeGrant_exclusive).2.1.2.1 .ended false none
  simp [Process.takesEnding, App.result_expected, Start.expected, Start.planOf] at taken

theorem one_owner_rejects_ending_runs :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.endingRuns Session.process) Import.impl := by
  intro h
  have taken := (h _ App.freeGrant_exclusive).2.1.2.1 .ended false none
  simp [Process.endingRuns, App.result_expected, Start.expected, Start.planOf] at taken

theorem one_owner_rejects_lost_live :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.lostIsLive Session.process) Import.impl := by
  intro h
  have heard := (h _ App.freeGrant_exclusive).2.1.1.1 .lost
  simp [Process.lostIsLive, Start.heardOf] at heard

theorem one_owner_rejects_busy_absent :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.busyAbsent Session.process) Import.impl := by
  intro h
  have unreached := (h _ App.freeGrant_exclusive).2.1.1.2 .busy
  simp [Process.busyAbsent, Start.unreachedOf] at unreached

theorem one_owner_rejects_busy_nobody :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.busyNobody Session.process) Import.impl := by
  intro h
  have heard := (h _ App.freeGrant_exclusive).2.1.1.1 .busy
  simp [Process.busyNobody, Start.heardOf] at heard

theorem one_owner_rejects_resumes_ending :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.resumesEnding Session.process) Import.impl := by
  intro h
  have resumed := (h _ App.freeGrant_exclusive).2.1.2.2 .ended true
  simp [Process.resumesEnding, App.resumePlan_resumeOf, Start.resumeOf, Start.planOf] at resumed

theorem one_owner_rejects_resumes_live :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.resumesLive Session.process) Import.impl := by
  intro h
  have resumed := (h _ App.freeGrant_exclusive).2.1.2.2 .live true
  simp [Process.resumesLive, App.resumePlan_resumeOf, Start.resumeOf, Start.planOf] at resumed

theorem one_owner_rejects_resumes_fresh :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.resumesFresh Session.process) Import.impl := by
  intro h
  have resumed := (h _ App.freeGrant_exclusive).2.1.2.2 .nobody false
  simp [Process.resumesFresh, App.resumePlan_resumeOf, Start.resumeOf, Start.planOf] at resumed

theorem one_owner_rejects_proceed :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.alwaysRuns Session.process) Import.impl := by
  intro h
  have taken : Start.Reachable (fun _ => true) Start.begins Start.answer _ :=
    .step .init (.commandTakes {} rfl rfl)
  have ran := Start.Reachable.step taken (.daemonDecides _ rfl rfl true true)
  exact
    absurd (((h _ App.freeGrant_exclusive).2.2.1 _ ran).2.1 (by simp [Start.answer_command]))
      (by decide)

theorem one_owner_rejects_never_runs :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverRuns Session.process) Import.impl := by
  intro h
  have taken : Start.Reachable (fun _ => false) Start.begins Start.answer _ :=
    .step .init (.daemonTakes {} rfl)
  obtain ⟨_, step, -, runs⟩ := ((h _ App.freeGrant_exclusive).2.2.1 _ taken).2.2 rfl rfl true
  cases step with
  | daemonTakes free => simp at free
  | daemonDecides => simp [Process.neverRuns] at runs
  | commandTakes free => simp at free
  | commandGoes free => simp at free
  | commandAnswers _ decided => simp at decided
  | commandGivesUp => simp at runs

theorem one_owner_rejects_started :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.claimsStarted Session.process) Import.impl := by
  intro h
  have taken : Start.Reachable Start.proceeds Start.begins (fun _ _ => .started) _ :=
    .step .init (.commandTakes {} rfl rfl)
  exact absurd (((h _ App.freeGrant_exclusive).2.2.1 _ taken).1 rfl) (by decide)

theorem one_owner_rejects_awaits_save :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.awaitsSave Session.process) Import.impl := by
  intro h
  have taken : Start.Reachable Start.proceeds (fun saved => saved) Start.answer _ :=
    .step .init (.daemonTakes {} rfl)
  obtain ⟨_, step, unsaved, runs⟩ := ((h _ App.freeGrant_exclusive).2.2.1 _ taken).2.2 rfl rfl false
  cases step with
  | daemonTakes free => simp at free
  | daemonDecides _ _ saved =>
    change saved = false at unsaved
    simp [unsaved, Process.awaitsSave] at runs
  | commandTakes free => simp at free
  | commandGoes free => simp at free
  | commandAnswers _ decided => simp at decided
  | commandGivesUp => simp at runs

theorem one_owner_rejects_never_begins :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverBegins Session.process) Import.impl := by
  intro h
  have taken : Start.Reachable Start.proceeds (fun _ => false) Start.answer _ :=
    .step .init (.daemonTakes {} rfl)
  obtain ⟨_, step, -, runs⟩ := ((h _ App.freeGrant_exclusive).2.2.1 _ taken).2.2 rfl rfl true
  cases step with
  | daemonTakes free => simp at free
  | daemonDecides => simp [Process.neverBegins] at runs
  | commandTakes free => simp at free
  | commandGoes free => simp at free
  | commandAnswers _ decided => simp at decided
  | commandGivesUp => simp at runs

theorem one_owner_rejects_denying_untold :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.deniesUntold Session.process) Import.impl := by
  intro h
  have taken :
    Start.Reachable Start.proceeds Start.begins (Process.deniesUntold Session.process).answer _ :=
    .step .init (.daemonTakes {} rfl)
  have gaveUp := Start.Reachable.step taken (.commandGivesUp _ rfl rfl)
  have ran := Start.Reachable.step gaveUp (.daemonDecides _ rfl rfl true true)
  exact absurd (((h _ App.freeGrant_exclusive).2.2.1 _ ran).2.1 rfl) (by decide)

theorem one_owner_rejects_never_tells :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names (Process.neverTells Session.process) Import.impl := by
  intro h
  exact absurd ((h _ App.freeGrant_exclusive).2.2.2.1 true (some false) rfl).1 (by decide)

theorem one_owner_rejects_never :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names Session.process
            (Import.Importer.listsNothing Import.impl) := by
  intro h
  have offered :=
    (h _ App.freeGrant_exclusive).2.2.2.2.1 ⟨[], [], [], [], [], []⟩
      [{ name := "a", dir := "", line := 0 }]
  simp [Session.Records.holds, Import.Importer.listsNothing] at offered

theorem one_owner_rejects_overwrite :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant Session.names Session.process
            (Import.Importer.overwrites Import.impl) := by
  intro h
  have written :=
    (h _ App.freeGrant_exclusive).2.2.2.2.2.1 ⟨["a"], [], [], [], [], []⟩
      { name := "a", dir := "", line := 0 } none
  simp [Session.Records.holds, Import.Importer.overwrites] at written

theorem one_owner_rejects_kept :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.keepsLocks Session.names) Session.process
            Import.impl := by
  intro h
  have kept :=
    congrArg Session.Records.locks
      ((h _ App.freeGrant_exclusive).2.2.2.2.2.2.1
        { sockets := [], checkpoints := [], endings := [], locks := ["a"] } "a")
  simp [Names.Directory.keepsLocks, Session.Locks.releaseOf, Session.Records.holds] at kept

theorem one_owner_rejects_never_enters :
    ¬∀ (grant : Claim.State → Nat → Nat → Bool),
        Claim.Exclusive grant →
          App.OneOwner grant (Names.Directory.neverEnters Session.names) Session.process
            Import.impl := by
  intro h
  have entered := (h _ App.freeGrant_exclusive).2.2.2.2.2.2.2 true true
  simp [Names.Directory.neverEnters, Session.Claim.entersOf] at entered

theorem files_outlast_cleaners (removes : Nat → Cleaner.Entry → Bool)
    (ages : Cleaner.Ages removes) : Refresh.Outlasts removes Session.process :=
  Refresh.outlasts_holds removes ages

theorem files_outlast_cleaners_rejects_unrefreshed :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes → Refresh.Outlasts removes (Process.unrefreshed Session.process) := by
  intro h
  have kept :=
    (h (fun now e => decide (e.newest + Cleaner.leastAge ≤ now))
          (fun _ _ aged => .inr (of_decide_eq_true aged))).2.2.2
      Cleaner.leastAge { newest := 0, emptyDirectory := false } rfl
      (by simp [Process.unrefreshed, Cleaner.leastAge])
  simp [Cleaner.leastAge] at kept

theorem files_outlast_cleaners_rejects_never :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes →
          Refresh.Outlasts removes (Process.neverRefreshes Session.process) := by
  intro h
  have due := (h (fun _ _ => false) (fun _ _ removed => absurd removed (by simp))).2.1 none 0
  simp [Process.neverRefreshes, Refresh.dueOf] at due

theorem files_outlast_cleaners_rejects_sleeps_past :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes →
          Refresh.Outlasts removes (Process.sleepsPastRefresh Session.process) := by
  intro h
  have waits :=
    (h (fun _ _ => false) (fun _ _ removed => absurd removed (by simp))).2.2.1 0 0
      [0 + (Process.sleepsPastRefresh Session.process).refreshMs] (List.mem_singleton_self _)
  simp [Process.sleepsPastRefresh] at waits

theorem files_outlast_cleaners_rejects_locks_only :
    ¬∀ (removes : Nat → Cleaner.Entry → Bool),
        Cleaner.Ages removes →
          Refresh.Outlasts removes (Process.refreshesLocksOnly Session.process) := by
  intro h
  have files := (h (fun _ _ => false) (fun _ _ removed => absurd removed (by simp))).1 "" "" ""
  simp [Process.refreshesLocksOnly, Refresh.filesOf] at files

theorem state_moves_whole : Migrate.MovesWhole Session.names.relocate := Migrate.plan_movesWhole

theorem state_moves_whole_rejects_held :
    ¬Migrate.MovesWhole (Names.Directory.movesHeld Session.names).relocate := by
  intro h
  have stays :=
    (h [⟨"x", [], [⟨"", "x.ckpt"⟩], [], true⟩] ⟨[], [], []⟩ (by decide) (by decide)).1
      ⟨"x", [], [⟨"", "x.ckpt"⟩], [], true⟩ (List.mem_singleton_self _) rfl ⟨"", "x.ckpt"⟩
      (by decide)
  have moves :=
    ((state_moves_whole [⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[], [], []⟩ (by decide)
              (by decide)).2.2.2.1
          ⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩ (List.mem_singleton_self _) rfl (by decide)
          (by decide)).1
      ⟨"", "x.ckpt"⟩ (by decide)
  exact stays.1 (List.count_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one moves.1.symm))

theorem state_moves_whole_rejects_overwrites :
    ¬Migrate.MovesWhole (Names.Directory.overwrites Session.names).relocate := by
  intro h
  have stays :=
    (h [⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[⟨"", "x.ckpt"⟩], [], []⟩ (by decide)
          (by decide)).2.2.1
      ⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩ (List.mem_singleton_self _) rfl (by decide) (by decide)
      ⟨"", "x.ckpt"⟩ (by decide)
  have moves :=
    ((state_moves_whole [⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[], [], []⟩ (by decide)
              (by decide)).2.2.2.1
          ⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩ (List.mem_singleton_self _) rfl (by decide)
          (by decide)).1
      ⟨"", "x.ckpt"⟩ (by decide)
  exact stays.1 (List.count_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one moves.1.symm))

theorem state_moves_whole_rejects_removed_records :
    ¬Migrate.MovesWhole (Names.Directory.removesRecords Session.names).relocate := by
  intro h
  have stays :=
    (h [⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[⟨"", "x.ckpt"⟩], [], []⟩ (by decide)
          (by decide)).2.2.1
      ⟨"x", [], [⟨"", "x.ckpt"⟩], [], false⟩ (List.mem_singleton_self _) rfl (by decide) (by decide)
      ⟨"", "x.ckpt"⟩ (by decide)
  exact stays.2 (List.mem_append_right _ (by decide))

theorem state_moves_whole_rejects_left_behind :
    ¬Migrate.MovesWhole (Names.Directory.leavesBehind Session.names).relocate := by
  intro h
  have named :=
    ((h [⟨"x", ["x"], [⟨"logs", "x.log"⟩], [], false⟩] ⟨[], [], []⟩ (by decide) (by decide)).2.2.2.1
          ⟨"x", ["x"], [⟨"logs", "x.log"⟩], [], false⟩ (List.mem_singleton_self _) rfl (by decide)
          (by decide)).2
      "x" (List.mem_singleton_self _)
  simp [Names.Directory.leavesBehind] at named

theorem state_moves_whole_rejects_strands :
    ¬Migrate.MovesWhole (Names.Directory.strands Session.names).relocate := by
  intro h
  have moves :=
    ((h [⟨"x", ["x"], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[], ["y"], ["x"]⟩ (by decide)
              (by decide)).2.2.2.1
          ⟨"x", ["x"], [⟨"", "x.ckpt"⟩], [], false⟩ (List.mem_singleton_self _) rfl (by decide)
          (by decide)).1
      ⟨"", "x.ckpt"⟩ (by decide)
  obtain ⟨_, _, kept, _⟩ :=
    (state_moves_whole
          (([⟨"x", ["x"], [⟨"", "x.ckpt"⟩], [], false⟩] : List Migrate.Group).filter fun g =>
            !g.names.any (Migrate.Target.taken ⟨[], ["y"], ["x"]⟩).contains)
          ⟨[], ["y"], ["x"]⟩ (by decide) (by decide)).2.2.2.2.1
      ⟨"", "x.ckpt"⟩ (List.count_pos_iff.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one moves.1.symm))
  have empty :
    ([⟨"x", ["x"], [⟨"", "x.ckpt"⟩], [], false⟩] : List Migrate.Group).filter
        (fun g => !g.names.any (Migrate.Target.taken ⟨[], ["y"], ["x"]⟩).contains) =
      [] := by
    decide
  rw [empty] at kept
  cases kept

private theorem assigns_second {ids taken : List String} {name new one two : String}
    (named : Names.candidate name 1 = one) (second : Names.candidate name 2 = two)
    (used : one ∈ taken ++ ids.filter (· != name)) (free : two ∉ taken ++ ids.filter (· != name))
    (h : Migrate.Assigns ids taken [(name, new)]) : new = two := by
  obtain ⟨⟨k, hk, e, fresh, before⟩, -⟩ := h
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | h3
  · rw [e, named] at fresh
    exact absurd used fresh
  · exact e.trans second
  · rw [← second] at free
    exact absurd (before 2 (by omega) (by omega)) free

theorem state_moves_whole_rejects_split :
    ¬Migrate.MovesWhole (Names.Directory.splitsMoved Session.names).relocate := by
  intro h
  have fst :
    (Session.names.relocate [⟨"x", [bidiFlag], [⟨"", "x.ckpt"⟩], [], false⟩]
            ⟨[], [], [shownFlag]⟩).names.map
        Prod.fst =
      [bidiFlag] := by
    rw [show Session.names.relocate = Migrate.plan from rfl, Migrate.plan_names_fst]
    decide +kernel
  obtain ⟨⟨q1, q2⟩, hq, hq1⟩ := List.map_eq_singleton_iff.mp fst
  simp only at hq1
  subst hq1
  have real :=
    (state_moves_whole [⟨"x", [bidiFlag], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[], [], [shownFlag]⟩
        (by decide) (by decide)).2.2.2.2.2.2.1
  rw [hq] at real
  have given :=
    assigns_second candidate_bidiFlag_one candidate_bidiFlag_two (by decide +kernel)
      (by decide +kernel) real
  subst given
  have wrong :=
    (h [⟨"x", [bidiFlag], [⟨"", "x.ckpt"⟩], [], false⟩] ⟨[], [], [shownFlag]⟩ (by decide)
        (by decide)).2.2.2.2.2.2.1
  change
    Migrate.Assigns _ _
      ((Session.names.relocate _ _).names.map fun p =>
        (p.1, if p.2 = Names.candidate p.1 2 then Names.splitCandidate p.1 2 else p.2)) at wrong
  rw [hq] at wrong
  simp only [List.map_cons, List.map_nil] at wrong
  rw [candidate_bidiFlag_two, splitCandidate_bidiFlag_two] at wrong
  exact
    absurd
      (assigns_second candidate_bidiFlag_one candidate_bidiFlag_two (by decide +kernel)
        (by decide +kernel) wrong)
      (by decide +kernel)

theorem records_named : Names.RecordsNamed Session.names := by
  refine
    ⟨fun t wf id => ⟨fun h => ?_, fun ⟨name, h⟩ => ?_⟩, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ held => by cases held <;> rfl, fun _ _ _ => rfl,
      fun _ held _ => by cases held <;> rfl, fun _ => rfl, Names.writesOf_same,
      Names.writesOf_after⟩
  · rw [names_resolve]
    by_cases entry : t.any (·.2 == id) = true
    · obtain ⟨⟨n, i⟩, mem, eq⟩ := List.any_eq_true.mp entry
      obtain rfl : i = id := by simpa using eq
      exact ⟨n, by simp [Names.resolve, Names.lookup_of_mem wf.1 mem]⟩
    · have key : decide (Name.Valid id) = true ∧ t.any (·.1 == id) = false := by
        simpa [Names.named, entry] using h
      have absent : t.lookup id = none :=
        Names.lookup_of_none fun e he heq => by
          have := List.any_eq_false.mp key.2 e he
          simp_all
      have valid : (Name.check id).isSome = true :=
        (Name.check_isSome_iff id).mpr (of_decide_eq_true key.1)
      have bare : ((Name.check id).isSome && !t.any (·.2 == id)) = true := by
        rw [valid, Bool.eq_false_iff.mpr entry]
        rfl
      refine ⟨id, ?_⟩
      unfold Names.resolve
      rw [absent]
      exact ite_eq_left bare
  · rw [names_resolve] at h
    unfold Names.resolve at h
    cases found : t.lookup name with
    | some i =>
      rw [found] at h
      cases h
      simp only [Names.named, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inl ⟨_, Names.lookup_mem found, rfl⟩
    | none =>
      rw [found] at h
      dsimp only at h
      by_cases bare : ((Name.check name).isSome && !t.any (·.2 == name)) = true
      · rw [ite_eq_left bare] at h
        rw [← Option.some.inj h]
        rw [Bool.and_eq_true] at bare
        have valid := (Name.check_isSome_iff name).mp bare.1
        have unnamed : t.any (·.1 == name) = false :=
          List.any_eq_false.mpr fun e he heq => Names.lookup_none found e he (by simpa using heq)
        simp [Names.named, valid, unnamed]
      · rw [ite_eq_right bare] at h
        cases h

theorem records_named_rejects_kept :
    ¬Names.RecordsNamed (Names.Directory.sweepsNothing Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] [] [("logs", .found [".0.log"])] []) (by decide)

theorem records_named_rejects_held :
    ¬Names.RecordsNamed (Names.Directory.sweepsHeld Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [".0"] [] [("logs", .found [".0.log"])] []) (by decide)

theorem records_named_rejects_keys :
    ¬Names.RecordsNamed (Names.Directory.sweepsKeys Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] [] [("", .found ["k.end"])] []) (by decide)

theorem records_named_rejects_shadowed :
    ¬Names.RecordsNamed (Names.Directory.keepsShadowed Session.names) := by
  intro h
  exact
    absurd (h.2.1 (.found [("k", .found [46, 48])]) [] [] [("logs", .found ["k.log"])] [])
      (by decide +kernel)

theorem records_named_rejects_entered :
    ¬Names.RecordsNamed (Names.Directory.sweepsEntered Session.names) := by
  intro h
  exact
    absurd (h.2.1 (.found [("a", .found [46, 48])]) [] [] [("", .found [".0.end"])] []) (by decide)

theorem records_named_rejects_strays :
    ¬Names.RecordsNamed (Names.Directory.sweepsStrays Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] [] [("logs", .found ["notes"])] []) (by decide)

theorem records_named_rejects_logs :
    ¬Names.RecordsNamed (Names.Directory.keepsLogs Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] [] [("logs", .found [".0.log"])] []) (by decide)

theorem records_named_rejects_replaced :
    ¬Names.RecordsNamed (Names.Directory.keepsReplaced Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] ["k"] [("", .found ["k.end"])] []) (by decide)

theorem records_named_rejects_entries_only :
    ¬Names.RecordsNamed (Names.Directory.entriesOnly Session.names) := by
  intro h
  obtain ⟨name, found⟩ := (h.1 [] (by simp [Names.Wf]) "k").mp (by decide)
  simp [Names.Directory.entriesOnly] at found

theorem records_named_rejects_unread :
    ¬Names.RecordsNamed (Names.Directory.sweepsUnread Session.names) := by
  intro h
  exact
    absurd (h.2.1 (.found [("k", .failed "")]) [] [] [("logs", .found [".0.log"])] []) (by decide)

theorem records_named_rejects_unlisted :
    ¬Names.RecordsNamed (Names.Directory.sweepsUnlisted Session.names) := by
  intro h
  exact
    absurd (h.2.1 (.found []) [] [".0"] [("", .found [".0.end"]), ("logs", .failed "")] [])
      (by decide)

theorem records_named_rejects_orphans :
    ¬Names.RecordsNamed (Names.Directory.sweepsOrphans Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] [] [("", .found [".0.end"])] []) (by decide)

theorem records_named_rejects_untold :
    ¬Names.RecordsNamed (Names.Directory.tellsNoOrphans Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.1 (.found []) [] [("", .found [".0.end", ".0.name"])] [(⟨"", ".0.name"⟩, .failed "")])
      (by decide)

theorem records_named_rejects_unlinked :
    ¬Names.RecordsNamed (Names.Directory.relinksNothing Session.names) := by
  intro h
  exact absurd (h.2.2.2.1 (.found []) [] [("", .found [".0.end"])] []) (by decide +kernel)

theorem records_named_rejects_relinked_taken :
    ¬Names.RecordsNamed (Names.Directory.relinksTaken Session.names) := by
  intro h
  exact
    absurd (h.2.2.2.1 (.found [("0", .found [46, 49])]) [] [("", .found [".0.end"])] [])
      (by decide +kernel)

theorem records_named_rejects_relinked_unkept :
    ¬Names.RecordsNamed (Names.Directory.relinksUnkept Session.names) := by
  intro h
  exact absurd (h.2.2.2.1 (.found []) [] [(".locks", .found [".0.lock"])] []) (by decide +kernel)

theorem records_named_rejects_dismissed :
    ¬Names.RecordsNamed (Names.Directory.keepsDismissed Session.names) := by
  intro h
  exact
    absurd
      (h.2.1 (.found []) [] [] [("", .found [".0.end"])]
        [(⟨"", ".0.end"⟩, .found [76, 78, 71, 69, 1, 3])])
      (by decide +kernel)

theorem records_named_rejects_ended :
    ¬Names.RecordsNamed (Names.Directory.dropsEnded Session.names) := by
  intro h
  exact absurd (h.2.1 (.found []) [] [] [("", .found [".0.end"])] []) (by decide)

theorem records_named_rejects_unrecorded :
    ¬Names.RecordsNamed (Names.Directory.writesNoRecords Session.names) := by
  intro h
  exact
    absurd (h.2.2.2.2.1 (.found [("k", .found [46, 48])]) [] [("", .found [".0.end"])] [])
      (by decide +kernel)

theorem records_named_rejects_carried :
    ¬Names.RecordsNamed (Names.Directory.shadowsCarried Session.names) := by
  intro h
  exact
    absurd
      (h.2.1 (.found []) [] [] [("", .found ["k.name"]), ("logs", .found ["k.log"])]
        [(⟨"", "k.name"⟩, .found [76, 78, 71, 78, 1, 97])])
      (by decide +kernel)

theorem records_named_rejects_unread_records :
    ¬Names.RecordsNamed (Names.Directory.sweepsUnreadRecords Session.names) := by
  intro h
  exact
    absurd (h.2.1 (.found []) [] [] [("", .found [".0.name"])] [(⟨"", ".0.name"⟩, .failed "")])
      (by decide)

theorem records_named_rejects_taken_keys :
    ¬Names.RecordsNamed (Names.Directory.sweepsTakenKeys Session.names) := by
  intro h
  exact
    absurd (h.2.1 (.found [("k", .found [46, 48])]) [] [] [("", .found ["k.end"])] []) (by decide)

theorem records_named_rejects_digits :
    ¬Names.RecordsNamed (Names.Directory.relinksDigits Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.1 (.found []) [] [("", .found ["bar.end", "bar.name"])]
        [(⟨"", "bar.name"⟩, .found [0])])
      (by decide +kernel)

theorem records_named_rejects_around_renamed :
    ¬Names.RecordsNamed (Names.Directory.relinksAroundRenamed Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.1 (.found []) [] [("", .found [".0.end", ".0.name", "k.name"])]
        [(⟨"", ".0.name"⟩, .found [76, 78, 71, 78, 1, 107]),
          (⟨"", "k.name"⟩, .found [76, 78, 71, 78, 1, 109])])
      (by decide +kernel)

/-- The name record of the fresh ID `.0` is a file whose name ends with `.name`. -/
private theorem dot_name_ends : ".0.name".endsWith ".name" = true := by
  rw [String.endsWith_eq_endsWith_toSlice]
  exact
    String.Slice.endsWith_string_iff.mpr
      (by
        rw [String.copy_toSlice]; exact ⟨['.', '0'], by decide +kernel⟩)

/-- A wrong sweep's reads take a name record whose bytes hold no name for one whose read failed. -/
private theorem undecodable_failed_name :
    Names.undecodableFailed [(⟨"", ".0.name"⟩, .found [0])] = [(⟨"", ".0.name"⟩, .failed "")] := by
  have hc : Names.Carried.of (.found [0]) = .undecodable := by decide +kernel
  unfold Names.undecodableFailed
  simp [dot_name_ends, hc]

theorem records_named_rejects_undecodable :
    ¬Names.RecordsNamed (Names.Directory.strandsUndecodable Session.names) := by
  intro h
  have e :=
    h.2.2.2.1 (.found []) [] [("", .found [".0.end", ".0.name"])] [(⟨"", ".0.name"⟩, .found [0])]
  change
    Session.names.relinks (.found []) [] [("", .found [".0.end", ".0.name"])]
        (Names.undecodableFailed [(⟨"", ".0.name"⟩, .found [0])]) =
      _ at e
  rw [undecodable_failed_name] at e
  exact absurd e (by decide +kernel)

theorem records_named_rejects_newer :
    ¬Names.RecordsNamed (Names.Directory.relinksNewer Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.1 (.found []) [] [("", .found [".0.end", ".0.name"])]
        [(⟨"", ".0.name"⟩, .failed "")])
      (by decide +kernel)

theorem records_named_rejects_over_newer :
    ¬Names.RecordsNamed (Names.Directory.recordsOverNewer Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.1 (.found [("k", .found [46, 48])]) [] [("", .found [".0.end", ".0.name"])]
        [(⟨"", ".0.name"⟩, .failed "")])
      (by decide +kernel)

theorem records_named_rejects_unmigrated :
    ¬Names.RecordsNamed (Names.Directory.recordsUnmigrated Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.1 (.found [(Names.entryFile "a\u202E", .found [46, 48])]) []
        [("", .found [".0.end"])] [])
      (by decide +kernel)

theorem records_named_rejects_unlocked :
    ¬Names.RecordsNamed (Names.Directory.writesUnlocked Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.1 { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] }
        none)
      (by decide +kernel)

theorem records_named_rejects_past_deadline :
    ¬Names.RecordsNamed (Names.Directory.writesPastDeadline Session.names) := by
  intro h
  exact absurd (h.2.2.2.2.2.2.1 0 Names.lockWaitMs [.remove ".0"]) (by decide)

theorem records_named_rejects_lock_wait :
    ¬Names.RecordsNamed (Names.Directory.writesToLockWait Session.names) := by
  intro h
  exact absurd (h.2.2.2.2.2.2.1 0 Names.sweepMs [.remove ".0"]) (by decide)

theorem records_named_rejects_first_look :
    ¬Names.RecordsNamed (Names.Directory.tellsFirstLook Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.1 { read := .found [], listing := [("", .found [".0.end"])], contents := [] }
        none [])
      (by decide +kernel)

theorem records_named_rejects_untold_failures :
    ¬Names.RecordsNamed (Names.Directory.tellsNoFailures Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.1
        { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] }
        (some { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] })
        [.failed ""])
      (by decide +kernel)

theorem records_named_rejects_untold_left :
    ¬Names.RecordsNamed (Names.Directory.tellsNoneLeft Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.1
        { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] }
        (some { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] }) [])
      (by decide +kernel)

theorem records_named_rejects_told_yielded :
    ¬Names.RecordsNamed (Names.Directory.tellsYielded Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.2.2.2.2.1
        { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] }
        (some { read := .found [], listing := [("logs", .found [".0.log"])], contents := [] })
        [.yielded])
      (by decide +kernel)

theorem records_named_rejects_listing_order :
    ¬Names.RecordsNamed (Names.Directory.relinksInListingOrder Session.names) := by
  intro h
  have same :
    Names.Listing.Same [("", .found [".1.end", ".0.end"])] [("", .found [".0.end", ".1.end"])] :=
    List.Perm.swap _ _ _
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.2.1
        { read := .found [], listing := [("", .found [".1.end", ".0.end"])], contents := [] }
        [("", .found [".0.end", ".1.end"])] same)
      (by decide +kernel)

theorem records_named_rejects_uncut :
    ¬Names.RecordsNamed (Names.Directory.relinksUncut Session.names) := by
  intro h
  exact
    absurd
      (h.2.2.2.1 (.found []) []
        [("", .found [String.ofList ('.' :: List.replicate 81 '0') ++ ".end"])] [])
      (by decide +kernel)

theorem records_named_rejects_each_entry :
    ¬Names.RecordsNamed (Names.Directory.recordsEachEntry Session.names) := by
  intro h
  have h0 :
    (Names.wholeOf Session.names.entryName Session.names.idOf
          (.found [("a", .found [46, 48]), ("b", .found [46, 48])])).toOption =
      some [("a", ".0"), ("b", ".0")] := by
    decide +kernel
  exact
    absurd
      (h.2.2.2.2.2.2.2.2.2.2
        { read := .found [("a", .found [46, 48]), ("b", .found [46, 48])],
          listing := [("", .found [".0.end"])], contents := [] }
        fun t ht => by
        cases (congrArg Except.toOption ht).symm.trans h0
        decide +kernel)
      (by decide +kernel)

theorem records_named_rejects_record_ids :
    ¬Names.RecordsNamed (Names.Directory.migratesOverRecords Session.names) := by
  intro h
  exact absurd (h.2.2.2.2.2.2.2.2.1 [⟨".locks", ".0.lock"⟩]) (by decide)

theorem entries_recorded : Names.EntriesRecorded Session.names := fun _ _ _ => rfl

theorem entries_recorded_rejects_kept :
    ¬Names.EntriesRecorded (Names.Directory.prunesNothing Session.names) := by
  intro h
  exact absurd (h (.found [("k", .found [46, 48])]) [] []) (by decide)

theorem entries_recorded_rejects_held :
    ¬Names.EntriesRecorded (Names.Directory.prunesHeld Session.names) := by
  intro h
  exact absurd (h (.found [("k", .found [46, 48])]) [".0"] []) (by decide)

theorem entries_recorded_rejects_recorded :
    ¬Names.EntriesRecorded (Names.Directory.prunesRecorded Session.names) := by
  intro h
  exact absurd (h (.found [("k", .found [46, 48])]) [] [("", .found [".0.end"])]) (by decide)

theorem entries_recorded_rejects_files :
    ¬Names.EntriesRecorded (Names.Directory.keepsOnFiles Session.names) := by
  intro h
  exact
    absurd
      (h (.found [("k", .found [46, 48])]) []
        [("", .found [".0.lock"]), (".locks", .found [".0.lock", ".0.daemon"]),
          ("logs", .found [".0.log"])])
      (by decide)

theorem entries_recorded_rejects_by_name :
    ¬Names.EntriesRecorded (Names.Directory.prunesByName Session.names) := by
  intro h
  exact absurd (h (.found [("k", .found [46, 48])]) [".0"] []) (by decide)

theorem entries_recorded_rejects_unread :
    ¬Names.EntriesRecorded (Names.Directory.prunesUnread Session.names) := by
  intro h
  exact absurd (h (.found [("k", .failed ""), ("j", .found [46, 49])]) [] []) (by decide)

theorem entries_recorded_rejects_unlisted :
    ¬Names.EntriesRecorded (Names.Directory.prunesUnlisted Session.names) := by
  intro h
  exact absurd (h (.found [("k", .found [46, 48])]) [] [("", .failed "")]) (by decide)

theorem entries_durable
    (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray)
    (durable : Os.Place.Durable afterCrash) : Names.EntriesDurable Session.names afterCrash :=
  ⟨rfl, durable⟩

/-- A crash that keeps a change only once its bytes and its directory both reached the device,
which `Os.Place.Durable` allows: an entry's kill needs one. -/
private theorem keeps_flushed :
    Os.Place.Durable fun (flushes : Os.Place.Flushes) (old new : Option ByteArray) =>
      if flushes.bytes && flushes.directory then new else old := fun _ _ =>
  rfl

theorem entries_durable_rejects_unflushed :
    ¬∀ (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray),
        Os.Place.Durable afterCrash →
          Names.EntriesDurable (Names.Directory.linksUnflushed Session.names) afterCrash := by
  intro h
  have kept := (h _ keeps_flushed).2 none (some ByteArray.empty)
  simp [Names.Directory.linksUnflushed] at kept

theorem entries_durable_rejects_dir_unflushed :
    ¬∀ (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray),
        Os.Place.Durable afterCrash →
          Names.EntriesDurable (Names.Directory.dirUnflushed Session.names) afterCrash := by
  intro h
  have kept := (h _ keeps_flushed).2 none (some ByteArray.empty)
  simp [Names.Directory.dirUnflushed] at kept

theorem entries_durable_rejects_unreplaced :
    ¬∀ (afterCrash : Os.Place.Flushes → Option ByteArray → Option ByteArray → Option ByteArray),
        Os.Place.Durable afterCrash →
          Names.EntriesDurable (Names.Directory.recordsUnreplaced Session.names) afterCrash := by
  intro h
  exact absurd (h _ keeps_flushed).1 (by decide)

theorem listings_keep (listed : List String → Os.Found (List String))
    (whole : Os.Dir.Whole listed) : Names.ListingsKeep Session.names listed :=
  Names.listings_keep_names whole

/-- A listing that fails for the directory that holds `bad` and finds what every other holds,
which `Os.Dir.Whole` allows: a listing's kill needs one. -/
private theorem whole_failing (bad : List String) :
    Os.Dir.Whole fun held => if held = bad then .failed "" else .found held := by
  intro held
  dsimp only
  by_cases hb : held = bad
  · rw [ite_eq_left hb]
    exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩
  · rw [ite_eq_right hb]
    refine ⟨fun names h name hn => ?_, fun h => (nomatch h)⟩
    cases h
    exact hn

theorem listings_keep_rejects_unlisted :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.sweepsUnlisted Session.names) listed := by
  intro h
  exact
    ((h _ (whole_failing [".0.end"])).1 [("", [".0.end"]), ("logs", [".0.log"])] []
          (fun _ => .missing) [] [] [".0.end"] ".0" List.mem_cons_self
          (.inr ⟨List.mem_cons_self, fun _ hb => by cases hb⟩)).1
      ⟨"logs", ".0.log"⟩ (by decide) (by decide)

theorem listings_keep_rejects_prune_unlisted :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.prunesUnlisted Session.names) listed := by
  intro h
  exact
    ((h _ (whole_failing [".0.end"])).1 [("", [".0.end"])] ["k"] (fun _ => .found [46, 48]) [] []
          [".0.end"] ".0" List.mem_cons_self (.inr ⟨List.mem_cons_self, fun _ hb => by cases hb⟩)).2
      ("k", ".0") (by decide) rfl

theorem listings_keep_rejects_unread :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.sweepsUnread Session.names) listed := by
  intro h
  exact
    ((h _ (whole_failing ["k"])).2 [("logs", [".0.log"])] ["k"] (fun _ => .found [46, 48]) [] [] "k"
          "k" [46, 48] ".0" List.mem_cons_self (by decide) rfl (by decide)).1
      ⟨"logs", ".0.log"⟩ (by decide) (by decide)

theorem listings_keep_rejects_relinks_unread :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.relinksUnread Session.names) listed := by
  intro h
  exact
    ((h _ (whole_failing ["k"])).2 [("", [".0.end"])] ["k"] (fun _ => .found [46, 48]) [] [] "k" "k"
          [46, 48] ".0" List.mem_cons_self (by decide) rfl (by decide)).2
      ("0", ".0") (by decide +kernel) rfl

theorem listings_keep_rejects_orphans :
    ¬∀ (listed : List String → Os.Found (List String)),
        Os.Dir.Whole listed →
          Names.ListingsKeep (Names.Directory.sweepsOrphans Session.names) listed := by
  intro h
  exact
    ((h _ (whole_failing [".x"])).1 [("", [".0.end"])] [] (fun _ => .missing) [] [] [".0.end"] ".0"
          List.mem_cons_self (.inr ⟨List.mem_cons_self, fun _ hb => by cases hb⟩)).1
      ⟨"", ".0.end"⟩ (by decide) (by decide)

theorem replaced_gone : Names.ReplacedGone Session.names := Names.replaced_gone_names

theorem replaced_gone_rejects_unforgotten :
    ¬Names.ReplacedGone (Names.Directory.replacesUnforgotten Session.names) := by
  intro h
  exact
    absurd
      (h.1 "a" "b" ".0" ".1" [("a", ".0"), ("b", ".1")] [⟨"", ".1.end"⟩] [⟨"", ".1.end"⟩] [] 2
        (by decide) (by decide) fun _ hx => hx)
      (by decide +kernel)

theorem replaced_gone_rejects_unmoved :
    ¬Names.ReplacedGone (Names.Directory.replacesUnmoved Session.names) := by
  intro h
  exact absurd (h.2.2 "a" "b" ".0" ".1" [] []) (by decide)

theorem unread_refused : Names.UnreadRefused Session.names := by
  refine ⟨fun read record name => ?_, fun _ _ _ => rfl, fun read => ?_⟩ <;> cases read <;> rfl

theorem unread_refused_rejects_absent :
    ¬Names.UnreadRefused (Names.Directory.unreadAsAbsent Session.names) := by
  intro h
  exact absurd (h.1 (.found [("k", .found [])]) .missing "k") (by decide)

theorem unread_refused_rejects_unlisted :
    ¬Names.UnreadRefused (Names.Directory.unlistedAsMissing Session.names) := by
  intro h
  exact absurd (h.1 (.failed "") .missing "k") (by decide)

theorem unread_refused_rejects_untold :
    ¬Names.UnreadRefused (Names.Directory.tellsNoUnread Session.names) := by
  intro h
  exact absurd (h.2.2 (.found [("k", .found [])])) (by decide)

theorem unread_refused_rejects_keys :
    ¬Names.UnreadRefused (Names.Directory.keysUnchecked Session.names) := by
  intro h
  exact absurd (h.1 (.found []) (.found [76, 78, 71, 78, 1, 97]) "k") (by decide)

theorem unread_refused_rejects_record_absent :
    ¬Names.UnreadRefused (Names.Directory.recordUnreadAsAbsent Session.names) := by
  intro h
  exact absurd (h.1 (.found []) (.failed "") "k") (by decide)

theorem unread_refused_rejects_shown :
    ¬Names.UnreadRefused (Names.Directory.showsUnchecked Session.names) := by
  intro h
  exact absurd (h.2.1 [] (.found [76, 78, 71, 78, 1, 97]) "k") (by decide)

theorem unread_refused_rejects_newer :
    ¬Names.UnreadRefused (Names.Directory.newerAsDamaged Session.names) := by
  intro h
  exact absurd (h.1 (.found []) (.found [76, 78, 71, 78, 2]) "k") (by decide)

theorem told_once : Start.ToldOnce Session.process := fun _ => rfl

theorem told_once_rejects_untold : ¬Start.ToldOnce (Process.prunesUntold Session.process) := by
  intro h
  exact absurd (h false) (by decide)

theorem told_once_rejects_told : ¬Start.ToldOnce (Process.keepsTold Session.process) := by
  intro h
  exact absurd (h true) (by decide)

theorem start_keeps_saved
    (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat))
    (noReplace : Os.Place.NoReplace placed) : Start.KeepsSaved Session.process placed :=
  ⟨rfl, rfl, fun _ => rfl, fun names tmp path held => (noReplace false names tmp path).1 held⟩

theorem start_keeps_saved_rejects_unread :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          Start.KeepsSaved (Process.unreadAsUnsaved Session.process) placed := by
  intro h
  exact absurd ((h App.placeNew App.placeNew_noReplace).2.2.1 "") (by decide)

theorem start_keeps_saved_rejects_replacing :
    ¬∀ (placed : Bool → (String → Option Nat) → String → String → Option (String → Option Nat)),
        Os.Place.NoReplace placed →
          Start.KeepsSaved (Process.firstReplaces Session.process) placed := by
  intro h
  have kept :=
    (h App.placeNew App.placeNew_noReplace).2.2.2 (fun p => if p = "c" then some 0 else none) "t"
      "c" (by decide)
  simp [Process.firstReplaces, Names.Call.run] at kept

theorem runs_what_was_asked : Start.RunsWhatWasAsked Session.process :=
  Start.runs_what_was_asked_holds

theorem runs_what_was_asked_rejects_inherited :
    ¬Start.RunsWhatWasAsked (Process.inheritsIgnored Session.process) := by
  intro h
  have reset := congrArg Spawn.Reset.dispositions h.2.1
  simp [Process.inheritsIgnored, Start.cleanReset] at reset

theorem runs_what_was_asked_rejects_huge_pages_off :
    ¬Start.RunsWhatWasAsked (Process.keepsHugePagesOff Session.process) := by
  intro h
  have reset := congrArg Spawn.Reset.hugePages h.2.1
  simp [Process.keepsHugePagesOff, Start.cleanReset] at reset

theorem runs_what_was_asked_rejects_silent :
    ¬Start.RunsWhatWasAsked (Process.dirOnly Session.process) := by
  intro h
  have said := congrArg List.length (h.2.2.1 "a" "1" "0" "sh" "/" none)
  simp [Process.dirOnly, Start.metadataOf] at said

theorem runs_what_was_asked_rejects_through_shell :
    ¬Start.RunsWhatWasAsked (Process.throughShell Session.process) := by
  intro h
  have ran := h.1 "sh" ["ls"]
  simp [Process.throughShell] at ran

theorem runs_what_was_asked_rejects_cli_only :
    ¬Start.RunsWhatWasAsked (Process.cliOnly Session.process) := by
  intro h
  have said := h.2.2.2.1 "editor"
  simp [Process.cliOnly] at said

theorem runs_what_was_asked_rejects_hands_nothing :
    ¬Start.RunsWhatWasAsked (Process.handsNothing Session.process) := by
  intro h
  have read := h.2.2.2.2.2.2.1 [] (fun _ mem => nomatch mem)
  simp only [Process.handsNothing, process_takeEnvironment, Start.takeEnvironment_empty] at read
  cases read

theorem runs_what_was_asked_rejects_refuses_handed :
    ¬Start.RunsWhatWasAsked (Process.refusesHanded Session.process) := by
  intro h
  have read := h.2.2.2.2.2.2.1 [] (fun _ mem => nomatch mem)
  simp [Process.refusesHanded] at read

theorem runs_what_was_asked_rejects_empties_handed :
    ¬Start.RunsWhatWasAsked (Process.emptiesHanded Session.process) := by
  intro h
  have read := h.2.2.2.2.2.2.1 ["A=1".toUTF8.data.toList] (by decide)
  simp [Process.emptiesHanded] at read

theorem runs_what_was_asked_rejects_headless :
    ¬Start.RunsWhatWasAsked (Process.headless Session.process) := by
  intro h
  have handed := congrArg ByteArray.size (h.2.2.2.2.2.2.2 [0].toByteArray [] Start.headless_nul)
  simp only [Process.headless, process_handEnvironment, Start.handEnvironment_size,
    Start.header_size, List.size_toByteArray] at handed
  simp at handed

theorem environment_exact (listed : List (List UInt8) → List (List UInt8))
    (lists : Os.Env.Lists listed) :
    Start.EnvironmentExact Mediation.versionNumber listed Session.process :=
  Start.environment_exact_holds listed lists

theorem environment_exact_rejects_keeps_lingers :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.keepsLingers Session.process) := by
  intro h
  have kept :=
    congrArg List.length
      (congrFun (congrFun (congrFun (h id fun _ _ => rfl).1 "") "")
        ["LINGER_DIR=/x".toUTF8.data.toList])
  simp only [Process.keepsLingers, process_programEnv, List.length_append,
    Start.programEnv_length] at kept
  revert kept
  decide

theorem environment_exact_rejects_keeps_term :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.keepsTerm Session.process) := by
  intro h
  have kept :=
    congrArg List.length
      (congrFun (congrFun (congrFun (h id fun _ _ => rfl).1 "") "")
        ["TERM=dumb".toUTF8.data.toList])
  simp only [Process.keepsTerm, process_programEnv, List.length_append,
    Start.programEnv_length] at kept
  revert kept
  decide

theorem environment_exact_rejects_drops_malformed :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.dropsMalformed Session.process) := by
  intro h
  have kept :=
    congrArg List.length
      (congrFun (congrFun (congrFun (h id fun _ _ => rfl).1 "") "") ["BARE".toUTF8.data.toList])
  simp only [Process.dropsMalformed, process_programEnv, Start.programEnv_length] at kept
  revert kept
  decide

theorem environment_exact_rejects_drops_unreadable :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.dropsUnreadable Session.process) := by
  intro h
  have kept :=
    congrArg List.length
      (congrFun (congrFun (congrFun (h id fun _ _ => rfl).1 "") "") [[65, 61, 255]])
  simp only [Process.dropsUnreadable, process_programEnv, Start.programEnv_length] at kept
  revert kept
  decide

theorem environment_exact_rejects_refuses_handed :
    ¬∀ listed : List (List UInt8) → List (List UInt8),
        Os.Env.Lists listed →
          Start.EnvironmentExact Mediation.versionNumber listed
            (Process.refusesHanded Session.process) := by
  intro h
  have read := (h id fun _ _ => rfl).2.2 "" "" [] (fun _ mem => nomatch mem) (by decide) (by decide)
  simp [Process.refusesHanded] at read

end Linger
