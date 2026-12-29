module

public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
public import Linger.Target.CoreSpec.Wrong
import all Linger.Target.CoreCode.Remote
import Linger.Target.Proofs.Name
import all Init.Data.String.Legacy

public section

namespace Linger.Target.Remote

open Linger.Target.Name

theorem scrub_no_ctl (s : String) :
    ∀ c ∈ (scrub s).toList, c.toNat ≥ 32 ∧ (c.toNat < 127 ∨ c.toNat ≥ 160) := by
  intro c hc
  simp only [scrub, impl, dropControls] at hc
  rw [String.toList_ofList] at hc
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hc).2

theorem targetValid_iff (target : String) :
    targetValid target = true ↔
      target ≠ "" ∧
        Accepted ((target.splitOn "@").headD "") ∧
        (∀ char ∈ target.toList, 32 ≤ char.toNat ∧ (char.toNat < 127 ∨ 160 ≤ char.toNat)) ∧
        ((target.splitOn "@").tail = [] ∨
          String.intercalate "@" (target.splitOn "@").tail ≠ "") := by
  have accepted (name : String) : (accept name).isSome = true ↔ Accepted name := by
    cases h : accept name with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro u
      have := (accept_eq_some_iff name name).mpr ⟨rfl, u⟩
      rw [h] at this
      cases this
    | some r =>
      simp only [Option.isSome_some, true_iff]
      exact ((accept_eq_some_iff name r).mp h).2
  have grammar : targetValid target = validOf accept target := rfl
  rw [grammar]
  simp [validOf, hostClean, accepted, and_assoc]

theorem targetValid_eq (target : String) : targetValid target = validOf accepting target := by
  rw [← accept_eq_accepting]
  rfl

theorem parseTarget_exact (target : String) (result : Target) :
    parseTarget target = some result ↔
      targetValid target = true ∧
        result.name = (target.splitOn "@").headD "" ∧
        result.host =
          (if (target.splitOn "@").tail.isEmpty then none
          else some (String.intercalate "@" (target.splitOn "@").tail)) := by
  cases result
  show targetOf targetValid target = some _ ↔ _
  simp only [targetOf]
  split
  · rename_i valid
    simp only [valid, true_and, Option.some.injEq, Target.mk.injEq]
    exact and_congr eq_comm eq_comm
  · simp_all

theorem parseTarget_name_valid {target : String} {result : Target}
    (h : parseTarget target = some result) : Accepted result.name := by
  obtain ⟨valid, name, _⟩ := (parseTarget_exact target result).mp h
  rw [name]
  exact ((targetValid_iff target).mp valid).2.1

theorem targetArgs_separated (name : String) (rest : List String) :
    targetArgs ("--" :: name :: rest) = some (name, rest) := by simp [targetArgs, impl, operand]

theorem targetArgs_nil : targetArgs [] = none := by simp [targetArgs, impl, operand]

theorem targetArgs_option (name : String) (rest : List String) (option : name.startsWith "-" = true)
    (separator : name ≠ "--") : targetArgs (name :: rest) = none := by
  simp [targetArgs, impl, operand, option, separator]

theorem targetArgs_option_ne (name : String) (rest : List String)
    (option : name.startsWith "-" = true) : targetArgs (name :: rest) ≠ some (name, rest) := by
  by_cases separator : name = "--"
  · subst separator
    rcases rest with _ | ⟨word, words⟩
    · simp [targetArgs, impl, operand]
    · simp only [targetArgs, impl, operand, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
      exact fun _ same => List.cons_ne_self word words same.symm
  · rw [targetArgs_option name rest option separator]
    exact nofun

theorem argv_eq (transport : Transport) :
    argv transport = transport.command ++ ["linger", "serve"] := by
  simp only [argv, impl, serveArgv]

theorem transportOf_nil (host : String) : transportOf host [] = ssh host := by simp [transportOf]

theorem configLine_host {line host : String} (only : lineWords line = [host])
    (named : host.startsWith "#" = false) : configLine line = some (host, ssh host) := by
  simp [configLine, only, named, transportOf_nil]

theorem firstDupHost_none_iff (hosts : List String) : firstDupHost hosts = none ↔ hosts.Nodup := by
  induction hosts with
  | nil => simp [firstDupHost]
  | cons a t ih =>
    simp only [firstDupHost, List.nodup_cons]
    split <;> simp_all

theorem firstDupHost_none {hosts : List String} (h : firstDupHost hosts = none) : hosts.Nodup :=
  (firstDupHost_none_iff hosts).mp h

theorem firstDupHost_isSome_of_not_nodup {hosts : List String} (h : ¬hosts.Nodup) :
    (firstDupHost hosts).isSome := by
  cases hd : firstDupHost hosts with
  | none => exact absurd (firstDupHost_none hd) h
  | some _ => rfl

theorem checkHosts_ok_iff (hosts result : List String) :
    checkHosts hosts = .ok result ↔
      result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, hostClean x = true := by
  have hclean : hosts.find? (!hostClean ·) = none ↔ ∀ x ∈ hosts, hostClean x = true := by
    simp [List.find?_eq_none]
  rw [← firstDupHost_none_iff, ← hclean]
  cases hd : firstDupHost hosts <;> cases hc : hosts.find? (!hostClean ·) <;>
    simp [checkHosts, impl, exactHosts, hd, hc, eq_comm]

theorem impl_scrub : impl.scrub = scrub := rfl

theorem impl_checkHosts : impl.checkHosts = checkHosts := rfl

theorem impl_targetValid : impl.targetValid = targetValid := rfl

theorem impl_targetArgs : impl.targetArgs = targetArgs := rfl

theorem impl_argv : impl.argv = argv := rfl

theorem impl_config : impl.config = config := rfl

theorem impl_transportFor : impl.transportFor = transportFor := rfl

theorem impl_parseTarget : impl.parseTarget = parseTarget := rfl

theorem targetArgs_spec (args : List String) : impl.targetArgs args = operand args := by
  simp only [impl]

theorem scrub_spec (s : String) : impl.scrub s = dropControls s := by simp only [impl]

theorem checkHosts_spec (hosts : List String) : impl.checkHosts hosts = exactHosts hosts := by
  simp only [impl]

theorem config_spec (lines : List String) :
    impl.config lines = configOf impl.checkHosts impl.scrub lines := by simp only [impl]

theorem transportFor_spec (config : List (String × Transport)) (host : String) :
    impl.transportFor config host = transportIn config host := by simp only [impl]

theorem parseTarget_spec (target : String) :
    impl.parseTarget target = targetOf impl.targetValid target := by simp only [impl]

private theorem split_work : "work@dev".splitOn "@" = ["work", "dev"] := by
  unfold String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

private theorem words_dev : lineWords "dev" = ["dev"] := by
  unfold lineWords String.splitToList
  repeat (rw [String.splitAux.eq_1]; simp +decide only [↓reduceIte, ↓reduceDIte])

private theorem line_dev : configLine "dev" = some ("dev", ssh "dev") :=
  configLine_host words_dev (by simp)

theorem config_dev : configOf impl.checkHosts impl.scrub ["dev"] = .ok [("dev", ssh "dev")] := by
  unfold configOf
  simp only [List.filterMap_cons, List.filterMap_nil, line_dev]
  rfl

theorem config_dev_dev :
    configOf impl.checkHosts impl.scrub ["dev", "dev"] =
      .error "remote host 'dev' listed more than once" := by
  unfold configOf
  simp only [List.filterMap_cons, List.filterMap_nil, line_dev]
  rfl

theorem config_rejects_no_remotes :
    (noRemotes impl).config ["dev"] ≠
      configOf (noRemotes impl).checkHosts (noRemotes impl).scrub ["dev"] := by
  intro same
  have := same.trans config_dev
  simp [noRemotes] at this

theorem config_rejects_any_file :
    (anyFile impl).config ["dev", "dev"] ≠
      configOf (anyFile impl).checkHosts (anyFile impl).scrub ["dev", "dev"] := by
  intro same
  have := same.trans config_dev_dev
  simp [anyFile] at this

theorem transportFor_rejects_fileless :
    (fileless impl).transportFor [("box", { command := ["docker", "exec", "-i", "box"] })] "box" ≠
      transportIn [("box", { command := ["docker", "exec", "-i", "box"] })] "box" := by
  simp [fileless, transportIn, ssh, List.lookup]

theorem transportFor_rejects_dashless :
    (dashless impl).transportFor [] "-oProxyCommand=x" ≠ transportIn [] "-oProxyCommand=x" := by
  simp [dashless, transportIn, ssh, List.lookup]

theorem transportFor_rejects_terminal :
    (withTerminal impl).transportFor [] "dev" ≠ transportIn [] "dev" := by
  simp [withTerminal, transportIn, ssh, List.lookup]

theorem checkHosts_rejects_clean_first :
    (Linger.Target.cleanFirst impl).checkHosts ["b\x01", "a", "a"] ≠
      exactHosts ["b\x01", "a", "a"] := by
  have mine :
    (Linger.Target.cleanFirst impl).checkHosts ["b\x01", "a", "a"] =
      .error "remote host 'b' contains a control character" :=
    rfl
  have spec : exactHosts ["b\x01", "a", "a"] = .error "remote host 'a' listed more than once" := rfl
  rw [mine, spec]
  simp

theorem checkHosts_rejects_nameless :
    (Linger.Target.nameless impl).checkHosts ["a", "a"] ≠ exactHosts ["a", "a"] := by
  have spec : exactHosts ["a", "a"] = .error "remote host 'a' listed more than once" := rfl
  show nameless ["a", "a"] ≠ _
  unfold nameless
  rw [spec]
  simp

theorem scrub_rejects_blank : (blank impl).scrub "a" ≠ dropControls "a" := by decide

private theorem valid_work : isTarget "work@dev" = true := by
  have := (targetValid_iff "work@dev").mpr
  rw [split_work] at this
  exact this ⟨by decide, .inr (by decide), by decide, .inr (by simp)⟩

theorem parseTarget_rejects_local_only :
    (localOnly impl).parseTarget "work@dev" ≠ targetOf (localOnly impl).targetValid "work@dev" := by
  show
    (if isTarget "work@dev" then some { name := "work@dev", host := none } else none) ≠
      targetOf isTarget "work@dev"
  simp only [targetOf, valid_work, split_work]
  simp

theorem parseTarget_rejects_unchecked :
    (unchecked impl).parseTarget "" ≠ targetOf (unchecked impl).targetValid "" := by
  show targetOf (fun _ => true) "" ≠ targetOf isTarget ""
  simp [targetOf, isTarget]

end Linger.Target.Remote

namespace Linger.Target.Name

theorem impl_check : impl.check = check := rfl

theorem impl_accept : impl.accept = accept := rfl

theorem impl_fresh : impl.fresh = fresh := rfl

end Linger.Target.Name

namespace Linger.Target

private theorem impl_check : impl.check = Name.exactKey := rfl

private theorem impl_accept : impl.accept = Name.exactName := rfl

private theorem impl_fresh : impl.fresh = Name.freshName := rfl

private theorem impl_targetArgs : impl.targetArgs = Remote.operand := rfl

private theorem impl_argv : impl.argv = Remote.serveArgv := rfl

private theorem impl_scrub : impl.scrub = Remote.dropControls := rfl

private theorem impl_checkHosts : impl.checkHosts = Remote.exactHosts := rfl

private theorem impl_targetValid : impl.targetValid = Remote.isTarget := rfl

private theorem impl_transportFor : impl.transportFor = Remote.transportIn := rfl

theorem impl_fresh_iff (s name : String) : impl.fresh s = some name ↔ name = s ∧ Name.Usable s :=
  Name.freshName_eq_some_iff s name

end Linger.Target
