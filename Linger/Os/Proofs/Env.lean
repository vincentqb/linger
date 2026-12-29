module

import all Linger.Os.CoreCode.Env
public import Linger.Os.CoreSpec

namespace Linger.Os.Env

theorem shellOf_ne_empty (value : Option String) : shellOf value ≠ "" := by
  simp only [shellOf, env]
  split
  · split <;> simp_all
  · simp

theorem shellOf_set {shell : String} (set : shell ≠ "") : shellOf (some shell) = shell := by
  simp [shellOf, env, set]

theorem shellOf_absent : shellOf none = "sh" ∧ shellOf (some "") = "sh" := by simp [shellOf, env]

theorem remotesFile_eq_none_iff (home : Option String) :
    remotesFile home = none ↔ home = none ∨ home = some "" := by
  simp only [remotesFile, env]
  split <;> simp_all

theorem remotesFile_set {dir : String} (set : dir ≠ "") :
    remotesFile (some dir) = some (dir ++ "/.config/linger/remotes") := by
  simp [remotesFile, env, set]

theorem detachEnabled_readOnly (flag : Option String) : detachEnabled true flag = true := by
  simp [detachEnabled, env]

theorem detachEnabled_writable (flag : Option String) : detachEnabled false flag = flag.isNone := by
  simp [detachEnabled, env]

theorem resumeDir_saved (home : Option String) (saved : String) :
    resumeDir home saved true = some saved := rfl

theorem resumeDir_home {dir : String} (set : dir ≠ "") (saved : String) :
    resumeDir (some dir) saved false = some dir := by simp [resumeDir, env, set]

theorem resumeDir_absent (saved : String) :
    resumeDir none saved false = none ∧ resumeDir (some "") saved false = none := by
  simp [resumeDir, env]

theorem escapes_iff (terminal : Bool) (term : Option String) :
    escapes terminal term = true ↔ terminal = true ∧ term ≠ some "dumb" := by
  cases term <;> simp [escapes, env]

theorem withColor_iff (terminal : Bool) (noColor term : Option String) :
    withColor terminal noColor term = true ↔
      terminal = true ∧ term ≠ some "dumb" ∧ (noColor = none ∨ noColor = some "") := by
  cases noColor <;> cases term <;> simp [withColor, env, String.isEmpty_iff, and_assoc]

theorem inSession_set {name : String} (set : name ≠ "") : inSession (some name) = some name := by
  simp [inSession, set]

theorem inSession_absent : inSession none = none ∧ inSession (some "") = none := by simp [inSession]

theorem env_defaults (home flag : Option String) (shell dir saved : String) (named : shell ≠ "")
    (set : dir ≠ "") :
    (shellOf (some shell) = shell ∧ shellOf none = "sh" ∧ shellOf (some "") = "sh") ∧
      (remotesFile home = none ↔ home = none ∨ home = some "") ∧
      (detachEnabled true flag = true ∧ detachEnabled false flag = flag.isNone) ∧
      resumeDir home saved true = some saved ∧
      resumeDir (some dir) saved false = some dir ∧
      resumeDir none saved false = none ∧ resumeDir (some "") saved false = none :=
  ⟨⟨shellOf_set named, shellOf_absent.1, shellOf_absent.2⟩, remotesFile_eq_none_iff home,
    ⟨detachEnabled_readOnly flag, detachEnabled_writable flag⟩, resumeDir_saved home saved,
    resumeDir_home set saved, (resumeDir_absent saved).1, (resumeDir_absent saved).2⟩

theorem dirMode_eq : env.dirMode = 0o700 := rfl

theorem fileMode_eq : env.fileMode = 0o600 := rfl

theorem dirUse_eq : env.dirUse = dirPolicy 0o700 := by
  funext uid named entry
  cases entry with
  | directory owner mode =>
    cases named with
    | false =>
      by_cases mine : owner = uid <;> by_cases closed : mode = 0o700 <;>
        simp [env, dirPolicy, mine, closed]
    | true =>
      by_cases mine : owner = uid <;> by_cases shut : mode &&& 0o077 = 0 <;>
        by_cases usable : mode &&& 0o700 = 0o700 <;>
        simp [env, dirPolicy, mine, shut, usable]
  | _ => rfl

theorem env_shellOf : env.shellOf = shellOf := rfl

theorem env_remotesFile : env.remotesFile = remotesFile := rfl

theorem env_detachEnabled : env.detachEnabled = detachEnabled := rfl

theorem env_resumeDir : env.resumeDir = resumeDir := rfl

theorem env_homeDir : env.homeDir = homeDir := rfl

theorem env_stateDir : env.stateDir = stateDir := rfl

theorem env_homeDir_eq : env.homeDir = homeOf := by
  funext home account
  cases given : home.filter absolute <;> simp [env, homeOf, given]

theorem env_stateDir_eq : env.stateDir = stateOf := by
  funext dir stateHome home host
  cases dir with
  | some named => rfl
  | none => cases base : stateHome.filter absolute <;> cases home <;> simp [env, stateOf, base]

theorem env_escapes : env.escapes = escapes := rfl

theorem env_withColor : env.withColor = withColor := rfl

theorem pathOf_eq : pathOf = pathPolicy := by
  funext value
  cases value <;> rfl

theorem xdgOf_eq : xdgOf = xdgPolicy := by
  funext value
  cases value with
  | none => rfl
  | some bytes =>
    by_cases absolute : bytes.head? = some 47 <;>
      cases read : String.fromUTF8? bytes.toByteArray <;>
      simp [xdgOf, env, xdgPolicy, pathPolicy, absolute, read]

theorem env_pathOf : env.pathOf = pathOf := rfl

theorem env_xdgOf : env.xdgOf = xdgOf := rfl

theorem env_dirMode : env.dirMode = dirMode := rfl

theorem env_fileMode : env.fileMode = fileMode := rfl

theorem env_dirUse : env.dirUse = dirUse := rfl

end Linger.Os.Env
