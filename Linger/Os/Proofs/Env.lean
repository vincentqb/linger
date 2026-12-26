module

import all Linger.Os.CoreCode.Env
public import Linger.Os.CoreSpec

/-! Environment policies, decided for every value of the variable, including unset
and empty. The runtime reads each variable into these functions, the fields of `Linger.Os.env`,
which `main` reaches (`Theorems.Coverage.unreachedParts`), and the suites run the program with unset
and empty values. -/

namespace Linger.Os.Env

/-- A session's default program is never the empty word. -/
theorem shellOf_ne_empty (value : Option String) : shellOf value ≠ "" := by
  simp only [shellOf, env]
  split
  · split <;> simp_all
  · simp

/-- A nonempty SHELL is the program, unchanged. -/
theorem shellOf_set {shell : String} (set : shell ≠ "") : shellOf (some shell) = shell := by
  simp [shellOf, env, set]

/-- An unset or empty SHELL starts `sh`. -/
theorem shellOf_absent : shellOf none = "sh" ∧ shellOf (some "") = "sh" := by simp [shellOf, env]

/-- No remotes file is configured exactly when HOME is unset or empty. -/
theorem remotesFile_eq_none_iff (home : Option String) :
    remotesFile home = none ↔ home = none ∨ home = some "" := by
  simp only [remotesFile, env]
  split <;> simp_all

/-- A nonempty HOME names the file under it. -/
theorem remotesFile_set {dir : String} (set : dir ≠ "") :
    remotesFile (some dir) = some (dir ++ "/.config/linger/remotes") := by
  simp [remotesFile, env, set]

/-- A read-only view keeps the detach key, whatever `LINGER_NO_DETACH_KEY` holds. -/
theorem detachEnabled_readOnly (flag : Option String) : detachEnabled true flag = true := by
  simp [detachEnabled, env]

/-- Writable attach detaches exactly when `LINGER_NO_DETACH_KEY` is unset. -/
theorem detachEnabled_writable (flag : Option String) : detachEnabled false flag = flag.isNone := by
  simp [detachEnabled, env]

/-- A resume runs in its saved directory while that is a directory. -/
theorem resumeDir_saved (home : Option String) (saved : String) :
    resumeDir home saved true = some saved := rfl

/-- A resume whose saved directory is gone runs in a nonempty `$HOME`. -/
theorem resumeDir_home {dir : String} (set : dir ≠ "") (saved : String) :
    resumeDir (some dir) saved false = some dir := by simp [resumeDir, env, set]

/-- A resume whose saved directory is gone, with HOME unset or empty, runs nowhere. -/
theorem resumeDir_absent (saved : String) :
    resumeDir none saved false = none ∧ resumeDir (some "") saved false = none := by
  simp [resumeDir, env]

/-- Linger writes escape sequences exactly where it writes to a terminal and TERM does not name
`dumb`, an unset or empty TERM included. -/
theorem escapes_iff (terminal : Bool) (term : Option String) :
    escapes terminal term = true ↔ terminal = true ∧ term ≠ some "dumb" := by
  cases term <;> simp [escapes, env]

/-- Linger colors its output exactly when it goes to a terminal, TERM does not name `dumb`, an
unset or empty TERM included, and NO_COLOR is unset or empty. -/
theorem withColor_iff (terminal : Bool) (noColor term : Option String) :
    withColor terminal noColor term = true ↔
      terminal = true ∧ term ≠ some "dumb" ∧ (noColor = none ∨ noColor = some "") := by
  cases noColor <;> cases term <;> simp [withColor, env, String.isEmpty_iff, and_assoc]

/-- A nonempty LINGER_SESSION names the session, unchanged. -/
theorem inSession_set {name : String} (set : name ≠ "") : inSession (some name) = some name := by
  simp [inSession, set]

/-- An unset or empty LINGER_SESSION names no session. -/
theorem inSession_absent : inSession none = none ∧ inSession (some "") = none := by simp [inSession]

/-- SHELL, HOME and LINGER_NO_DETACH_KEY mean what they say, unset and empty included, as
`env_defaults` stated it of these policies before `signals_standard` took its place. -/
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

/-- The directories linger keeps its sessions in are their owner's alone (`user_alone`). -/
theorem dirMode_eq : env.dirMode = 0o700 := rfl

/-- The files linger writes in those directories are their owner's alone (`user_alone`). -/
theorem fileMode_eq : env.fileMode = 0o600 := rfl

/-- linger judges a directory it would keep sockets or state in as `Env.dirPolicy` does, closing
one of the user's own that it chose to 0700 and refusing one the person named that others may
enter (`user_alone`). -/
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

/-- The program's `shellOf`, what SHELL means, is linger's environment policy's. -/
theorem env_shellOf : env.shellOf = shellOf := rfl

/-- The program's `remotesFile`, where HOME puts the remotes file, is the policy's. -/
theorem env_remotesFile : env.remotesFile = remotesFile := rfl

/-- The program's `detachEnabled`, what LINGER_NO_DETACH_KEY means, is the policy's. -/
theorem env_detachEnabled : env.detachEnabled = detachEnabled := rfl

/-- The program's `resumeDir`, where a resume starts, is the policy's. -/
theorem env_resumeDir : env.resumeDir = resumeDir := rfl

/-- The program's `homeDir`, the one home, is the policy's. -/
theorem env_homeDir : env.homeDir = homeDir := rfl

/-- The program's `stateDir`, where linger keeps its state, is the policy's. -/
theorem env_stateDir : env.stateDir = stateDir := rfl

/-- The one home is HOME when it is an absolute path, and otherwise the account entry's home when
that is one (`Env.homeOf`). -/
theorem env_homeDir_eq : env.homeDir = homeOf := by
  funext home account
  cases given : home.filter absolute <;> simp [env, homeOf, given]

/-- linger keeps its state where `Env.stateOf` says: the directory LINGER_DIR names, else `<host>`
below `$XDG_STATE_HOME/linger` when XDG_STATE_HOME is an absolute path, else below
`<home>/.local/state/linger`, and nowhere without a home. -/
theorem env_stateDir_eq : env.stateDir = stateOf := by
  funext dir stateHome home host
  cases dir with
  | some named => rfl
  | none => cases base : stateHome.filter absolute <;> cases home <;> simp [env, stateOf, base]

/-- The program's `escapes`, what TERM means, is the policy's. -/
theorem env_escapes : env.escapes = escapes := rfl

/-- The program's `withColor`, what NO_COLOR and TERM mean, is the policy's. -/
theorem env_withColor : env.withColor = withColor := rfl

/-- A variable that names a path reads as its bytes are: unset, the text they are, or unreadable
when they are not UTF-8, which linger refuses (`Env.pathPolicy`). -/
theorem pathOf_eq : pathOf = pathPolicy := by
  funext value
  cases value <;> rfl

/-- An XDG base directory reads as a variable that names a path when it is absolute, and as unset
when it is relative, an empty one and one that is not UTF-8 included (`Env.xdgPolicy`). -/
theorem xdgOf_eq : xdgOf = xdgPolicy := by
  funext value
  cases value with
  | none => rfl
  | some bytes =>
    by_cases absolute : bytes.head? = some 47 <;>
      cases read : String.fromUTF8? bytes.toByteArray <;>
      simp [xdgOf, env, xdgPolicy, pathPolicy, absolute, read]

/-- The program's `pathOf`, how a variable that names a path reads, is the policy's. -/
theorem env_pathOf : env.pathOf = pathOf := rfl

/-- The program's `xdgOf`, how an XDG base directory reads, is the policy's. -/
theorem env_xdgOf : env.xdgOf = xdgOf := rfl

/-- The program's `dirMode`, its directories' mode, is the policy's. -/
theorem env_dirMode : env.dirMode = dirMode := rfl

/-- The program's `fileMode`, its files' mode, is the policy's. -/
theorem env_fileMode : env.fileMode = fileMode := rfl

/-- The program's `dirUse`, how it judges a directory it would keep sockets or state in, is the
policy's. -/
theorem env_dirUse : env.dirUse = dirUse := rfl

end Linger.Os.Env
