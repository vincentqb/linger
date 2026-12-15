module

public import Linger.Target.CoreCode.Remote
public import Linger.Target.CoreSpec
public import Linger.Target.CoreSpec.Wrong
import all Linger.Target.CoreCode.Remote
import Linger.Target.Proofs.Name
import all Init.Data.String.Legacy

public section

/-! # Remote targets, the transport's argv and the remotes file

A target splits at its first `@` into a name, accepted without rewriting, and a host kept verbatim,
with the grammar commands and interactive creation share; a host's `serve` runs with exactly its
transport's command and `linger serve`; a remotes line that is only a host reaches it with ssh; and
`checkHosts` refuses a host list with a duplicate or a control character, as the headline
`names_one_to_one` (`Challenge.lean`, part 5) states. linger's targets clean text, check a list of
hosts, read the remotes file, give a host its transport and split a target as the spec does, and
each wrong part the kills of `one_request` and `names_one_to_one` put in their place differs from
the spec where its kill says.
-/

namespace Linger.Target.Remote

open Linger.Target.Name

/-- Scrubbed strings carry no C0/C1 controls or DEL. -/
theorem scrub_no_ctl (s : String) :
    ∀ c ∈ (scrub s).toList, c.toNat ≥ 32 ∧ (c.toNat < 127 ∨ c.toNat ≥ 160) := by
  intro c hc
  simp only [scrub, impl, dropControls] at hc
  rw [String.toList_ofList] at hc
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hc).2

/-- Commands and interactive creation use exactly the same target grammar. -/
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

/-- **The target grammar is the spec's**: a word is a target exactly as `validOf` says, over the
names a command takes (`Name.accepting`). -/
theorem targetValid_eq (target : String) : targetValid target = validOf accepting target := by
  rw [← accept_eq_accepting]
  rfl

/-- Parsing preserves the exact name and complete host suffix; no fuzzy lookup
or name repair occurs at this boundary. -/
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

/-! ## Target operands

`attach` and `capture` read their target with `targetArgs`, after their options: `--` places any
name, and a name that starts with `-` only after it. -/

/-- **A name after `--` reads back as itself**, and everything after it stays the command's. -/
theorem targetArgs_separated (name : String) (rest : List String) :
    targetArgs ("--" :: name :: rest) = some (name, rest) := by simp [targetArgs, impl, operand]

/-- No arguments name no target. -/
theorem targetArgs_nil : targetArgs [] = none := by simp [targetArgs, impl, operand]

/-- **A bare option-like name is no operand.** Without `--`, a name starting with `-`
is refused, so the round trip needs the separator; `--` itself reads the next word. -/
theorem targetArgs_option (name : String) (rest : List String) (option : name.startsWith "-" = true)
    (separator : name ≠ "--") : targetArgs (name :: rest) = none := by
  simp [targetArgs, impl, operand, option, separator]

/-- **No bare name starting with `-` reads back as itself**, `--` included: such a
target follows `--`. -/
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

/-! ## Transports

A host's `serve` runs with its transport's command and then `linger serve`, and nothing else; a line
that names only a host reaches it with ssh. -/

/-- **A host's `serve` runs with exactly its transport's command and `linger serve`.** -/
theorem argv_eq (transport : Transport) :
    argv transport = transport.command ++ ["linger", "serve"] := by
  simp only [argv, impl, serveArgv]

/-- A line's words after its host name no command: ssh reaches it. -/
theorem transportOf_nil (host : String) : transportOf host [] = ssh host := by simp [transportOf]

/-- **A host's line still means what it meant.** A line whose one word is a host, as every line of
the file was before lines named commands, reaches that host with ssh. -/
theorem configLine_host {line host : String} (only : lineWords line = [host])
    (named : host.startsWith "#" = false) : configLine line = some (host, ssh host) := by
  simp [configLine, only, named, transportOf_nil]

/-! ## The duplicate report

The diagnostic walk is also the validation gate. Its agreement with `Nodup`
establishes both refusal of duplicates and acceptance of duplicate-free lists. -/

/-- The diagnostic walk is a complete decision for duplicate freedom. -/
theorem firstDupHost_none_iff (hosts : List String) : firstDupHost hosts = none ↔ hosts.Nodup := by
  induction hosts with
  | nil => simp [firstDupHost]
  | cons a t ih =>
    simp only [firstDupHost, List.nodup_cons]
    split <;> simp_all

/-- The walk finds nothing only on a duplicate-free list. -/
theorem firstDupHost_none {hosts : List String} (h : firstDupHost hosts = none) : hosts.Nodup :=
  (firstDupHost_none_iff hosts).mp h

/-- Every duplicate list produces an offender for the refusal message. -/
theorem firstDupHost_isSome_of_not_nodup {hosts : List String} (h : ¬hosts.Nodup) :
    (firstDupHost hosts).isSome := by
  cases hd : firstDupHost hosts with
  | none => exact absurd (firstDupHost_none hd) h
  | some _ => rfl

/-- Validation accepts every clean, unique host list and returns it unchanged,
including its order. It cannot silently rewrite, drop or duplicate a host. -/
theorem checkHosts_ok_iff (hosts result : List String) :
    checkHosts hosts = .ok result ↔
      result = hosts ∧ hosts.Nodup ∧ ∀ x ∈ hosts, hostClean x = true := by
  have hclean : hosts.find? (!hostClean ·) = none ↔ ∀ x ∈ hosts, hostClean x = true := by
    simp [List.find?_eq_none]
  rw [← firstDupHost_none_iff, ← hclean]
  cases hd : firstDupHost hosts <;> cases hc : hosts.find? (!hostClean ·) <;>
    simp [checkHosts, impl, exactHosts, hd, hc, eq_comm]

/-- The program's `scrub` is linger's targets' `scrub`. -/
theorem impl_scrub : impl.scrub = scrub := rfl

/-- The program's `checkHosts` is linger's targets' `checkHosts`. -/
theorem impl_checkHosts : impl.checkHosts = checkHosts := rfl

/-- The program's `targetValid` is linger's targets' `targetValid`. -/
theorem impl_targetValid : impl.targetValid = targetValid := rfl

/-- The program's `targetArgs` is linger's targets' `targetArgs`. -/
theorem impl_targetArgs : impl.targetArgs = targetArgs := rfl

/-- The program's `argv` is linger's targets' `argv`. -/
theorem impl_argv : impl.argv = argv := rfl

/-- The program's `config` is linger's targets' `config`. -/
theorem impl_config : impl.config = config := rfl

/-- The program's `transportFor` is linger's targets' `transportFor`. -/
theorem impl_transportFor : impl.transportFor = transportFor := rfl

/-- The program's `parseTarget` is linger's targets' `parseTarget`. -/
theorem impl_parseTarget : impl.parseTarget = parseTarget := rfl

/-! ## linger's targets are the spec's

Each of the six fields of linger's targets that the spec defines is the spec's. -/

/-- **linger's targets read a command's target as the spec's `operand` does.** -/
theorem targetArgs_spec (args : List String) : impl.targetArgs args = operand args := by
  simp only [impl]

/-- **linger's targets make text clean as the spec's `dropControls` does.** -/
theorem scrub_spec (s : String) : impl.scrub s = dropControls s := by simp only [impl]

/-- **linger's targets check a list of hosts as the spec's `exactHosts` does.** -/
theorem checkHosts_spec (hosts : List String) : impl.checkHosts hosts = exactHosts hosts := by
  simp only [impl]

/-- **linger's targets read the remotes file as the spec's `configOf` does**, with their own check
of a list of hosts and their own cleaning. -/
theorem config_spec (lines : List String) :
    impl.config lines = configOf impl.checkHosts impl.scrub lines := by simp only [impl]

/-- **linger's targets give a host the transport the spec's `transportIn` gives it.** -/
theorem transportFor_spec (config : List (String × Transport)) (host : String) :
    impl.transportFor config host = transportIn config host := by simp only [impl]

/-- **linger's targets split a target as the spec's `targetOf` does**, by their own grammar. -/
theorem parseTarget_spec (target : String) :
    impl.parseTarget target = targetOf impl.targetValid target := by simp only [impl]

/-! ## The wrong targets

What each wrong part a kill of `one_request` or `names_one_to_one` puts in place of linger's targets
does where it differs from the spec. -/

private theorem split_work : "work@dev".splitOn "@" = ["work", "dev"] := by
  unfold String.splitOn
  repeat (rw [String.splitOnAux.eq_1]; simp +decide only [↓reduceIte])

private theorem words_dev : lineWords "dev" = ["dev"] := by
  unfold lineWords String.splitToList
  repeat (rw [String.splitAux.eq_1]; simp +decide only [↓reduceIte, ↓reduceDIte])

private theorem line_dev : configLine "dev" = some ("dev", ssh "dev") :=
  configLine_host words_dev (by simp)

/-- A remotes file whose one line is `dev` names `dev`, reached with ssh, as linger's targets read
it. -/
theorem config_dev : configOf impl.checkHosts impl.scrub ["dev"] = .ok [("dev", ssh "dev")] := by
  unfold configOf
  simp only [List.filterMap_cons, List.filterMap_nil, line_dev]
  rfl

/-- A remotes file that lists `dev` twice is refused, naming `dev`, as linger's targets read it. -/
theorem config_dev_dev :
    configOf impl.checkHosts impl.scrub ["dev", "dev"] =
      .error "remote host 'dev' listed more than once" := by
  unfold configOf
  simp only [List.filterMap_cons, List.filterMap_nil, line_dev]
  rfl

/-- **Targets whose remotes file names no host** read a file whose one line is `dev` otherwise than
the spec, which names `dev` there. -/
theorem config_rejects_no_remotes :
    (noRemotes impl).config ["dev"] ≠
      configOf (noRemotes impl).checkHosts (noRemotes impl).scrub ["dev"] := by
  intro same
  have := same.trans config_dev
  simp [noRemotes] at this

/-- **Targets whose remotes file refuses nothing** take a file that lists `dev` twice, which the
spec refuses. -/
theorem config_rejects_any_file :
    (anyFile impl).config ["dev", "dev"] ≠
      configOf (anyFile impl).checkHosts (anyFile impl).scrub ["dev", "dev"] := by
  intro same
  have := same.trans config_dev_dev
  simp [anyFile] at this

/-- **Targets that reach every host with ssh** reach a host the remotes file gives `docker exec`
with ssh, where the spec runs `docker exec`. -/
theorem transportFor_rejects_fileless :
    (fileless impl).transportFor [("box", { command := ["docker", "exec", "-i", "box"] })] "box" ≠
      transportIn [("box", { command := ["docker", "exec", "-i", "box"] })] "box" := by
  simp [fileless, transportIn, ssh, List.lookup]

/-- **Targets whose ssh has no `--`** reach `-oProxyCommand=x`, a host no file names, with ssh
taking it as an option, where the spec's ssh takes it after `--`, as a host. -/
theorem transportFor_rejects_dashless :
    (dashless impl).transportFor [] "-oProxyCommand=x" ≠ transportIn [] "-oProxyCommand=x" := by
  simp [dashless, transportIn, ssh, List.lookup]

/-- **Targets whose ssh has no `-T`** reach `dev`, a host no file names, with ssh asking for a
terminal at the far end, where the spec's ssh asks for none. -/
theorem transportFor_rejects_terminal :
    (withTerminal impl).transportFor [] "dev" ≠ transportIn [] "dev" := by
  simp [withTerminal, transportIn, ssh, List.lookup]

/-- **Targets that name a host with a control character first** refuse `b\x01`, `a`, `a` for its
control character, where the spec refuses it for `a`, listed twice before it. -/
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

/-- **Targets whose refusal names no host** refuse `a`, `a` without naming `a`, which the spec's
refusal names. -/
theorem checkHosts_rejects_nameless :
    (Linger.Target.nameless impl).checkHosts ["a", "a"] ≠ exactHosts ["a", "a"] := by
  have spec : exactHosts ["a", "a"] = .error "remote host 'a' listed more than once" := rfl
  show nameless ["a", "a"] ≠ _
  unfold nameless
  rw [spec]
  simp

/-- **Targets that make text blank** make `a` empty, which the spec keeps. -/
theorem scrub_rejects_blank : (blank impl).scrub "a" ≠ dropControls "a" := by decide

private theorem valid_work : isTarget "work@dev" = true := by
  have := (targetValid_iff "work@dev").mpr
  rw [split_work] at this
  exact this ⟨by decide, .inr (by decide), by decide, .inr (by simp)⟩

/-- **Targets that read every target as a local name** read `work@dev` as the name `work@dev` on
no host, where the spec splits it into `work` on `dev`. -/
theorem parseTarget_rejects_local_only :
    (localOnly impl).parseTarget "work@dev" ≠ targetOf (localOnly impl).targetValid "work@dev" := by
  show
    (if isTarget "work@dev" then some { name := "work@dev", host := none } else none) ≠
      targetOf isTarget "work@dev"
  simp only [targetOf, valid_work, split_work]
  simp

/-- **Targets that split every word** split the empty word, which the spec refuses. -/
theorem parseTarget_rejects_unchecked :
    (unchecked impl).parseTarget "" ≠ targetOf (unchecked impl).targetValid "" := by
  show targetOf (fun _ => true) "" ≠ targetOf isTarget ""
  simp [targetOf, isTarget]

end Linger.Target.Remote

namespace Linger.Target.Name

/-- The program's `check` is linger's targets' `check`. -/
theorem impl_check : impl.check = check := rfl

/-- The program's `accept` is linger's targets' `accept`. -/
theorem impl_accept : impl.accept = accept := rfl

/-- The program's `fresh` is linger's targets' `fresh`. -/
theorem impl_fresh : impl.fresh = fresh := rfl

end Linger.Target.Name

namespace Linger.Target

/-- linger's targets check a key as `Name.exactKey` does. -/
private theorem impl_check : impl.check = Name.exactKey := rfl

/-- linger's targets accept a name as `Name.exactName` does. -/
private theorem impl_accept : impl.accept = Name.exactName := rfl

/-- linger's targets accept a new session's name as `Name.freshName` does. -/
private theorem impl_fresh : impl.fresh = Name.freshName := rfl

/-- linger's targets read a command's target as `Remote.operand` does. -/
private theorem impl_targetArgs : impl.targetArgs = Remote.operand := rfl

/-- linger's targets run a host's `serve` as `Remote.serveArgv` says. -/
private theorem impl_argv : impl.argv = Remote.serveArgv := rfl

/-- linger's targets clean untrusted text as `Remote.dropControls` does. -/
private theorem impl_scrub : impl.scrub = Remote.dropControls := rfl

/-- linger's targets check a list of hosts as `Remote.exactHosts` does. -/
private theorem impl_checkHosts : impl.checkHosts = Remote.exactHosts := rfl

/-- linger's targets tell a target as `Remote.isTarget` does. -/
private theorem impl_targetValid : impl.targetValid = Remote.isTarget := rfl

/-- linger's targets give a host the transport `Remote.transportIn` gives it. -/
private theorem impl_transportFor : impl.transportFor = Remote.transportIn := rfl

/-- **linger's targets give a new session a name exactly as it is, when it is clean text**
(`Name.Usable`), so that no new name starts with `-`. -/
theorem impl_fresh_iff (s name : String) : impl.fresh s = some name ↔ name = s ∧ Name.Usable s :=
  Name.freshName_eq_some_iff s name

end Linger.Target
