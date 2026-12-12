module

public import Linger.App.CoreSpec.Commands
import all Linger.App.CoreCode.Api
import all Linger.App.CoreCode.Commands
import all Linger.App.CoreCode.Entry
import all Linger.Target.CoreCode.Remote
import Std.Data.String.ToNat

/-! # A command line as a request, and a request as what it does

A command line that parses is a request of its first word's operation, the request takes the
transition its operation means, a command answers what is true of what it found, and the command
line help spells makes the request it names. -/

namespace Linger.App.Api

/-- The words after a command's word read as a request of that command's operation. -/
theorem parseOp_op {op : Commands.Op} {args : List String} {request : Request}
    (parsed : parseOp op args = some request) : request.op = op := by
  cases op <;> unfold parseOp at parsed <;> (repeat' split at parsed) <;>
    (try simp only [Option.map_eq_some_iff] at parsed) <;>
    (try obtain ⟨_, -, rfl⟩ := parsed) <;>
    simp_all [Request.op]

/-- **A command line that parses is a request of its first word's operation**: the row
`Commands.lookup` finds for that word. -/
theorem parse_op {argv : List String} {request : Request} (parsed : parse argv = some request) :
    (Commands.lookup (argv.headD "")).map (·.op) = some request.op := by
  cases argv with
  | nil => simp [parse] at parsed
  | cons word args =>
    simp only [parse, Option.bind_eq_some_iff] at parsed
    obtain ⟨command, found, parsed⟩ := parsed
    simp [found, parseOp_op parsed]

/-- **A request takes the transition its operation means.** -/
theorem plan_act (request : Request) : plan request = request.act := rfl

/-- **A command answers what is true of what it found.** -/
theorem answer_eq (found : Found) : answer found = found.answer := rfl

/-- `detach x` is the request to detach every client from `x`. -/
theorem parse_detach : parse ["detach", "x"] = some (.detach "x") := by rfl

/-- …which the entry gives the session CLI as it is. -/
theorem route_detach : Entry.route ["detach", "x"] = .session ["detach", "x"] := by rfl

/-- `Remote.targetArgs` reads back the target `targetWords` writes, and the words after it. -/
theorem targetArgs_words (target : String) (rest : List String) :
    Linger.Target.Remote.targetArgs (targetWords target ++ rest) = some (target, rest) := by
  unfold targetWords
  split
  · rfl
  · rename_i dash
    have other : target ≠ "--" := by
      rintro rfl
      simp at dash
    show Linger.Target.Remote.operand (target :: rest) = some (target, rest)
    unfold Linger.Target.Remote.operand
    split
    · rename_i same
      simp only [List.cons.injEq] at same
      exact absurd same.1 other
    · rename_i same
      simp only [List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp [dash]
    · cases ‹target :: rest = []›

/-- `targetWords` writes at least one word. -/
theorem words_ne (target : String) : targetWords target ≠ [] := by
  unfold targetWords
  split <;> simp

/-- The words `targetWords` writes begin with no option a command takes before its target. -/
theorem head_words (target flag : String) (option : flag.startsWith "-" = true)
    (notEnd : flag ≠ "--") (rest : List String) :
    (targetWords target ++ rest).head? ≠ some flag := by
  unfold targetWords
  split
  · simpa using fun same => notEnd same.symm
  · rename_i dash
    simp only [List.cons_append, List.nil_append, List.head?_cons, ne_eq, Option.some.injEq]
    rintro rfl
    simp_all

/-- A target `targetWords` writes, without the option before it. -/
theorem flagged_words (flag target : String) (rest : List String)
    (option : flag.startsWith "-" = true) (notEnd : flag ≠ "--") :
    flagged flag (targetWords target ++ rest) = (false, some (target, rest)) := by
  unfold flagged
  split
  · exact absurd ‹_› (head_words target flag option notEnd rest)
  · rw [targetArgs_words]

/-- …and alone. -/
theorem flagged_words_nil (flag target : String) (option : flag.startsWith "-" = true)
    (notEnd : flag ≠ "--") : flagged flag (targetWords target) = (false, some (target, [])) := by
  simpa using flagged_words flag target [] option notEnd

/-- A target `targetWords` writes, after the option. -/
theorem flagged_flag (flag target : String) (rest : List String) :
    flagged flag (flag :: (targetWords target ++ rest)) = (true, some (target, rest)) := by
  unfold flagged
  simp [targetArgs_words]

/-- …and alone. -/
theorem flagged_flag_nil (flag target : String) :
    flagged flag (flag :: targetWords target) = (true, some (target, [])) := by
  simpa using flagged_flag flag target []

/-- `ls` reads names none of which starts with `-`, then `--porcelain` or not, as those names. -/
theorem go_plain (names : List String) (porcelain : Bool)
    (plain : ∀ name ∈ names, name.startsWith "-" = false) :
    parseLs.go (names ++ if porcelain then ["--porcelain"] else []) =
      some (porcelain, none, names) := by
  induction names with
  | nil => cases porcelain <;> rfl
  | cons name more
    ih =>
    have dash : name.startsWith "-" = false := plain name (by simp)
    have rest := ih fun other member => plain other (by simp [member])
    rw [List.cons_append]
    unfold parseLs.go
    split <;> rename_i same <;> simp only [List.cons.injEq, reduceCtorEq] at same
    · obtain ⟨rfl, -⟩ := same
      simp at dash
    · obtain ⟨rfl, -⟩ := same
      simp at dash
    · obtain ⟨rfl, -⟩ := same
      simp at dash
    · obtain ⟨rfl, rfl⟩ := same
      simp [dash, rest]

/-- **The command line help spells makes the request it names**: each line `Request.argv` writes,
of a request it writes as it is (`Request.Spelled`), parses as that request. -/
theorem parse_argv (request : Request) (spelled : request.Spelled) :
    parse request.argv = some request := by
  cases request with
  | attach readOnly target command =>
    cases readOnly
    · show parseOp .attach (targetWords target ++ command) = _
      simp only [parseOp]
      rw [flagged_words _ _ _ (by simp) (by decide)]
    · have : command = [] := spelled rfl
      subst this
      show parseOp .attach ("--read-only" :: (targetWords target ++ [])) = _
      simp only [parseOp]
      rw [flagged_flag]
  | list view =>
    cases view with
    | summary => rfl
    | resurrect => rfl
    | every porcelain hosts =>
      cases hosts with
      | none => cases porcelain <;> rfl
      | some hosts =>
        cases hosts with
        | nil =>
          cases porcelain <;>
            simp [Request.argv, parse, Commands.lookup, Commands.table, parseOp, parseView, parseLs,
              parseLs.go]
        | cons host more =>
          simp only [Request.Spelled, reduceCtorEq, false_or] at spelled
          obtain ⟨split, dash⟩ := spelled
          cases porcelain <;>
            simp [Request.argv, parse, Commands.lookup, Commands.table, parseOp, parseView, parseLs,
              parseLs.go, dash, split]
    | named porcelain names =>
      cases names with
      | nil => exact absurd rfl spelled
      | cons name more =>
        by_cases dashed : (name :: more).any (·.startsWith "-") = true
        · cases porcelain <;>
            simp [Request.argv, dashed, parse, Commands.lookup, Commands.table, parseOp, parseView,
              parseLs, parseLs.go]
        · have plain : ∀ n ∈ name :: more, n.startsWith "-" = false := by simpa using dashed
          have go := go_plain (name :: more) porcelain plain
          rw [List.cons_append] at go
          have first : name.startsWith "-" = false := plain name (by simp)
          have summary : name ≠ "--summary" := by
            rintro rfl; simp at first
          have resurrect : name ≠ "--resurrect" := by
            rintro rfl; simp at first
          simp only [Request.argv, dashed, Bool.false_eq_true, ↓reduceIte]
          simp only [parse, Commands.lookup, Commands.table, List.find?, parseOp]
          simp [parseView, parseLs, go, summary, resurrect]
  | start target program args => rfl
  | resume target => rfl
  | send target input =>
    cases input with
    | stdin => rfl
    | text words =>
      obtain ⟨some, notDash⟩ := spelled
      simp [Request.argv, parse, Commands.lookup, Commands.table, parseOp, some, notDash]
  | detach target => rfl
  | kill target => rfl
  | rename target new => rfl
  | capture history target =>
    cases history
    · show parseOp .capture (targetWords target) = _
      simp only [parseOp]
      rw [flagged_words_nil _ _ (by simp) (by decide)]
    · show parseOp .capture ("--history" :: targetWords target) = _
      simp only [parseOp]
      rw [flagged_flag_nil]
  | resize target cols rows =>
    obtain ⟨cols, rows⟩ := spelled
    simp [Request.argv, parse, Commands.lookup, Commands.table, parseOp, parseSize, Nat.toNat?_repr,
      cols, rows]
  | wait targets =>
    obtain ⟨some, noDash⟩ := spelled
    simp [Request.argv, parse, Commands.lookup, Commands.table, parseOp, some]
    simpa using noDash
  | upgrade targets => rfl
  | serve => rfl
  | serveTable readOnly target =>
    cases readOnly
    · show parseOp .serveTable (targetWords target) = _
      simp only [parseOp]
      rw [flagged_words_nil _ _ (by simp) (by decide)]
    · show parseOp .serveTable ("--read-only" :: targetWords target) = _
      simp only [parseOp]
      rw [flagged_flag_nil]

/-- The entry gives the session CLI a command line as it is when its first word is no `attach`, or
when more than `--read-only` follows it. -/
theorem route_of_cons (word : String) (rest : List String)
    (long : word ≠ "attach" ∨ rest ≠ [] ∧ rest ≠ ["--read-only"]) :
    Entry.Route.of (word :: rest) = .session (word :: rest) := by
  unfold Entry.Route.of
  rcases long with other | ⟨some, more⟩ <;> simp_all

/-- …which the entry gives the session CLI as it is: no such line is empty, or `attach` alone,
read-only or not. -/
theorem route_argv (request : Request) : Entry.Route.of request.argv = .session request.argv := by
  cases request with
  | attach readOnly target
    command =>
    refine route_of_cons _ _ (Or.inr ⟨by simp [words_ne], ?_⟩)
    cases readOnly
    · intro same
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at same
      exact
        head_words target "--read-only" (by simp) (by decide) command
          (by
            rw [same]; rfl)
    · simp [words_ne]
  | list view => cases view <;> exact route_of_cons _ _ (Or.inl (by decide))
  | send target input => cases input <;> exact route_of_cons _ _ (Or.inl (by decide))
  | _ => exact route_of_cons _ _ (Or.inl (by decide))

end Linger.App.Api
