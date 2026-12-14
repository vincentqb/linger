module

public import Linger.App.CoreSpec.Commands
import all Linger.App.CoreCode.Api
import all Linger.App.CoreCode.Commands
import all Linger.App.Proofs.Commands
import all Linger.Session.Proofs.Wire
import Std.Data.String.ToNat

/-! # A command line as a request, and a request as what it does

A command line is its command's word, the options it gives, each a flag of its row's in its row's
order, and its operands, after `--` or not (`readLine`), whose names and words its operation reads
as one request (`ofLine`). So a command line makes a request exactly when it is that request's line
as it is written or with `--` before its operands (`parse_iff`), each request's line is its row's,
no two requests take one transition of the same sessions (`act_inj`), each option a row lists is in
some request's line, a request takes the transition its operation means, and a command answers what
is true of what it found. -/

open List

namespace Linger.App.Api

/-! ## Options -/

/-- `readOptions` of options that are flags reads no option from words whose first word, if any,
is `--` or does not start with `-`. -/
theorem readOptions_stop {allowed rest : List String}
    (flags : ∀ option ∈ allowed, option ≠ "--" ∧ option.startsWith "-" = true)
    (stops : ∀ word more, rest = word :: more → word = "--" ∨ word.startsWith "-" = false) :
    readOptions allowed rest = some ([], rest) := by
  cases rest with
  | nil => rfl
  | cons word
    more =>
    have other : ∀ option ∈ allowed, option ≠ word := by
      intro option member same
      obtain ⟨ne, dash⟩ := flags option member
      rcases stops word more rfl with stop | plain
      · exact ne (same.trans stop)
      · simp [same, plain] at dash
    have absent : allowed.dropWhile (· ≠ word) = [] := by
      induction allowed with
      | nil => rfl
      | cons first others
        ih =>
        rw [List.dropWhile_cons_of_pos (by simpa using other first (List.mem_cons_self ..))]
        exact
          ih (fun option member => flags option (List.mem_cons_of_mem _ member))
            (fun option member => other option (List.mem_cons_of_mem _ member))
    simp only [readOptions, absent]
    exact ite_eq_left (stops word more rfl)

/-- An option of a list of options in a row's order is found in the row, and the rest of them
after it. -/
theorem dropWhile_ne {option : String} {options allowed : List String}
    (sub : option :: options <+ allowed) :
    ∃ later, allowed.dropWhile (· ≠ option) = option :: later ∧ options <+ later := by
  induction allowed with
  | nil => exact absurd sub (by simp)
  | cons first allowed ih =>
    by_cases same : first = option
    · subst same
      exact ⟨allowed, by simp, List.cons_sublist_cons.mp sub⟩
    · rw [List.dropWhile_cons_of_pos (by simpa using same)]
      refine ih ((List.sublist_cons_iff.mp sub).resolve_right ?_)
      rintro ⟨rest, eq, -⟩
      exact same (List.cons.inj eq).1.symm

/-- **Options a row takes, in its order, each a flag, read back**, before words `readOptions`
stops at. -/
theorem readOptions_append {allowed options rest : List String} (sub : options <+ allowed)
    (flags : ∀ option ∈ allowed, option ≠ "--" ∧ option.startsWith "-" = true)
    (stops : ∀ word more, rest = word :: more → word = "--" ∨ word.startsWith "-" = false) :
    readOptions allowed (options ++ rest) = some (options, rest) := by
  induction options generalizing allowed with
  | nil => exact readOptions_stop flags stops
  | cons option options ih =>
    obtain ⟨later, drop, sub'⟩ := dropWhile_ne sub
    have suffix : later <:+ allowed :=
      (List.suffix_cons option later).trans (drop ▸ List.dropWhile_suffix _)
    rw [List.cons_append, readOptions, drop]
    simp only [ih sub' (fun other member => flags other (suffix.subset member)), Option.map_some]

/-- The options `readOptions` reads are the words before the rest it leaves. -/
theorem readOptions_some {allowed args options rest : List String}
    (read : readOptions allowed args = some (options, rest)) : args = options ++ rest := by
  induction args generalizing allowed options rest with
  | nil =>
    simp only [readOptions, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    rfl
  | cons word more ih =>
    rw [readOptions] at read
    split at read
    · obtain ⟨⟨read', left⟩, found, same⟩ := Option.map_eq_some_iff.mp read
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [ih found]
      rfl
    · split at read
      · simp only [Option.some.injEq, Prod.mk.injEq] at read
        obtain ⟨rfl, rfl⟩ := read
        rfl
      · exact absurd read (by simp)

/-! ## Operands -/

/-- The words after a command line's options are its operands, after `--` when `endOptions` says
`--` ended its options. -/
theorem endOptions_eq (rest : List String) :
    rest = (if (endOptions rest).1 then ["--"] else []) ++ (endOptions rest).2 := by
  unfold endOptions
  split <;> simp

/-- `--` ends a command line's options. -/
theorem endOptions_ended (operands : List String) :
    endOptions ("--" :: operands) = (true, operands) := rfl

/-- Operands that do not begin with `--` are the words as they are. -/
theorem endOptions_plain {operands : List String} (plain : ∀ more, operands ≠ "--" :: more) :
    endOptions operands = (false, operands) := by
  unfold endOptions
  split
  · exact absurd rfl (plain _)
  · rfl

/-- A command line's names and the words after them are its operands. -/
theorem splitNames_some {named : Commands.Named} {operands names words : List String}
    (parsed : splitNames named operands = some (names, words)) : operands = names ++ words := by
  cases named with
  | first count =>
    simp only [splitNames] at parsed
    split at parsed
    · simp only [Option.some.injEq, Prod.mk.injEq] at parsed
      obtain ⟨rfl, rfl⟩ := parsed
      exact (List.take_append_drop count operands).symm
    · exact absurd parsed (by simp)
  | all =>
    simp only [splitNames, Option.some.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    simp

/-- As many names as a row reads, and the words after them, read back. -/
theorem splitNames_fits {named : Commands.Named} {names words : List String}
    (fits : named.Fits names words) : splitNames named (names ++ words) = some (names, words) := by
  cases named with
  | first count =>
    simp only [Commands.Named.Fits] at fits
    subst fits
    simp [splitNames]
  | all =>
    simp only [Commands.Named.Fits] at fits
    subst fits
    simp [splitNames]

/-! ## A command line -/

/-- **What a command's words read as is their line**, as it is written or with `--` before its
operands, of the command's word. -/
theorem readLine_some {command : Commands.Command} {args : List String} {line : Commands.Line}
    (read : readLine command args = some line) :
    line.word = command.word ∧ (args = line.render.tail ∨ args = line.ended.tail) := by
  unfold readLine at read
  split at read
  · exact absurd read (by simp)
  · rename_i options rest found
    split at read
    · exact absurd read (by simp)
    · rename_i names words named
      split at read
      · exact absurd read (by simp)
      · rename_i plain
        simp only [Option.some.injEq] at read
        subst read
        refine ⟨rfl, ?_⟩
        have args_eq := readOptions_some found
        have operands := splitNames_some named
        have ended := endOptions_eq rest
        simp only [Commands.Line.render, Commands.Line.ended, List.tail_cons]
        cases e : (endOptions rest).1
        · have dash : names.any (·.startsWith "-") = false := by simpa [e] using plain
          left
          rw [args_eq, ended, e, ← operands, dash]
        · right
          rw [args_eq, ended, e, ← operands]
          simp

/-- **A command line of a row reads back**, as it is written and with `--` before its operands:
its row's word, options its row lists, in its row's order, each a flag, as many names as its row
reads, and no words after no names. -/
theorem readLine_line {command : Commands.Command} {line : Commands.Line}
    (word : line.word = command.word) (sub : line.options <+ command.options)
    (flags : ∀ option ∈ command.options, option ≠ "--" ∧ option.startsWith "-" = true)
    (fits : command.named.Fits line.names line.words)
    (nameless : line.names = [] → line.words = []) :
    readLine command line.render.tail = some line ∧
      readLine command line.ended.tail = some line := by
  have same : (⟨command.word, line.options, line.names, line.words⟩ : Commands.Line) = line := by
    rw [← word]
  have ended : readLine command line.ended.tail = some line := by
    have read :=
      readOptions_append (allowed := command.options) sub flags (rest :=
        "--" :: (line.names ++ line.words))
        (by
          intro word more eq
          exact Or.inl (List.cons.inj eq).1.symm)
    simp only [Commands.Line.ended, List.tail_cons, readLine, read, endOptions_ended,
      splitNames_fits fits, Bool.true_eq_false, false_and, ↓reduceIte, same]
  refine ⟨?_, ended⟩
  by_cases dash : line.names.any (·.startsWith "-") = true
  · simpa [Commands.Line.render, Commands.Line.ended, dash] using ended
  · have plain : ∀ name ∈ line.names, name.startsWith "-" = false := by simpa using dash
    have first :
      ∀ word more, line.names ++ line.words = word :: more → word.startsWith "-" = false := by
      intro word more eq
      cases names : line.names with
      | nil => simp [names, nameless names] at eq
      | cons name others =>
        rw [names, List.cons_append] at eq
        rw [← (List.cons.inj eq).1]
        exact plain name (by simp [names])
    have read :=
      readOptions_append (allowed := command.options) sub flags (rest := line.names ++ line.words)
        (fun word more eq => Or.inr (first word more eq))
    have operands : endOptions (line.names ++ line.words) = (false, line.names ++ line.words) :=
      endOptions_plain
        (fun more eq => by
          have := first "--" more eq
          simp at this)
    simp only [Commands.Line.render, dash, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.tail_cons, readLine, read, operands, splitNames_fits fits, true_and, same]

/-! ## A command line's request -/

/-- A size `parseSize` reads is written in plain decimal and kept by the emulator. -/
theorem parseSize_some {text : String} {size : Nat} (parsed : parseSize text = some size) :
    toString size = text ∧ Terminal.Vt.clampDim size = size := by
  unfold parseSize at parsed
  split at parsed
  · split at parsed
    · rename_i n _ canonical
      simp only [Option.some.injEq] at parsed
      subst parsed
      exact canonical
    · exact absurd parsed (by simp)
  · exact absurd parsed (by simp)

/-- A size the emulator keeps reads back from plain decimal. -/
theorem parseSize_repr {size : Nat} (kept : Terminal.Vt.clampDim size = size) :
    parseSize size.repr = some size := by
  simp [parseSize, Nat.toString_eq_repr, Nat.toNat?_repr, kept]

/-- What `ls` reads its options and names as is a listing whose line gives them. -/
theorem listView_some {options names : List String} {view : View}
    (viewed : listView options names = some view) :
    (Request.list view).Spelled ∧
      (Request.list view).line.options = options ∧ (Request.list view).line.names = names := by
  unfold listView at viewed
  split at viewed <;> simp only [Option.some.injEq, reduceCtorEq] at viewed <;> subst viewed <;>
    simp [Request.Spelled, Request.line]

/-- **The request a line makes is its operation's, and its line is that line**: the options, names
and words of the request's line are the line's. -/
theorem ofLine_some {op : Commands.Op} {line : Commands.Line} {request : Request}
    (made : ofLine op line = some request) :
    request.op = op ∧
      request.Spelled ∧
      request.line.options = line.options ∧
      request.line.names = line.names ∧ request.line.words = line.words := by
  unfold ofLine at made
  split at made
  all_goals
    first
    | (simp only [reduceCtorEq] at made; done)
    | ( simp only [Option.some.injEq] at made
        subst made
        simp [Request.op, Request.Spelled, Request.line]; done)
    | skip
  · obtain ⟨view, viewed, rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨spelled, options, names⟩ := listView_some viewed
    exact ⟨rfl, spelled, options, names, by cases view <;> rfl⟩
  · rename_i text
    simp only [Option.some.injEq] at made
    subst made
    by_cases dash : text = "-"
    · subst dash
      simp [Request.op, Request.Spelled, Request.line]
    · simp [Request.op, Request.Spelled, Request.line, dash]
  · split at made
    · rename_i _ _ size size'
      simp only [Option.some.injEq] at made
      subst made
      obtain ⟨colsText, colsKept⟩ := parseSize_some size
      obtain ⟨rowsText, rowsKept⟩ := parseSize_some size'
      simp [Request.op, Request.Spelled, Request.line, colsText, rowsText, colsKept, rowsKept]
    · exact absurd made (by simp)

/-- **A request's line makes it**, of its operation. -/
theorem ofLine_line (request : Request) (spelled : request.Spelled) :
    ofLine request.op request.line = some request := by
  cases request with
  | attach readOnly target command =>
    cases readOnly
    · rfl
    · simp only [Request.Spelled, forall_const] at spelled
      subst spelled
      rfl
  | list view =>
    cases view with
    | summary => rfl
    | resurrect => rfl
    | every porcelain remote => cases porcelain <;> cases remote <;> rfl
    | named porcelain names =>
      cases names with
      | nil => exact absurd rfl spelled
      | cons name more => cases porcelain <;> rfl
  | send target input =>
    cases input with
    | stdin => rfl
    | text text => simp [ofLine, Request.op, Request.line, show text ≠ "-" from spelled]
  | capture history target => cases history <;> rfl
  | resize target cols rows =>
    obtain ⟨cols', rows'⟩ := spelled
    simp [ofLine, Request.op, Request.line, parseSize_repr cols', parseSize_repr rows']
  | wait targets =>
    cases targets with
    | nil => exact absurd rfl spelled
    | cons target more => rfl
  | serveTable readOnly target => cases readOnly <;> rfl
  | _ => rfl

/-! ## The table -/

/-- Every option a row takes is a flag: it starts with `-` and is not `--`. -/
theorem table_flags :
    ∀ command ∈ Commands.table,
      ∀ option ∈ command.options, option ≠ "--" ∧ option.startsWith "-" = true := by
  simp [Commands.table]

/-- A request's line gives no words after no names. -/
theorem line_nameless (request : Request) : request.line.names = [] → request.line.words = [] := by
  cases request with
  | list view => cases view <;> simp [Request.line]
  | send target input => cases input <;> simp [Request.line]
  | _ => simp [Request.line]

/-- **Each request's line is its row's**: its row's word, options its row lists, in its row's order,
and as many names as its row reads. -/
theorem line_fits (request : Request) (spelled : request.Spelled) :
    ∃ command ∈ Commands.table,
      command.op = request.op ∧
        command.word = request.line.word ∧
        request.line.options <+ command.options ∧
        command.named.Fits request.line.names request.line.words := by
  cases request with
  | list view =>
    cases view with
    | every porcelain remote =>
      cases porcelain <;> cases remote <;>
        simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
    | named porcelain names =>
      cases porcelain <;> simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
    | _ => simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
  | send target input =>
    cases input <;> simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
  | attach readOnly =>
    cases readOnly <;> simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
  | capture history =>
    cases history <;> simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
  | serveTable readOnly =>
    cases readOnly <;> simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]
  | _ => simp [Commands.table, Request.op, Request.line, Commands.Named.Fits]

/-- **Each option a row lists is in some request's line**, of the row's operation. -/
theorem options_read :
    ∀ command ∈ Commands.table,
      ∀ option ∈ command.options,
        ∃ request : Request,
          request.Spelled ∧ request.op = command.op ∧ option ∈ request.line.options := by
  intro command member option given
  simp only [Commands.table, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at given
  · subst given
    exact ⟨.attach true "x" [], fun _ => rfl, rfl, by simp [Request.line]⟩
  · rcases given with rfl | rfl | rfl | rfl
    · exact ⟨.list (.every false true), trivial, rfl, by simp [Request.line]⟩
    · exact ⟨.list (.every true false), trivial, rfl, by simp [Request.line]⟩
    · exact ⟨.list .summary, trivial, rfl, by simp [Request.line]⟩
    · exact ⟨.list .resurrect, trivial, rfl, by simp [Request.line]⟩
  · subst given
    exact ⟨.capture true "x", trivial, rfl, by simp [Request.line]⟩
  · subst given
    exact ⟨.serveTable true "x", trivial, rfl, by simp [Request.line]⟩

/-! ## A session command line -/

/-- **A request's line makes it**, as it is written and with `--` before its operands. -/
theorem parse_line (request : Request) (spelled : request.Spelled) :
    parse request.argv = some request ∧ parse request.line.ended = some request := by
  obtain ⟨command, member, op, word, sub, fits⟩ := line_fits request spelled
  have found := Commands.lookup_word command member
  obtain ⟨render, ended⟩ :=
    readLine_line word.symm sub (table_flags command member) fits (line_nameless request)
  have made := ofLine_line request spelled
  rw [← op] at made
  constructor
  · show parse (request.line.word :: request.line.render.tail) = _
    simp only [parse, ← word, found, Option.bind_some, render, made]
  · show parse (request.line.word :: request.line.ended.tail) = _
    simp only [parse, ← word, found, Option.bind_some, ended, made]

/-- **A command line that makes a request is that request's line**, as it is written or with `--`
before its operands. -/
theorem parse_some {argv : List String} {request : Request} (parsed : parse argv = some request) :
    request.Spelled ∧ (argv = request.argv ∨ argv = request.line.ended) := by
  cases argv with
  | nil => simp [parse] at parsed
  | cons word args =>
    simp only [parse, Option.bind_eq_some_iff] at parsed
    obtain ⟨command, found, line, read, made⟩ := parsed
    obtain ⟨member, rfl⟩ := Commands.lookup_mem found
    obtain ⟨lineWord, args_eq⟩ := readLine_some read
    obtain ⟨op, spelled, options, names, words⟩ := ofLine_some made
    obtain ⟨row, rowMember, rowOp, rowWord, -, -⟩ := line_fits request spelled
    have : row = command := Commands.op_inj row rowMember command member (rowOp.trans op)
    subst this
    have same : request.line = line := by
      rcases h : request.line with ⟨w, o, n, ws⟩
      rcases line with ⟨w', o', n', ws'⟩
      simp only [h] at options names words rowWord
      simp_all
    refine ⟨spelled, ?_⟩
    simp only [Request.argv, same]
    rcases args_eq with e | e
    · left
      rw [e, ← lineWord]
      rfl
    · right
      rw [e, ← lineWord]
      rfl

/-- **A command line makes a request exactly when it is that request's line**, as it is written or
with `--` before its operands. -/
theorem parse_iff (argv : List String) (request : Request) :
    parse argv = some request ↔
      request.Spelled ∧ (argv = request.argv ∨ argv = request.line.ended) := by
  constructor
  · exact parse_some
  · rintro ⟨spelled, rfl | rfl⟩
    · exact (parse_line request spelled).1
    · exact (parse_line request spelled).2

/-- **The command line help spells makes the request it names**: each line `Request.argv` writes,
of a request it writes as it is (`Request.Spelled`), parses as that request. -/
theorem parse_argv (request : Request) (spelled : request.Spelled) :
    parse request.argv = some request := (parse_line request spelled).1

/-- **A command line that parses is a request of its first word's operation**: the row
`Commands.lookup` finds for that word. -/
theorem parse_op {argv : List String} {request : Request} (parsed : parse argv = some request) :
    (Commands.lookup (argv.headD "")).map (·.op) = some request.op := by
  cases argv with
  | nil => simp [parse] at parsed
  | cons word args =>
    simp only [parse, Option.bind_eq_some_iff] at parsed
    obtain ⟨command, found, line, -, made⟩ := parsed
    simp [found, (ofLine_some made).1]

/-! ## A request's transition -/

/-- **A request takes the transition its operation means.** -/
theorem plan_act (request : Request) : plan request = request.act := rfl

/-- **A command answers what is true of what it found.** -/
theorem answer_eq (found : Found) : answer found = found.answer := rfl

/-- Two sizes the emulator keeps that a frame carries alike are one. -/
theorem size_inj {a b : Nat} (keptA : Terminal.Vt.clampDim a = a)
    (keptB : Terminal.Vt.clampDim b = b) (same : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have := congrArg UInt32.toNat same
  simp only [UInt32.toNat_ofNat'] at this
  unfold Terminal.Vt.clampDim at keptA keptB
  omega

/-- **No two requests take one transition of the same sessions**, of requests a command line
makes. -/
theorem act_inj {request other : Request} (spelled : request.Spelled) (spelled' : other.Spelled)
    (same : request.act = other.act) (targets : request.targets = other.targets) :
    request = other := by
  rcases request with ⟨_ | _, t, c⟩ | v | ⟨t, p, a⟩ | t | ⟨t, text | _⟩ | t | t | ⟨t, n⟩ |
      ⟨_ | _, t⟩ | ⟨t, c, r⟩ | ts | _ | ⟨_ | _, t⟩ <;>
    rcases other with ⟨_ | _, t', c'⟩ | v' | ⟨t', p', a'⟩ | t' | ⟨t', text' | _⟩ | t' | t' |
      ⟨t', n'⟩ | ⟨_ | _, t'⟩ | ⟨t', c', r'⟩ | ts' | _ | ⟨_ | _, t'⟩ <;>
    simp_all [Request.act, Request.targets, Request.Spelled]
  · exact Linger.Session.Wire.text_inj (by simpa using same)
  · exact ⟨size_inj spelled.1 spelled'.1 same.1, size_inj spelled.2 spelled'.2 same.2⟩

end Linger.App.Api
