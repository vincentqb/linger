module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreCode.Commands
import Terminal.CoreSpec

public section

/-! # Linger.App.Api — a command line as a request, and a request as what it does

**The model is the interface.** A command line names its operation by its command's word, the
row `Commands.lookup` finds, and `parse` reads the words after it as its command line, in POSIX's
utility syntax, and that line as that operation's typed `Request`, or as no request, a usage error;
`plan` gives the transition the request takes, the message it sends each session's daemon or the
pure step it runs, which the command line's shell and the Lean API execute and no other path does;
and `answer` gives what the command exits with, from what it found (`cli_one_meaning`,
`cli_orthogonal`). -/

namespace Linger.App.Api

/-- **The options a command line gives before its operands**, of the options its row takes
(`allowed`), each a flag, and the words after them: each word that is one of `allowed` an option,
each a later one than the one before it, so that each is given once and in its row's order, up to
`--`, the first word that does not start with `-` or the end; `none` at any other word that starts
with `-`, `-` alone included. -/
def readOptions (allowed : List String) : List String → Option (List String × List String)
  | [] => some ([], [])
  | word :: rest =>
    match allowed.dropWhile (· ≠ word) with
    | _ :: later =>
      (readOptions later rest).map fun (options, operands) => (word :: options, operands)
    | [] => if word = "--" ∨ word.startsWith "-" = false then some ([], word :: rest) else none

/-- The operands after a command line's options: those after `--`, which ends them, or the words
as they are, and whether `--` ended them. -/
def endOptions : List String → Bool × List String
  | "--" :: operands => (true, operands)
  | operands => (false, operands)

/-- A command line's operands as its names and the words after them, as many names as its row
reads (`Commands.Named`), or `none` when there are fewer operands. -/
def splitNames : Commands.Named → List String → Option (List String × List String)
  | .first count, operands =>
    if count ≤ operands.length then some (operands.take count, operands.drop count) else none
  | .all, operands => some (operands, [])

/-- **A command's words as its command line** (`Commands.Line`): the options it gives
(`readOptions`), its operands after `--` or not (`endOptions`), and of them its names and the words
after them (`splitNames`); `none` for a name that starts with `-` with no `--` before it, which
would read as an option. -/
def readLine (command : Commands.Command) (args : List String) : Option Commands.Line :=
  match readOptions command.options args with
  | none => none
  | some (options, rest) =>
    match splitNames command.named (endOptions rest).2 with
    | none => none
    | some (names, words) =>
      if (endOptions rest).1 = false ∧ names.any (·.startsWith "-") = true then none
      else some ⟨command.word, options, names, words⟩

/-- A size the emulator keeps as it is, 1 to 1000, so that the pty cannot disagree with it, in plain
decimal, its one spelling, as `toString` writes it. -/
def parseSize (text : String) : Option Nat :=
  match text.toNat? with
  | some n => if toString n = text ∧ Terminal.Vt.clampDim n = n then some n else none
  | none => none

/-- What `ls` reports for its options and names: `--summary` or `--resurrect` alone, a listing of
every session, the remotes file's hosts' too with `-r`, or of the named ones. -/
def listView : List String → List String → Option View
  | ["--summary"], [] => some .summary
  | ["--resurrect"], [] => some .resurrect
  | [], [] => some (.every false false)
  | ["--porcelain"], [] => some (.every true false)
  | ["-r"], [] => some (.every false true)
  | ["-r", "--porcelain"], [] => some (.every true true)
  | [], names@(_ :: _) => some (.named false names)
  | ["--porcelain"], names@(_ :: _) => some (.named true names)
  | _, _ => none

/-- **A command line as its operation's request**, or `none` for a line it does not take. -/
def ofLine : Commands.Op → Commands.Line → Option Request
  | .attach, ⟨_, [], [target], command⟩ => some (.attach false target command)
  | .attach, ⟨_, ["--read-only"], [target], []⟩ => some (.attach true target [])
  | .list, ⟨_, options, names, []⟩ => (listView options names).map .list
  | .start, ⟨_, [], [target], program :: args⟩ => some (.start target program args)
  | .resume, ⟨_, [], [target], []⟩ => some (.resume target)
  | .send, ⟨_, [], [target], [text]⟩ =>
    some (.send target (if text = "-" then .stdin else .text text))
  | .detach, ⟨_, [], [target], []⟩ => some (.detach target)
  | .kill, ⟨_, [], [target], []⟩ => some (.kill target)
  | .rename, ⟨_, [], [target, new], []⟩ => some (.rename target new)
  | .capture, ⟨_, [], [target], []⟩ => some (.capture false target)
  | .capture, ⟨_, ["--history"], [target], []⟩ => some (.capture true target)
  | .resize, ⟨_, [], [target], [cols, rows]⟩ =>
    match parseSize cols, parseSize rows with
    | some cols, some rows => some (.resize target cols rows)
    | _, _ => none
  | .wait, ⟨_, [], targets@(_ :: _), []⟩ => some (.wait targets)
  | .serve, ⟨_, [], [], []⟩ => some .serve
  | .serveTable, ⟨_, [], [target], []⟩ => some (.serveTable false target)
  | .serveTable, ⟨_, ["--read-only"], [target], []⟩ => some (.serveTable true target)
  | _, _ => none

/-- The request a session command line makes: its first word's command (`Commands.lookup`), and
the rest as that command's line (`readLine`) its operation reads (`ofLine`), so that a line makes a
request exactly when it is the request's line, as it is written or with `--` before its operands
(`cli_orthogonal`). -/
def parse : List String → Option Request
  | word :: args =>
    (Commands.lookup word).bind fun command =>
      (readLine command args).bind fun line => ofLine command.op line
  | [] => none

/-- The transition a request takes: what its operation means, `Request.act`, the one definition
of it (`cli_one_meaning`). -/
def plan (request : Request) : Act := request.act

/-- What a command answers, whose code is its exit status, for what it found: the answer true of
it, `Found.answer`, the one definition of it. -/
def answer (found : Found) : Os.Answer := found.answer

/-- What the command line writes to standard error for what a command says: `linger: ` and the
text on a line of its own, each character as `Said.drawn` writes it. -/
def Said.render (said : Said) : String :=
  (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text.map Said.drawn ++ "\n"

end Linger.App.Api
