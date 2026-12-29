module

public import Linger.App.CoreSpec.Commands
import Linger.App.CoreCode.Commands
import Terminal.CoreSpec

public section

namespace Linger.App.Api

def readOptions (allowed : List String) : List String → Option (List String × List String)
  | [] => some ([], [])
  | word :: rest =>
    match allowed.dropWhile (· ≠ word) with
    | _ :: later =>
      (readOptions later rest).map fun (options, operands) => (word :: options, operands)
    | [] => if word = "--" ∨ word.startsWith "-" = false then some ([], word :: rest) else none

def endOptions : List String → Bool × List String
  | "--" :: operands => (true, operands)
  | operands => (false, operands)

def splitNames : Commands.Named → List String → Option (List String × List String)
  | .first count, operands =>
    if count ≤ operands.length then some (operands.take count, operands.drop count) else none
  | .all, operands => some (operands, [])

def readLine (command : Commands.Command) (args : List String) : Option Commands.Line :=
  match readOptions command.options args with
  | none => none
  | some (options, rest) =>
    match splitNames command.named (endOptions rest).2 with
    | none => none
    | some (names, words) =>
      if (endOptions rest).1 = false ∧ names.any (·.startsWith "-") = true then none
      else some ⟨command.word, options, names, words⟩

def parseSize (text : String) : Option Nat :=
  match text.toNat? with
  | some n => if toString n = text ∧ Terminal.Vt.clampDim n = n then some n else none
  | none => none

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

def parse : List String → Option Request
  | word :: args =>
    (Commands.lookup word).bind fun command =>
      (readLine command args).bind fun line => ofLine command.op line
  | [] => none

def plan (request : Request) : Act := request.act

def answer (found : Found) : Os.Answer := found.answer

def Said.render (said : Said) : String :=
  (if said.fresh then "\r\n" else "") ++ "linger: " ++ said.text.map Said.drawn ++ "\n"

end Linger.App.Api
