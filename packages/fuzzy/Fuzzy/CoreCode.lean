module

public import Fuzzy.CoreSpec

public section

namespace Fuzzy

inductive CaseMode where
  | sensitive
  | insensitive
  | smart
  deriving BEq, Repr

def CaseMode.fold (mode : CaseMode) (query : String) : Char → Char :=
  match mode with
  | .sensitive => id
  | .insensitive => Char.toLower
  | .smart => if query.toList.any Char.isUpper then id else Char.toLower

structure Scoring where
  word : Int := 4
  adjacent : Int := 8
  gap : Int := -1
  deriving BEq, Repr

structure Config where
  caseMode : CaseMode := .insensitive
  scoring : Scoring := {}
  deriving BEq, Repr

private structure Cell where
  gap : Option Alignment := none
  adjacent : Option Alignment := none
  deriving Inhabited

private def best : Option Alignment → Option Alignment → Option Alignment
  | none, b => b
  | a, none => a
  | some a, some b => some (if a.score ≥ b.score then a else b)

private def prepend (mark : Bool) (score : Int) (answer : Option Alignment) : Option Alignment :=
  answer.map fun a => ⟨a.score + score, mark :: a.marks⟩

private def emptyRow : Nat → List Cell
  | 0 => [{ gap := some ⟨0, []⟩, adjacent := some ⟨0, []⟩ }]
  | n + 1 =>
    let tail := emptyRow n
    let answer := prepend false 0 (tail.headD default).gap
    { gap := answer, adjacent := answer } :: tail

private def letters (word : Int) (fold : Char → Char) (previous : Char) :
    List Char → List (Char × Int)
  | [] => []
  | c :: cs =>
    let bonus :=
      if
          [' ', '-', '_', '.', '/', '@', ':'].contains previous ||
            (previous.isLower && c.isUpper) then
        word
      else 0
    (fold c, bonus) :: letters word fold c cs

private def row (scoring : Scoring) (q : Char) : List (Char × Int) → List Cell → List Cell
  | [], _ => [default]
  | (c, bonus) :: target, next =>
    let suffix := next.tail
    let tail := row scoring q target suffix
    let skipped := prepend false scoring.gap (tail.headD default).gap
    let taken := if q == c then (suffix.headD default).adjacent else none
    { gap := best (prepend true bonus taken) skipped,
      adjacent := best (prepend true (bonus + scoring.adjacent) taken) skipped } ::
      tail

private def table (scoring : Scoring) : List Char → List (Char × Int) → List Cell
  | [], target => emptyRow target.length
  | q :: qs, target => row scoring q target (table scoring qs target)

def alignWith (config : Config) (query target : String) : Option Alignment :=
  let fold := config.caseMode.fold query
  ((table config.scoring (query.toList.map fold)
          (letters config.scoring.word fold ' ' target.toList)).headD
      default).gap

def align (query target : String) : Option Alignment := alignWith {} query target

end Fuzzy
