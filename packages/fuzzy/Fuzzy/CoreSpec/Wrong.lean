module

public import Fuzzy.CoreSpec

public section

/-! # The fuzzy matcher's wrong parts

The wrong matchers the kills put in place of the matcher, over `Fuzzy.CoreSpec`, each a matcher
whose alignments it marks wrong. `Challenge.lean` imports this module for its kills. Bodies are
exposed: each definition here is its own specification. -/

namespace Fuzzy

/-- A wrong matcher: `align`, with one mark more than its target has characters after each of
its alignments' marks. The headline about alignments rejects it at an empty query against an
empty target, whose one alignment it gives a mark where the target has no character. -/
@[expose]
def overmarks (align : String → String → Option Alignment) (query target : String) :
    Option Alignment := (align query target).map fun a => { a with marks := a.marks ++ [false] }

/-- A wrong matcher: `align`, with each of its alignments' marks cleared, as if it matched no
character of the target. The headline about alignments rejects it at a query of one character
against itself, whose alignment then spells nothing of the query. -/
@[expose]
def unmarked (align : String → String → Option Alignment) (query target : String) :
    Option Alignment :=
  (align query target).map fun a => { a with marks := a.marks.map fun _ => false }

end Fuzzy
