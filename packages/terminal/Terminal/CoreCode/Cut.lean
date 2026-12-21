module

public import Terminal.CoreSpec

public section

/-! # Terminal.Cut — a text cut between glyphs

One linear pass gives the longest start of a text within a room that ends between glyphs, the
specification's `Vt.Ref.glyphsWithin` (`Terminal/Proofs/Cut.lean`). The title a run sets, what
clients are shown of it, the title a restored terminal keeps and the titles linger writes are each
cut by it. -/

namespace Terminal.Cut

open Terminal.Vt.Ref (Typing)

/-- How many characters of `cs` the longest start within `room` that ends between glyphs takes,
each taking what `size` gives it: after `i` characters that took `used`, with the reference at `t`
as it types them, and `last` the most characters before a glyph so far. -/
def glyphCount (size : Char → Nat) (room : Nat) (t : Typing) (i last used : Nat) : List Char → Nat
  | [] => i
  | c :: cs =>
    if used + size c ≤ room then
      glyphCount size room (t.type c) (i + 1) (if t.joins c then last else i) (used + size c) cs
    else if t.joins c then last else i

/-- The longest start of `cs` within `room` that ends between glyphs, each character taking what
`size` gives it (`Vt.Ref.glyphsWithin`). -/
def glyphs (size : Char → Nat) (room : Nat) (cs : List Char) : List Char :=
  cs.take (glyphCount size room Typing.start 0 0 0 cs)

/-- The title a run sets from the bytes an OSC keeps of its text, `bs`: their text as the terminal
reads it (`Vt.Ref.titleText`), cut between glyphs to `Vt.Ref.titleCap` bytes, or `none` when it is
not UTF-8. -/
def title (bs : List UInt8) : Option String :=
  (Vt.Ref.titleText bs).map fun cs => String.ofList (glyphs Char.utf8Size Vt.Ref.titleCap cs)

/-- What clients are shown of a title's payload `p`, its number and `;` and then its text, as the
terminal keeps it: the text cut as `title` cuts it, or `p` itself when it is not UTF-8. -/
def kept (p : List UInt8) : List UInt8 :=
  match Vt.Ref.titleText (p.drop 2) with
  | some text =>
    p.take 2 ++ (glyphs Char.utf8Size Vt.Ref.titleCap text).flatMap String.utf8EncodeChar
  | none => p

end Terminal.Cut
