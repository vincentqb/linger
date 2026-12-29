module

public import Terminal.CoreSpec

public section

namespace Terminal.Cut

open Terminal.Vt.Ref (Typing)

def glyphCount (size : Char → Nat) (room : Nat) (t : Typing) (i last used : Nat) : List Char → Nat
  | [] => i
  | c :: cs =>
    if used + size c ≤ room then
      glyphCount size room (t.type c) (i + 1) (if t.joins c then last else i) (used + size c) cs
    else if t.joins c then last else i

def glyphs (size : Char → Nat) (room : Nat) (cs : List Char) : List Char :=
  cs.take (glyphCount size room Typing.start 0 0 0 cs)

def title (bs : List UInt8) : Option String :=
  (Vt.Ref.titleText bs).map fun cs => String.ofList (glyphs Char.utf8Size Vt.Ref.titleCap cs)

def kept (p : List UInt8) : List UInt8 :=
  match Vt.Ref.titleText (p.drop 2) with
  | some text =>
    p.take 2 ++ (glyphs Char.utf8Size Vt.Ref.titleCap text).flatMap String.utf8EncodeChar
  | none => p

end Terminal.Cut
