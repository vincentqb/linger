module

public import Terminal.CoreCode.Parser
import Terminal.CoreCode.Render
import Terminal.CoreCode.Cut

public section

namespace Terminal.Title

open Terminal.Vt (Parser)
open Terminal.Render

def maxChars : Nat := 500

def payload (title : String) : List Char :=
  Cut.glyphs (fun _ => 1) maxChars (title.toList.map Render.textChar)

def ansi (title : String) : Bytes := [0x1B, 0x5D, 0x32, 0x3B] ++ utf8s (payload title) ++ [0x07]

def update (observer : Parser) (title : String) : Bytes :=
  if observer.atBoundary then ansi title else []

end Terminal.Title
