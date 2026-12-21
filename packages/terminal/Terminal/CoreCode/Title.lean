module

public import Terminal.CoreCode.Parser
import Terminal.CoreCode.Render
import Terminal.CoreCode.Cut

public section

/-! # Terminal.Title — safe title updates

`Title` emits bounded OSC 2 updates at complete parser boundaries. It accepts
arbitrary text; application-specific title composition stays with its caller. -/

namespace Terminal.Title

open Terminal.Vt (Parser)
open Terminal.Render

/-- Unicode scalar budget shared with callers that reserve parts of a title. -/
def maxChars : Nat := 500

/-- Bound an OSC payload to `maxChars` characters between glyphs (`Cut.glyphs`), C1 controls
replaced as well as C0 and DEL: five hundred characters occupy at most 2000 UTF-8 bytes, below
the parser's OSC limit even with its `2;` prefix. -/
def payload (title : String) : List Char :=
  Cut.glyphs (fun _ => 1) maxChars (title.toList.map Render.textChar)

/-- Set the title, with all externally supplied content confined to the payload. -/
def ansi (title : String) : Bytes := [0x1B, 0x5D, 0x32, 0x3B] ++ utf8s (payload title) ++ [0x07]

/-- `ansi title` if the parser `observer` stands at a boundary, and no bytes otherwise. -/
def update (observer : Parser) (title : String) : Bytes :=
  if observer.atBoundary then ansi title else []

end Terminal.Title
