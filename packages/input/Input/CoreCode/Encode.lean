module

public import Input.CoreSpec

public section

/-! The bytes a program reads of the events a client sends, under the modes it set, as code that
runs: a key's sequence from its final byte or its VT220 number and its modifier parameter, a mouse
report in the coding the program chose, and a paste in one pass over its text into an array, which
stays linear and needs no stack as its text grows. -/

namespace Input

/-- `bytes`, after ESC when Alt is held. -/
private def withAlt (mods : Mods) (bytes : List UInt8) : List UInt8 :=
  if mods.alt then 0x1B :: bytes else bytes

/-- Numbers as a control sequence writes its parameters: each in decimal, with `;` between them. -/
private def params : List Nat → List UInt8
  | [] => []
  | n :: rest => Seq.decimal n ++ rest.flatMap fun k => 0x3B :: Seq.decimal k

/-- A control sequence: `CSI`, the parameters `ps` and the final byte `final`. -/
private def csi (ps : List Nat) (final : UInt8) : List UInt8 :=
  0x1B :: 0x5B :: (params ps ++ [final])

/-- A key whose sequence ends in `final`: without modifiers `SS3 final` when `ss3` and `CSI final`
else, and with them `CSI 1 ; param final`. -/
private def finalKey (ss3 : Bool) (mods : Mods) (final : UInt8) : List UInt8 :=
  if mods.param = 1 then [0x1B, if ss3 then 0x4F else 0x5B, final] else csi [1, mods.param] final

/-- A key of VT220's `CSI n ~`, and with modifiers `CSI n ; param ~`. -/
private def tildeKey (mods : Mods) (n : Nat) : List UInt8 :=
  csi (if mods.param = 1 then [n] else [n, mods.param]) 0x7E

/-- F`n + 1`: F1 to F4 end in `P` to `S`, and F5 to F12 are VT220's 15, 17 to 21, 23 and 24. -/
private def functionKey (mods : Mods) (n : Fin 12) : List UInt8 :=
  match n.val with
  | 0 => finalKey true mods 0x50
  | 1 => finalKey true mods 0x51
  | 2 => finalKey true mods 0x52
  | 3 => finalKey true mods 0x53
  | 4 => tildeKey mods 15
  | 5 => tildeKey mods 17
  | 6 => tildeKey mods 18
  | 7 => tildeKey mods 19
  | 8 => tildeKey mods 20
  | 9 => tildeKey mods 21
  | 10 => tildeKey mods 23
  | _ => tildeKey mods 24

/-- The bytes of a key with the modifiers `mods`, under the modes `m`. -/
private def keyBytes (m : Modes) (mods : Mods) : Named → List UInt8
  | .char c =>
    if printing c then
      withAlt mods (String.utf8EncodeChar (if mods.ctrl then Named.ctrlChar c else c))
    else []
  | .enter => withAlt mods [0x0D]
  | .tab => if mods.shift then [0x1B, 0x5B, 0x5A] else withAlt mods [0x09]
  | .backspace => withAlt mods [if mods.ctrl then 0x08 else 0x7F]
  | .escape => withAlt mods [0x1B]
  | .up => finalKey m.appCursor mods 0x41
  | .down => finalKey m.appCursor mods 0x42
  | .right => finalKey m.appCursor mods 0x43
  | .left => finalKey m.appCursor mods 0x44
  | .home => finalKey m.appCursor mods 0x48
  | .end_ => finalKey m.appCursor mods 0x46
  | .insert => tildeKey mods 2
  | .delete => tildeKey mods 3
  | .pageUp => tildeKey mods 5
  | .pageDown => tildeKey mods 6
  | .f n => functionKey mods n

/-- `bytes` and the UTF-8 bytes of `c`. -/
private def pushChar (bytes : Array UInt8) (c : Char) : Array UInt8 :=
  (String.utf8EncodeChar c).foldl Array.push bytes

/-- A character of a paste between the bracketed paste markers: itself, HT, CR and LF among them,
but the picture of any other control. -/
private def bracketedStep (bytes : Array UInt8) (c : Char) : Array UInt8 :=
  pushChar bytes (if printing c || c = '\t' || c = '\r' || c = '\n' then c else controlPicture c)

/-- A character of a paste typed, the flag saying whether the one before it was CR: CR, and LF but
right after CR, the CR that Enter sends, any other control but HT its picture, and the rest
itself. -/
private def typedStep (state : Array UInt8 × Bool) (c : Char) : Array UInt8 × Bool :=
  if c = '\n' then (if state.2 then state.1 else state.1.push 0x0D, false)
  else
    if c = '\r' then (state.1.push 0x0D, true)
    else (pushChar state.1 (if printing c || c = '\t' then c else controlPicture c), false)

/-- The bytes of a paste: between the markers while bracketed paste is on, and typed else. -/
private def pasted (m : Modes) (text : String) : List UInt8 :=
  if m.bracketedPaste then
    (text.foldl bracketedStep (Seq.bytes .pasteStart).toArray ++
        (Seq.bytes .pasteEnd).toArray).toList
  else (text.foldl typedStep (#[], false)).1.toList

/-- A report in SGR's coding: `CSI <`, the code and the position, and `M`, or `m` for a release. -/
private def sgrReport (release : Bool) (code x y : Nat) : List UInt8 :=
  0x1B :: 0x5B :: 0x3C :: (params [code, x, y] ++ [if release then 0x6D else 0x4D])

/-- The bytes of a mouse event, under the modes `m`. -/
private def mouseBytes (m : Modes) (e : Mouse) : List UInt8 :=
  if m.tracking.reports e then
    match m.coding with
    | .x10 =>
      if e.column + 1 ≤ 223 ∧ e.row + 1 ≤ 223 then
        [0x1B, 0x5B, 0x4D, UInt8.ofNat (32 + Mouse.code m e), UInt8.ofNat (33 + e.column),
          UInt8.ofNat (33 + e.row)]
      else []
    | .utf8 =>
      if e.column + 1 ≤ 2015 ∧ e.row + 1 ≤ 2015 then
        [0x1B, 0x5B, 0x4D] ++ Seq.wide (Mouse.code m e) ++ Seq.wide (e.column + 1) ++
          Seq.wide (e.row + 1)
      else []
    | .sgr => sgrReport (e.action == .release) (Mouse.code m e) (e.column + 1) (e.row + 1)
    | .urxvt => csi [32 + Mouse.code m e, e.column + 1, e.row + 1] 0x4D
    | .pixels =>
      match e.pixels with
      | some (x, y) => sgrReport (e.action == .release) (Mouse.code m e) x y
      | none => []
  else []

/-- **The bytes a program reads of an event**, under the modes `m`: a key's, a paste's, written in
one pass over its text, and a mouse event's. -/
def encode (m : Modes) : Event → List UInt8
  | .key k mods => keyBytes m mods k
  | .paste text => pasted m text
  | .mouse e => mouseBytes m e

end Input
