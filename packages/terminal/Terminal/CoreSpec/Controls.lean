module

public import Terminal.CoreSpec
public import Terminal.CoreSpec.Classes

public section

namespace Terminal.Vt

@[expose]
def OpenOsc (pre : List UInt8) : Prop :=
  ∃ payload,
    pre = 0x1B :: 0x5D :: payload ∧ ∀ b ∈ payload, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

@[expose]
def OpenString (pre : List UInt8) : Prop :=
  OpenOsc pre ∨
    ∃ intro data,
      pre = 0x1B :: intro :: data ∧
        (intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F) ∧
        ∀ b ∈ data, b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A ∧ (intro = 0x58 ∨ b ≠ 0x07)

@[expose]
def OpenCommand (pre : List UInt8) : Prop :=
  ∃ intro data,
    pre = 0x1B :: intro :: data ∧
      (intro = 0x50 ∨ intro = 0x5E ∨ intro = 0x5F) ∧
      ∀ b ∈ data, b ≠ 0x07 ∧ b ≠ 0x1B ∧ b ≠ 0x18 ∧ b ≠ 0x1A

@[expose]
def OpenSequence (pre : List UInt8) : Prop :=
  (∃ inter, pre = 0x1B :: inter ∧ ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∨
    ∃ body, pre = 0x1B :: 0x5B :: body ∧ ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F

@[expose]
def oscKept : Nat := 2048

namespace Ref

@[expose]
def Ends (inters : List UInt8) (final : UInt8) : Prop := inters ≠ [] ∨ (Stream.Token.esc final).Ok

@[expose]
def Opening (pre : List UInt8) : Prop :=
  (∃ inter, pre = 0x1B :: inter ∧ ∀ b ∈ inter, 0x20 ≤ b ∧ b ≤ 0x2F) ∨
    (∃ body, pre = 0x1B :: 0x5B :: body ∧ ∀ b ∈ body, 0x20 ≤ b ∧ b ≤ 0x3F) ∨
    ∃ s, OpenString s ∧ pre = s ++ [0x1B]

-- \cite{unicode}
structure Decoding where
  need : Nat
  acc : Nat
  lo : UInt8
  hi : UInt8

@[expose]
def Decoding.idle : Decoding := ⟨0, 0, 0x80, 0xBF⟩

@[expose]
def Decoding.lead (b : UInt8) : List Char × Decoding :=
  if b < 0x80 then ([Char.ofNat b.toNat], .idle)
  else
    if b < 0xC2 then (['\uFFFD'], .idle)
    else
      if b < 0xE0 then ([], ⟨1, b.toNat - 0xC0, 0x80, 0xBF⟩)
      else
        if b < 0xF0 then
          ([],
            ⟨2, b.toNat - 0xE0, if b = 0xE0 then 0xA0 else 0x80, if b = 0xED then 0x9F else 0xBF⟩)
        else
          if b < 0xF5 then
            ([],
              ⟨3, b.toNat - 0xF0, if b = 0xF0 then 0x90 else 0x80, if b = 0xF4 then 0x8F else 0xBF⟩)
          else (['\uFFFD'], .idle)

@[expose]
def Decoding.decode (d : Decoding) : List UInt8 → List Char
  | [] => if d.need = 0 then [] else ['\uFFFD']
  | b :: bs =>
    if d.need ≠ 0 ∧ d.lo ≤ b ∧ b ≤ d.hi then
      if d.need = 1 then Char.ofNat (d.acc * 64 + (b.toNat - 0x80)) :: Decoding.idle.decode bs
      else (⟨d.need - 1, d.acc * 64 + (b.toNat - 0x80), 0x80, 0xBF⟩ : Decoding).decode bs
    else
      (if d.need = 0 then [] else ['\uFFFD']) ++ (Decoding.lead b).1 ++
        (Decoding.lead b).2.decode bs

@[expose]
def decode (bytes : List UInt8) : List Char := Decoding.idle.decode bytes

@[expose]
def held : List UInt8 → List UInt8
  | 0x1B :: intro :: rest =>
    if intro = 0x5B then [0x1B, 0x5B] ++ (rest.foldl Stream.Csi.Collect.step {}).spelling
    else
      if intro = 0x5D then
        [0x1B, 0x5D] ++ (rest.filter (· != 0x1B)).take oscKept ++ rest.filter (· == 0x1B)
      else
        if intro = 0x50 ∨ intro = 0x58 ∨ intro = 0x5E ∨ intro = 0x5F then
          [0x1B, intro] ++ rest.filter (· == 0x1B)
        else (0x1B :: intro :: rest).take 3
  | bytes => bytes

end Ref

end Terminal.Vt

namespace Terminal.Mediation

@[expose]
def EscapedString : Scan → Prop
  | .osc _ escSeen | .oscHeld _ _ _ escSeen | .oscPass escSeen | .oscDrop escSeen |
    .dcs _ _ escSeen | .strPass escSeen _ | .strDrop _ escSeen => escSeen = true
  | _ => False

end Terminal.Mediation

namespace Terminal.Render

inductive Reading where
  | text (joins : Bool)
  | esc
  | escInter
  | csi
  | str (osc : Bool) (escSeen : Bool)
  deriving DecidableEq

@[expose]
def Reading.afterEsc (inter : Bool) (c : Char) : Option Reading :=
  if c.toNat = 0x18 ∨ c.toNat = 0x1A then some (.text false)
  else
    if c.toNat = 0x1B then some .esc
    else
      if c.toNat < 0x20 ∨ c.toNat = 0x7F then some (if inter then .escInter else .esc)
      else
        if c.toNat < 0x30 then some .escInter
        else
          if 0x80 ≤ c.toNat then none
          else
            if inter then some (.text false)
            else
              if c.toNat = 0x5B then some .csi
              else
                if c.toNat = 0x5D then some (.str true false)
                else
                  if c.toNat = 0x50 ∨ c.toNat = 0x58 ∨ c.toNat = 0x5E ∨ c.toNat = 0x5F then
                    some (.str false false)
                  else some (.text false)

@[expose]
def Reading.read : Reading → Char → Option Reading
  | .text joins, c =>
    if c.toNat = 0x1B then some .esc
    else
      if c.toNat < 0x20 ∨ c.toNat = 0x7F then some (.text false)
      else
        if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then none
        else
          if Vt.Ref.width c = 0 then if joins then some (.text true) else none
          else some (.text true)
  | .esc, c => Reading.afterEsc false c
  | .escInter, c => Reading.afterEsc true c
  | .csi, c =>
    if c.toNat = 0x18 ∨ c.toNat = 0x1A then some (.text false)
    else
      if c.toNat = 0x1B then some .esc
      else
        if c.toNat < 0x40 ∨ c.toNat = 0x7F then some .csi
        else if c.toNat < 0x7F then some (.text false) else none
  | .str osc escSeen, c =>
    if c.toNat = 0x18 ∨ c.toNat = 0x1A then some (.text false)
    else
      if escSeen ∧ c.toNat = 0x5C then some (.text false)
      else
        if osc ∧ c.toNat = 0x07 then some (.text false)
        else
          if c.toNat = 0x1B then some (.str osc true)
          else
            if 0x80 ≤ c.toNat ∧ c.toNat < 0xA0 then none
            else
              if escSeen then
                if c.toNat < 0x20 ∨ c.toNat = 0x7F then some (.str osc true)
                else if 0x80 ≤ c.toNat then none else Reading.afterEsc false c
              else some (.str osc false)

@[expose]
def Reading.run : Reading → List Char → Option Reading
  | r, [] => some r
  | r, c :: cs => (r.read c).bind fun r => r.run cs

@[expose, reducible]
def MarksJoined (bytes : Bytes) : Prop :=
  ((Reading.text false).run (Vt.Ref.decode bytes)).isSome = true

end Terminal.Render

namespace Terminal.Vt

inductive Erasing where
  | text
  | esc (inter : Bool)
  | csi (rev : List UInt8)
  | lead (was : Erasing)
  deriving DecidableEq

@[expose]
def Erasing.plain (s : Erasing) (b : UInt8) : Erasing × Option (List UInt8) :=
  if b = 0x18 ∨ b = 0x1A then (.text, none)
  else
    if b = 0x1B then (.esc false, none)
    else
      if b = 0xC2 then (.lead s, none)
      else
        match s with
        | .esc inter =>
          if b < 0x20 ∨ b = 0x7F ∨ 0x80 ≤ b then (s, none)
          else
            if b < 0x30 then (.esc true, none)
            else if b = 0x5B ∧ inter = false then (.csi [], none) else (.text, none)
        | .csi rev =>
          if b < 0x20 ∨ b = 0x7F ∨ 0x80 ≤ b then (s, none)
          else
            if b < 0x40 then (.csi (b :: rev), none)
            else (.text, if b = 0x4A then some rev.reverse else none)
        | _ => (.text, none)

@[expose]
def Erasing.step (s : Erasing) (b : UInt8) : Erasing × Option (List UInt8) :=
  match s with
  | .lead was =>
    if b = 0x9B then (.csi [], none)
    else
      if 0x80 ≤ b ∧ b < 0xA0 then (.text, none)
      else if 0xA0 ≤ b ∧ b < 0xC0 then (was, none) else was.plain b
  | _ => s.plain b

@[expose]
def Erasing.keeping {V : Type} (keeps : Stream.Csi → Bool) (keep : V → V)
    (feed : V → List UInt8 → V) : Erasing → V → List UInt8 → V
  | _, v, [] => v
  | s, v, b :: bs =>
    Erasing.keeping keeps keep feed (s.step b).1
      (feed (if (s.step b).2.any fun ps => keeps (Stream.Csi.read ps) then keep v else v) [b]) bs

@[expose]
def keeping {V : Type} (keeps : Stream.Csi → Bool) (keep : V → V) (feed : V → List UInt8 → V)
    (v : V) (bytes : List UInt8) : V := Erasing.text.keeping keeps keep feed v bytes

@[expose]
def vteKeeps (c : Stream.Csi) : Bool := c.marker.isNone && c.inters.isEmpty && c.value 0 == 2

@[expose]
def tmuxKeeps (c : Stream.Csi) : Bool :=
  c.marker.isNone && c.inters.isEmpty && (c.value 0 == 0 || c.value 0 == 2)

@[expose]
def ghosttyKeeps (c : Stream.Csi) : Bool :=
  (c.marker.isNone || c.marker == some 0x3F) && c.inters.isEmpty &&
    (c.value 0 == 2 || c.value 0 == 22)

@[expose]
def kittyKeeps (c : Stream.Csi) : Bool := c.inters.isEmpty && c.value 0 == 22

@[expose]
def erasesHistory (c : Stream.Csi) : Bool := c.marker.isNone && c.inters.isEmpty && c.value 0 == 3

@[expose]
def altErases {V : Type} (alt : V → Bool) (feed : V → List UInt8 → V) (v : V) (bytes : List UInt8) :
    Bool :=
  (keeping erasesHistory (fun p : V × Bool => (p.1, p.2 || alt p.1))
      (fun p bs => (feed p.1 bs, p.2)) (v, false) bytes).2

end Terminal.Vt
