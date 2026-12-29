module

public import Terminal.CoreSpec

public section

-- \cite{ghostty, kitty, vte, tmux, xterm}
namespace Terminal.Stream

inductive Departure where
  | screens
  | pen
  | unmodelled
  | text
  | margins
  | palette
  | hyperlink
  | images
  | columns
  | clipboard
  | iconName
  deriving Repr, DecidableEq

@[expose]
def restoreSeqs (sl : Vt.Slots) : Nat → List Vt.Ref.Seq
  | 1 => [.set .keys sl.appCursor]
  | 5 => [.set .reverse sl.reverseVideo]
  | 6 => [.set .origin sl.origin]
  | 7 => [.set .wrap sl.wrap]
  | 12 => [.set .blink sl.cursorBlink]
  | 25 => [.set .cursor sl.cursorVisible]
  | 66 => [.keypad sl.appKeypad]
  | 1004 => [.set .focus sl.focusEvents]
  | 2004 => [.set .paste sl.bracketedPaste]
  | 9 => Vt.Ref.mouseTo sl.x10
  | 1000 | 1001 | 1002 | 1003 => Vt.Ref.mouseTo sl.mouse
  | 1005 | 1006 | 1015 | 1016 => Vt.Ref.encodingTo sl.mouseEncoding
  | _ => []

inductive Restate where
  | resets (before : List UInt8) (encodings : List Vt.Encoding)
  | restore (ns : List Nat)

@[expose]
def Restate.bytes (m : Vt.Modes) (sl : Vt.Slots) : Restate → List UInt8
  | .resets before es =>
    before ++ if m.mouseEncoding ∈ es then Vt.Ref.encodingOff.flatMap Vt.Ref.Seq.bytes else []
  | .restore ns => ns.flatMap fun n => (restoreSeqs sl n).flatMap Vt.Ref.Seq.bytes

inductive Verdict where
  | reads (ss : List Vt.Ref.Seq)
  | erasesSaved
  | inert
  | departs (why : Departure)
  | rewrites (bytes : List UInt8)
  | repeated
  | restates (r : Restate)
  | widens
  | saves (ss : List Vt.Ref.Seq)
  | withheld
  | owned

@[expose]
def Verdict.written : Verdict → Bool
  | .reads _ | .erasesSaved | .inert | .departs _ => true
  | _ => false

@[expose]
def Verdict.lowered (bytes : List UInt8) (v : Verdict) : Verdict :=
  if v.written then .rewrites bytes else v

@[expose]
def controlVerdict : UInt8 → Verdict
  | 0x07 => .reads [.bel]
  | 0x08 => .reads [.bs]
  | 0x09 => .reads [.ht]
  | 0x0A | 0x0B | 0x0C => .reads [.lf]
  | 0x0D => .reads [.cr]
  | 0x0E => .reads [.shift true]
  | 0x0F => .reads [.shift false]
  | 0x18 => .inert
  | 0x1A => .rewrites ([0x18] ++ String.utf8EncodeChar '␦')
  | _ => .withheld

@[expose]
def escVerdict : UInt8 → Verdict
  | 0x37 => .reads [.decsc]
  | 0x38 => .reads [.decrc]
  | 0x44 => .reads [.ind]
  | 0x45 => .reads [.cr, .lf]
  | 0x4D => .reads [.ri]
  | 0x63 => .reads [.ris]
  | 0x3D => .reads [.keypad true]
  | 0x3E => .reads [.keypad false]
  | 0x48 => .departs .unmodelled
  | _ => .withheld

@[expose]
def escSeqVerdict : List UInt8 → UInt8 → Verdict
  | [0x28], 0x30 => .reads [.designate false true]
  | [0x28], 0x42 => .reads [.designate false false]
  | [0x28], _ => .rewrites [0x1B, 0x28, 0x42]
  | [0x29], 0x30 => .reads [.designate true true]
  | [0x29], 0x42 => .reads [.designate true false]
  | [0x29], _ => .rewrites [0x1B, 0x29, 0x42]
  | _, _ => .withheld

@[expose]
def charVerdict (c : Char) : Verdict :=
  if c.toNat < 0xA0 then .withheld
  else
    if Vt.Ref.inRanges Vt.Ref.formatting c.toNat then .reads [.format c]
    else
      if c = '\uFE0F' then .widens
      else if Vt.Ref.width c = 1 then .reads [.print c] else .departs .text

@[expose]
def decMode (on : Bool) : Nat → Option Verdict
  | 1 => some (.reads [.set .keys on])
  | 5 => some (.reads [.set .reverse on])
  | 6 => some (.reads [.set .origin on])
  | 7 => some (.reads [.set .wrap on])
  | 12 => some (.reads [.set .blink on])
  | 25 => some (.reads [.set .cursor on])
  | 1004 => some (.reads [.set .focus on])
  | 2004 => some (.reads [.set .paste on])
  | 2026 => some (.reads [.set .sync on])
  | 1048 => some (.reads [if on then .decsc else .decrc])
  | 47 | 1047 | 1049 => some (.departs .screens)
  | 69 => some (.departs .margins)
  | 3 | 4 => if on then none else some (.departs .columns)
  | 80 | 1070 | 8452 => some (.departs .images)
  | _ => none

@[expose]
def ansiMode : Nat → Option Verdict
  | 4 => some (.departs .text)
  | _ => none

@[expose]
def modesVerdict (priv on : Bool) (ns : List Nat) (final : UInt8) : Verdict :=
  let each := fun n => if priv then decMode on n else ansiMode n
  let kept := ns.filter fun n => (each n).isSome
  let why :=
    ns.findSome? fun n =>
      match each n with
      | some (.departs d) => some d
      | _ => none
  if kept = [] then .withheld
  else
    if kept.length = ns.length then
      match why with
      | some d => .departs d
      | none =>
        .reads
          (ns.flatMap fun n =>
            match each n with
            | some (.reads ss) => ss
            | _ => [])
    else .rewrites ([0x1B, 0x5B] ++ (if priv then [0x3F] else []) ++ Vt.Ref.params kept ++ [final])

@[expose]
def decModes (on : Bool) (ns : List Nat) (final : UInt8) : Verdict :=
  let plain := ns.filter fun n => (decMode on n).isSome
  let head : List UInt8 :=
    if plain = [] then [] else [0x1B, 0x5B, 0x3F] ++ Vt.Ref.params plain ++ [final]
  let mouse : List Vt.Ref.Seq :=
    if on then
      match (ns.filter fun n => n == 9 || n == 1000 || n == 1002 || n == 1003).getLast? with
      | some p => Vt.Ref.mouseTo p
      | none => []
    else if ns.any fun n => n == 9 || (1000 ≤ n && n ≤ 1003) then Vt.Ref.mouseOff else []
  let keypad : List Vt.Ref.Seq := if ns.contains 66 then [.keypad on] else []
  let encs := ns.filterMap Vt.Encoding.ofMode
  let enc : List Vt.Ref.Seq :=
    match encs.getLast? with
    | some e => if on then Vt.Ref.encodingTo e else []
    | none => []
  if on = false ∧ encs ≠ [] then
    .restates (.resets (head ++ (mouse ++ keypad).flatMap Vt.Ref.Seq.bytes) encs)
  else
    if mouse ++ keypad ++ enc = [] then modesVerdict true on ns final
    else .rewrites (head ++ (mouse ++ keypad ++ enc).flatMap Vt.Ref.Seq.bytes)

inductive SgrEntry where
  | ref (a : Vt.Ref.Sgr)
  | departs (ps : List (Nat × Bool))
  | underlineRgb (r g b : Nat)

@[expose]
def SgrEntry.attr : SgrEntry → Option Vt.Ref.Sgr
  | .ref a => some a
  | .departs _ => none
  | .underlineRgb _ _ _ => none

@[expose]
def SgrEntry.params : SgrEntry → List (Nat × Bool)
  | .ref a => a.params.map fun n => (n, false)
  | .departs ps => ps
  | .underlineRgb r g b => [(58, false), (2, true), (r, true), (g, true), (b, true)]

@[expose]
def SgrEntry.fields (space : Bool) : SgrEntry → List (Option Nat × Bool)
  | .ref a => a.params.map fun n => (some n, false)
  | .departs ps => ps.map fun p => (some p.1, p.2)
  | .underlineRgb r g b =>
    (some 58, false) ::
      (some 2, true) ::
      ((if space then [(none, true)] else []) ++ [(some r, true), (some g, true), (some b, true)])

@[expose]
def sgrCode (n : Nat) : List SgrEntry :=
  match n with
  | 0 => [.ref .reset]
  | 1 => [.ref .bold]
  | 2 => [.ref .faint]
  | 3 => [.ref .italic]
  | 4 => [.ref .underline]
  | 7 => [.ref .inverse]
  | 8 => [.ref .conceal]
  | 21 => [.ref .doubleUnderline]
  | 24 => [.ref .notUnderlined]
  | 28 => [.ref .reveal]
  | 39 => [.ref .fgDefault]
  | 49 => [.ref .bgDefault]
  | _ =>
    if h : 30 ≤ n ∧ n < 38 then [.ref (.fg8 ⟨n - 30, by omega⟩)]
    else
      if h : 40 ≤ n ∧ n < 48 then [.ref (.bg8 ⟨n - 40, by omega⟩)]
      else
        if
            n = 5 ∨
              n = 6 ∨
              n = 9 ∨
              n = 22 ∨
              n = 23 ∨
              n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 59 ∨ (90 ≤ n ∧ n ≤ 97) ∨ (100 ≤ n ∧ n ≤ 107) then
          [.departs [(n, false)]]
        else []

@[expose]
def sgrEntries : List (Nat × Bool) → List SgrEntry
  | [] => []
  | (_, true) :: rest => sgrEntries rest
  | (n, false) :: rest =>
    if n = 38 ∨ n = 48 then
      match rest with
      | (5, true) :: (i, true) :: r | (5, false) :: (i, _) :: r =>
        .ref
            (if n = 38 then .fg256 (UInt8.ofNat (min i 255))
            else .bg256 (UInt8.ofNat (min i 255))) ::
          sgrEntries r
      | (2, _) :: (_, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
        (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
        (2, false) :: (r1, _) :: (g1, _) :: (b1, _) :: r =>
        .ref
            (if n = 38 then
              .fgRgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                (UInt8.ofNat (min b1 255))
            else
              .bgRgb (UInt8.ofNat (min r1 255)) (UInt8.ofNat (min g1 255))
                (UInt8.ofNat (min b1 255))) ::
          sgrEntries r
      | (2, _) :: r | (5, true) :: r => sgrEntries r
      | _ => []
    else
      if n = 58 then
        match rest with
        | (5, true) :: (i, true) :: r | (5, false) :: (i, _) :: r =>
          .departs [(58, false), (5, true), (i, true)] :: sgrEntries r
        | (2, _) :: (_, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, true) :: (r1, true) :: (g1, true) :: (b1, true) :: r |
          (2, false) :: (r1, _) :: (g1, _) :: (b1, _) :: r => .underlineRgb r1 g1 b1 :: sgrEntries r
        | r => sgrEntries r
      else
        (match rest with
          | (k, true) :: _ =>
            if n = 4 ∧ k ≤ 5 then [.departs ((4, false) :: rest.takeWhile fun p => p.2)] else []
          | _ => sgrCode n) ++
          sgrEntries rest

@[expose]
def subParams : List (Nat × Bool) → List UInt8
  | [] => []
  | (n, _) :: rest =>
    Vt.Ref.dec n ++ rest.flatMap fun p => [if p.2 then 0x3A else 0x3B] ++ Vt.Ref.dec p.1

@[expose]
def subFields : List (Option Nat × Bool) → List UInt8
  | [] => []
  | (n, _) :: rest =>
    n.elim [] Vt.Ref.dec ++
      rest.flatMap fun p => [if p.2 then 0x3A else 0x3B] ++ p.1.elim [] Vt.Ref.dec

@[expose]
def sgrVerdict (body : List UInt8) (ps : List (Nat × Bool)) : Verdict :=
  if ps = [] then .reads [.sgr []]
  else
    let es := sgrEntries ps
    let space := decide ((es.flatMap (SgrEntry.fields true)).length ≤ 30)
    let written := subFields (es.flatMap (SgrEntry.fields space))
    if written = body ∧ es ≠ [] then
      if es.all fun e => e.attr.isSome then .reads [.sgr (es.filterMap SgrEntry.attr)]
      else .departs .pen
    else if es = [] then .withheld else .rewrites ([0x1B, 0x5B] ++ written ++ [0x6D])

@[expose]
def plainVerdict (body : List UInt8) (ps : List (Nat × Bool)) (f : UInt8) : Verdict :=
  let vs := ps.map fun p => p.1
  let v0 := vs.getD 0 0
  let v1 := vs.getD 1 0
  match f with
  | 0x40 => .reads [.ich v0]
  | 0x41 => .reads [.cuu v0]
  | 0x42 => .reads [.cud v0]
  | 0x43 => .reads [.cuf v0]
  | 0x44 => .reads [.cub v0]
  | 0x45 => .reads [.cud v0, .cr]
  | 0x46 => .reads [.cuu v0, .cr]
  | 0x47 => .reads [.cha v0]
  | 0x48 => .reads [.cup v0 v1]
  | 0x49 => .reads (List.replicate (Vt.Ref.count v0) .ht)
  | 0x4A =>
    if h : v0 < 3 then .reads [.ed ⟨v0, h⟩]
    else
      if v0 = 3 then
        if [0x1B, 0x5B] ++ body ++ [0x4A] = Vt.Ref.eraseSaved then .erasesSaved
        else .rewrites Vt.Ref.eraseSaved
      else .withheld
  | 0x4B => if h : v0 < 3 then .reads [.el ⟨v0, h⟩] else .withheld
  | 0x4C => .reads [.il v0]
  | 0x4D => .reads [.dl v0]
  | 0x50 => .reads [.dch v0]
  | 0x53 | 0x5A | 0x67 => .departs .unmodelled
  | 0x54 => if vs.length ≤ 1 then .departs .unmodelled else .withheld
  | 0x58 => .reads [.ech v0]
  | 0x60 => .reads [.cha v0]
  | 0x61 => .reads [.cuf v0]
  | 0x62 => .repeated
  | 0x64 => .reads [.vpa v0]
  | 0x65 => .reads [.cud v0]
  | 0x66 => .reads [.cup v0 v1]
  | 0x68 => modesVerdict false true vs 0x68
  | 0x6C => modesVerdict false false vs 0x6C
  | 0x6D => sgrVerdict body ps
  | 0x72 =>
    if 2 ≤ vs.length ∧ v1 = 0 then .rewrites (Vt.Ref.csi (if v0 = 0 then [] else [v0]) 0x72)
    else .reads [.decstbm v0 v1]
  | 0x73 => if vs = [] then .reads [.scosc []] else .departs .margins
  | 0x74 => if v0 = 14 ∨ v0 = 16 then .departs .images else .withheld
  | 0x75 => if vs = [] then .reads [.scorc []] else .rewrites (Vt.Ref.Seq.scorc []).bytes
  | _ => .withheld

@[expose]
def decVerdict (vs : List Nat) (f : UInt8) : Verdict :=
  let v0 := vs.getD 0 0
  match f with
  | 0x68 => decModes true vs 0x68
  | 0x6C => decModes false vs 0x6C
  | 0x4A =>
    if h : v0 < 3 then .reads [.ed ⟨v0, h⟩]
    else if v0 = 3 then .rewrites Vt.Ref.eraseSaved else .withheld
  | 0x4B => if h : v0 < 3 then .reads [.el ⟨v0, h⟩] else .withheld
  | 0x72 => .restates (.restore vs)
  | 0x73 => .saves [.save vs]
  | 0x53 => .departs .images
  | _ => .withheld

@[expose]
def interVerdict (vs : List Nat) : Option UInt8 → UInt8 → UInt8 → Verdict
  | none, 0x20, 0x71 =>
    if h : vs.getD 0 0 < 7 then
      if vs.length = 1 then .reads [.shape ⟨vs.getD 0 0, h⟩]
      else .rewrites (Vt.Ref.Seq.shape ⟨vs.getD 0 0, h⟩).bytes
    else
      if vs.getD 0 0 = 7 then
        .rewrites ((Vt.Ref.Seq.shape 0).bytes ++ (Vt.Ref.Seq.set .blink false).bytes)
      else .withheld
  | none, 0x21, 0x70 => .departs .unmodelled
  | _, _, _ => .withheld

@[expose]
def csiVerdict (body : List UInt8) (f : UInt8) : Verdict :=
  let c := Csi.read body
  let flat : List (Nat × Bool) := c.params.map fun p => (p.1, false)
  let read : Verdict :=
    match c.marker, c.inters with
    | none, [] => plainVerdict body flat f
    | some 0x3F, [] => decVerdict c.values f
    | m, [i] => interVerdict c.values m i f
    | _, _ => .withheld
  if c.ignored then .withheld
  else
    if c.marker = none ∧ c.inters = [] ∧ f = 0x6D then sgrVerdict body c.params
    else
      if (c.params.any fun p => p.2) && read.written then
        .rewrites ([0x1B, 0x5B] ++ c.marker.toList ++ Vt.Ref.params c.values ++ c.inters ++ [f])
      else read

@[expose]
def Csi.spelling (c : Csi) : List UInt8 := c.marker.toList ++ subParams c.params ++ c.inters

@[expose]
def Csi.Collect.spelling (c : Csi.Collect) : List UInt8 :=
  c.marker.toList ++ subParams c.params ++
    (if c.params = [] then [] else [if c.curSub then 0x3A else 0x3B]) ++
    (if c.haveCur then Vt.Ref.dec c.cur else []) ++
    c.inters.take 2 ++
    if c.ignored then [0x3F] else []

@[expose]
def longVerdict (c : Csi) (f : UInt8) : Verdict :=
  if c.ignored then .withheld
  else
    if (csiVerdict c.spelling f).written then .rewrites ([0x1B, 0x5B] ++ c.spelling ++ [f])
    else csiVerdict c.spelling f

@[expose]
def titleVerdict (both : Bool) (p : List UInt8) : Verdict :=
  if p.length = 1 then .reads [.title both ""]
  else
    match String.fromUTF8? ⟨(p.drop 2).toArray⟩ with
    | some t => .reads [.title both t]
    | none => .withheld

@[expose]
def titleKept (p : List UInt8) : List UInt8 :=
  match Vt.Ref.titleText (p.drop 2) with
  | some text => p.take 2 ++ (Vt.Ref.titleCut text).flatMap String.utf8EncodeChar
  | none => p

@[expose]
def itermVerdict (key : List UInt8) : Verdict :=
  if
      key = "SetMark".toUTF8.data.toList ∨
        key = "CurrentDir".toUTF8.data.toList ∨
        key = "RemoteHost".toUTF8.data.toList ∨
        key = "ShellIntegrationVersion".toUTF8.data.toList ∨
        key = "SetUserVar".toUTF8.data.toList then
    .inert
  else
    if
        key = "File".toUTF8.data.toList ∨
          key = "MultipartFile".toUTF8.data.toList ∨
          key = "FilePart".toUTF8.data.toList ∨
          key = "FileEnd".toUTF8.data.toList ∨ key = "ReportCellSize".toUTF8.data.toList then
      .departs .images
    else .withheld

@[expose]
def oscVerdict (p : List UInt8) : Verdict :=
  match oscNumber p with
  | none => .withheld
  | some 0 => titleVerdict true p
  | some 2 => titleVerdict false p
  | some 1 => .departs .iconName
  | some 8 => .departs .hyperlink
  | some 52 => if Mediation.clipSets p then .departs .clipboard else .withheld
  | some 7 | some 9 | some 99 | some 133 | some 633 | some 777 | some 3008 => .inert
  | some 1337 => itermVerdict ((p.drop 5).takeWhile fun b => b != 0x3D)
  | some n =>
    if n = 4 ∨ n = 5 ∨ (10 ≤ n ∧ n ≤ 19) then
      if p.contains 0x3F then .withheld else .departs .palette
    else if n = 104 ∨ n = 105 ∨ n = 106 ∨ (110 ≤ n ∧ n ≤ 119) then .departs .palette else .withheld

@[expose]
def oscKind (p : List UInt8) : Option Mediation.Held :=
  if oscNumber p = some 0 ∨ oscNumber p = some 2 then some .title
  else
    if Mediation.clipBegins p then some .data
    else
      match oscVerdict p with
      | .departs .clipboard | .departs .images => some .data
      | verdict => if verdict.written then some .control else none

@[expose]
def dcsHead (d : List UInt8) : Option (List UInt8 × List UInt8 × UInt8) :=
  let ps := d.takeWhile fun b => 0x30 ≤ b && b ≤ 0x3F
  let is := (d.drop ps.length).takeWhile fun b => 0x20 ≤ b && b ≤ 0x2F
  match d.drop (ps.length + is.length) with
  | f :: _ =>
    if 0x40 ≤ f ∧ f ≤ 0x7E ∧ 2 + ps.length + is.length ≤ Mediation.csiCap then some (ps, is, f)
    else none
  | [] => none

@[expose]
def strVerdict (intro : UInt8) (d : List UInt8) : Verdict :=
  if intro = 0x50 then
    match dcsHead d with
    | some (ps, [], f) =>
      if (f = 0x71 ∨ f = 0x70) ∧ ps.all (fun b => (0x30 ≤ b && b ≤ 0x39) || b == 0x3B) then
        .departs .images
      else .withheld
    | _ => .withheld
  else if intro = 0x5F ∧ d.head? = some 0x47 then .departs .images else .withheld

@[expose]
def Token.unowned : Token → Verdict
  | .text c => .reads [.print c]
  | .control b => controlVerdict b
  | .csi m ps f => csiVerdict (m.toList ++ Vt.Ref.params ps) f
  | .osc p st =>
    if Mediation.shownPayload p = p then oscVerdict p
    else .rewrites (Token.osc (Mediation.shownPayload p) st).bytes
  | .str i d => strVerdict i d
  | .esc f => escVerdict f
  | .raised t _ => t.unowned.lowered t.bytes
  | .seq ps is f =>
    if 2 + ps.length + is.length ≤ Mediation.csiCap then csiVerdict (ps ++ is) f
    else longVerdict (Csi.read (ps ++ is)) f
  | .escSeq is f => escSeqVerdict is f
  | .char c => charVerdict c
  | .stray _ => .rewrites [0xEF, 0xBF, 0xBD]

@[expose]
def Token.verdict (t : Token) : Verdict := if t.owned then .owned else t.unowned

@[expose]
def Token.reads (t : Token) : Option (List Vt.Ref.Seq) :=
  match t.verdict with
  | .reads ss | .saves ss => some ss
  | _ => none

@[expose]
def Token.passes (t : Token) : Bool := t.verdict.written

@[expose]
def Token.shown (t : Token) : List UInt8 :=
  match t.verdict with
  | .rewrites b => b
  | v => if v.written then t.bytes else []

@[expose]
def Token.Standalone (t : Token) : Prop :=
  t.verdict ≠ .repeated ∧ (∀ r, t.verdict ≠ .restates r) ∧ (∀ c, t ≠ .char c) ∧ ∀ b, t ≠ .stray b

@[expose]
def Token.repCount : Token → Nat
  | .csi _ ps _ => Vt.Ref.count (ps.headD 0)
  | .seq ps is _ => Vt.Ref.count ((Csi.read (ps ++ is)).value 0)
  | .raised t _ => t.repCount
  | _ => 1

@[expose]
def repRunsFrom {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (b : List UInt8) :
    V → Nat → List Nat → Nat → List Nat
  | _, m, acc, 0 => (m :: acc).reverse
  | s, m, acc, n + 1 =>
    if (getModes s).wrap = true ∧ (colCount s ≤ 3 ∨ (cursorPos (feed s b)).1 < (cursorPos s).1) then
      repRunsFrom feed colCount cursorPos getModes b (feed s b) 1 (m :: acc) n
    else repRunsFrom feed colCount cursorPos getModes b (feed s b) (m + 1) acc n

@[expose]
def repRuns {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat) (cursorPos : V → Nat × Nat)
    (getModes : V → Vt.Modes) (v : V) : Option Char → Nat → List Nat
  | none, _ => []
  | some _, 0 => []
  | some c, n + 1 =>
    repRunsFrom feed colCount cursorPos getModes (String.utf8EncodeChar (Render.scrub c))
      (feed v (String.utf8EncodeChar (Render.scrub c))) 1 [] n

@[expose]
def dropsVs16 {V : Type} (feed : V → List UInt8 → V) (colCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes) (v : V) :
    Bool :=
  let row := getRow v (cursorPos v).2
  let probed := getRow (feed v (Vt.Ref.utf8 [0x300])) (cursorPos v).2
  let last := row.getD (colCount v - 1) default
  decide (probed = row) ||
    decide (probed.getD (colCount v - 1) default ≠ last) && last.width == 1 &&
      Vt.Ref.glyphWidth last.base (last.marks ++ ['\uFE0F']) == 2 &&
      (!(getModes v).wrap || colCount v == 1)

@[expose]
def repShown (c : Char) (m : Nat) : List UInt8 :=
  String.utf8EncodeChar (Render.scrub c) ++
    if Vt.Ref.regional c = true then
      (if 2 ≤ m then String.utf8EncodeChar (Render.scrub c) else []) ++
        if 3 ≤ m then Vt.Ref.csi [m - 2] 0x62 else []
    else if 2 ≤ m then Vt.Ref.csi [m - 1] 0x62 else []

@[expose]
def visible {V : Type} (feed : V → List UInt8 → V) (colCount rowCount : V → Nat)
    (getRow : V → Nat → Vt.Row) (cursorPos : V → Nat × Nat) (getModes : V → Vt.Modes)
    (getSlots : V → Vt.Slots) (repeats : V → Option Char) : V → List Token → List UInt8
  | _, [] => []
  | v, t :: ts =>
    (match t.verdict, repeats v with
      | .repeated, some c =>
        (repRuns feed colCount cursorPos getModes v (some c)
              (min t.repCount (colCount v * rowCount v))).flatMap
          (repShown c)
      | .repeated, none => []
      | .restates r, _ => r.bytes (getModes v) (getSlots v)
      | .widens, _ => if dropsVs16 feed colCount getRow cursorPos getModes v then [] else t.bytes
      | _, _ => t.shown) ++
      visible feed colCount rowCount getRow cursorPos getModes getSlots repeats (feed v t.bytes) ts

@[expose]
def Token.resets : Token → Bool
  | .esc f => f == 0x63
  | .raised t _ => t.resets
  | _ => false

end Terminal.Stream

namespace Terminal.Vt

@[expose]
def EndsJoining (row : Row) (cols : Nat) : Prop :=
  4 ≤ cols ∧
    Ref.regional (row.getD (cols - 2) default).base = true ∧
    (row.getD (cols - 3) default).width = 0 ∧
    Ref.regional (row.getD (cols - 4) default).base = true ∧
    (row.getD (cols - 4) default).marks = []

@[expose]
def Rearms {S : Type} (feed : S → List UInt8 → S) (colCount : S → Nat) (getRow : S → Nat → Row)
    (cursorPos : S → Nat × Nat) (cursorHolds atBoundary : S → Bool)
    (stashedCursor : S → Option Ref.Saved) (v : S) : Prop :=
  atBoundary v = true →
    (cursorHolds v = true → ¬EndsJoining (getRow v (cursorPos v).2) (colCount v)) ∧
      ∀ ms,
        stashedCursor v = some ms →
          ms.pending = true →
          ¬EndsJoining (getRow (feed v (Ref.Seq.bytes (.set .alt false))) ms.y) (colCount v)

@[expose]
def Restores {S : Type} (live : S → Prop) (feed : S → List UInt8 → S) (colCount rowCount : S → Nat)
    (getRow : S → Nat → Row) (cursorPos : S → Nat × Nat) (getPen : S → Pen) (getModes : S → Modes)
    (getSlots : S → Slots) (stick : S → Sticky) (atBoundary : S → Bool) (repeats : S → Option Char)
    (v w u : S) : Prop :=
  getPen u = getPen v ∧
    ({ getModes u with
          mouse := 0, synchronized := false } :
        Modes) =
      { getModes v with
        mouse := 0, synchronized := false } ∧
    ((getModes v).mouse = 0 ∨
        (getModes v).mouse = 9 ∨
        (getModes v).mouse = 1000 ∨ (getModes v).mouse = 1002 ∨ (getModes v).mouse = 1003 →
      (getModes u).mouse = (getModes v).mouse) ∧
    atBoundary u = true ∧
    getSlots u = getSlots w ∧
    (∀ ts : List Stream.Token,
      (∀ t ∈ ts, t.Ok) →
        getSlots
            (feed u
              (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots repeats v
                ts)) =
          if ts.any Stream.Token.resets then {} else getSlots w) ∧
    ((stick w).rows = (stick v).rows →
      (stick v).top < (stick v).bot →
      (stick v).bot < (stick v).rows → (stick v).rows < 65535 → stick u = stick v) ∧
    (live v →
      live w →
      colCount w = colCount v →
      rowCount w = rowCount v →
      Shows colCount rowCount getRow cursorPos stick v u ∧
        (atBoundary v = true →
          ∀ ts : List Stream.Token,
            (∀ t ∈ ts, t.Ok) →
              Shows colCount rowCount getRow cursorPos stick
                  (feed v (ts.flatMap Stream.Token.bytes))
                  (feed u
                    (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                      repeats v ts)) ∧
                getPen
                    (feed u
                      (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                        repeats v ts)) =
                  getPen (feed v (ts.flatMap Stream.Token.bytes)) ∧
                ({
                      getModes
                        (feed u
                          (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                            repeats v ts)) with
                      mouse := 0, synchronized := false } :
                    Modes) =
                  { getModes (feed v (ts.flatMap Stream.Token.bytes)) with
                    mouse := 0, synchronized := false } ∧
                atBoundary
                    (feed u
                      (Stream.visible feed colCount rowCount getRow cursorPos getModes getSlots
                        repeats v ts)) =
                  atBoundary (feed v (ts.flatMap Stream.Token.bytes))))

end Terminal.Vt
