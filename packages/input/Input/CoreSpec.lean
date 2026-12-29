module

public section

namespace Input

inductive Key where
  | text (char : Char)
  | control (byte : UInt8)
  | backspace
  | tab
  | enter
  | escape
  | up
  | down
  | home
  | end
  deriving BEq, Repr, DecidableEq

inductive Parameter where
  | empty
  | one
  | two
  | four
  | seven
  | eight
  | twenty
  | pasteStart
  | pasteEnd
  | other
  deriving BEq, Repr, DecidableEq

inductive Mode where
  | idle
  | escape
  | ss3
  | csi (parameter : Parameter)
  | utf2 (first : UInt8)
  | utf3 (first : UInt8)
  | utf4 (first : UInt8)
  | utf3Last (first second : UInt8)
  | utf4Next (first second : UInt8)
  | utf4Last (first second third : UInt8)
  | mouse (left : Fin 3)
  | mouseLead (left : Fin 3)
  deriving BEq, Repr, DecidableEq

structure State where
  paste : Bool := false
  mode : Mode := .idle
  deriving BEq, Repr, DecidableEq

-- \cite{ctlseqs, vt220}
inductive Seq where
  | up (ss3 : Bool)
  | down (ss3 : Bool)
  | right (ss3 : Bool)
  | left (ss3 : Bool)
  | home (form : Fin 4)
  | end_ (form : Fin 4)
  | pageUp
  | pageDown
  | enter (lf : Bool)
  | backspace (bs : Bool)
  | tab
  | escape
  | ctrl (letter : Fin 26)
  | text (i : Fin 95)
  | pasteStart
  | pasteEnd
  | mouse (button column row : Fin 162)
  | mouseWide (button column row : Fin 2016)
  | privateCsi (marker : Fin 4) (body : List (Fin 32)) (final : Fin 63)
  | mouseDecimal (button column row : Nat)
  | focus (into : Bool)

@[expose]
def Seq.decimal (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map fun c => UInt8.ofNat c.toNat

@[expose]
def Seq.wide (v : Nat) : List UInt8 :=
  if 32 + v < 128 then [UInt8.ofNat (32 + v)]
  else [UInt8.ofNat (0xC0 + (32 + v) / 64), UInt8.ofNat (0x80 + (32 + v) % 64)]

@[expose]
def Seq.bytes : Seq → List UInt8
  | .up ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x41]
  | .down ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x42]
  | .right ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x43]
  | .left ss3 => [0x1B, if ss3 then 0x4F else 0x5B, 0x44]
  | .home f =>
    [[0x1B, 0x5B, 0x48], [0x1B, 0x4F, 0x48], [0x1B, 0x5B, 0x31, 0x7E],
          [0x1B, 0x5B, 0x37, 0x7E]].getD
      f.val []
  | .end_ f =>
    [[0x1B, 0x5B, 0x46], [0x1B, 0x4F, 0x46], [0x1B, 0x5B, 0x34, 0x7E],
          [0x1B, 0x5B, 0x38, 0x7E]].getD
      f.val []
  | .pageUp => [0x1B, 0x5B, 0x35, 0x7E]
  | .pageDown => [0x1B, 0x5B, 0x36, 0x7E]
  | .enter lf => [if lf then 0x0A else 0x0D]
  | .backspace bs => [if bs then 0x08 else 0x7F]
  | .tab => [0x09]
  | .escape => [0x1B]
  | .ctrl l => [UInt8.ofNat (l.val + 1)]
  | .text i => [UInt8.ofNat (0x20 + i.val)]
  | .pasteStart => [0x1B, 0x5B, 0x32, 0x30, 0x30, 0x7E]
  | .pasteEnd => [0x1B, 0x5B, 0x32, 0x30, 0x31, 0x7E]
  | .mouse b x y =>
    [0x1B, 0x5B, 0x4D, UInt8.ofNat (32 + b.val), UInt8.ofNat (32 + x.val), UInt8.ofNat (32 + y.val)]
  | .mouseWide b x y => [0x1B, 0x5B, 0x4D] ++ Seq.wide b.val ++ Seq.wide x.val ++ Seq.wide y.val
  | .privateCsi m body f =>
    [0x1B, 0x5B, UInt8.ofNat (0x3C + m.val)] ++ body.map (fun b => UInt8.ofNat (0x20 + b.val)) ++
      [UInt8.ofNat (0x40 + f.val)]
  | .mouseDecimal b x y =>
    [0x1B, 0x5B] ++ Seq.decimal b ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++ Seq.decimal y ++ [0x4D]
  | .focus into => [0x1B, 0x5B, if into then 0x49 else 0x4F]

@[expose]
def Seq.keys : Seq → List Key
  | .up _ => [.up]
  | .down _ => [.down]
  | .home _ => [.home]
  | .end_ _ => [.end]
  | .enter _ => [.enter]
  | .backspace _ => [.backspace]
  | .tab => [.tab]
  | .escape => [.escape]
  | .ctrl l =>
    if l.val + 1 = 8 then [.backspace]
    else
      if l.val + 1 = 9 then [.tab]
      else
        if l.val + 1 = 10 ∨ l.val + 1 = 13 then [.enter] else [.control (UInt8.ofNat (l.val + 1))]
  | .text i => [.text (Char.ofNat (0x20 + i.val))]
  | _ => []

@[expose]
def Seq.pasting : Seq → Bool
  | .pasteEnd => true
  | _ => false

@[expose]
def Seq.pastes : Seq → Bool
  | .pasteStart => true
  | _ => false

@[expose]
def Seq.waits : Seq → Bool
  | .escape => true
  | _ => false

@[expose]
def run (feed : State → UInt8 → State × List Key) (state : State) : List UInt8 → State × List Key
  | [] => (state, [])
  | b :: bs =>
    ((run feed (feed state b).1 bs).1, (feed state b).2 ++ (run feed (feed state b).1 bs).2)

@[expose]
def reads (feed : State → UInt8 → State × List Key) (flush : State → State × List Key) (s : Seq) :
    State × List Key :=
  if s.waits then
    ((flush (run feed { paste := s.pasting } s.bytes).1).1,
      (run feed { paste := s.pasting } s.bytes).2 ++
        (flush (run feed { paste := s.pasting } s.bytes).1).2)
  else run feed { paste := s.pasting } s.bytes

-- \cite{ctlseqs}
structure Mods where
  shift : Bool := false
  alt : Bool := false
  ctrl : Bool := false
  deriving BEq, Repr, DecidableEq

@[expose]
def Mods.param (m : Mods) : Nat :=
  1 + (if m.shift then 1 else 0) + (if m.alt then 2 else 0) + (if m.ctrl then 4 else 0)

inductive Named where
  | char (c : Char)
  | enter
  | tab
  | backspace
  | escape
  | up
  | down
  | right
  | left
  | home
  | end_
  | pageUp
  | pageDown
  | insert
  | delete
  | f (n : Fin 12)
  deriving BEq, Repr, DecidableEq

inductive Button where
  | left
  | middle
  | right
  | none
  | wheelUp
  | wheelDown
  deriving BEq, Repr, DecidableEq

inductive Action where
  | press
  | release
  | motion
  deriving BEq, Repr, DecidableEq

structure Mouse where
  action : Action
  button : Button
  column : Nat
  row : Nat
  mods : Mods := {}
  pixels : Option (Nat × Nat) := none
  deriving BEq, Repr, DecidableEq

inductive Event where
  | key (key : Named) (mods : Mods)
  | paste (text : String)
  | mouse (mouse : Mouse)
  deriving BEq, Repr, DecidableEq

inductive Tracking where
  | off
  | x10
  | normal
  | button
  | any
  deriving BEq, Repr, DecidableEq

inductive Coding where
  | x10
  | utf8
  | sgr
  | urxvt
  | pixels
  deriving BEq, Repr, DecidableEq

structure Modes where
  appCursor : Bool := false
  bracketedPaste : Bool := false
  tracking : Tracking := .off
  coding : Coding := .x10
  deriving BEq, Repr, DecidableEq

@[expose]
def printing (c : Char) : Bool := 32 ≤ c.toNat && (c.toNat < 127 || 160 ≤ c.toNat)

@[expose]
def Named.cursor (m : Modes) (mods : Mods) (final : UInt8) : List UInt8 :=
  if mods.param = 1 then [0x1B, if m.appCursor then 0x4F else 0x5B, final]
  else [0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal mods.param ++ [final]

@[expose]
def Named.tilde (mods : Mods) (n : Nat) : List UInt8 :=
  [0x1B, 0x5B] ++ Seq.decimal n ++
    (if mods.param = 1 then [] else 0x3B :: Seq.decimal mods.param) ++
    [0x7E]

@[expose]
def Named.function (mods : Mods) (final : UInt8) : List UInt8 :=
  if mods.param = 1 then [0x1B, 0x4F, final]
  else [0x1B, 0x5B, 0x31, 0x3B] ++ Seq.decimal mods.param ++ [final]

@[expose]
def Named.ctrlChar (c : Char) : Char :=
  if 0x40 ≤ c.toNat ∧ c.toNat ≤ 0x7E then Char.ofNat (c.toNat % 0x20)
  else
    if c = ' ' ∨ c = '2' then Char.ofNat 0
    else
      if 0x33 ≤ c.toNat ∧ c.toNat ≤ 0x37 then Char.ofNat (c.toNat - 0x18)
      else
        if c = '/' ∨ c = '-' then Char.ofNat 0x1F
        else if c = '?' ∨ c = '8' then Char.ofNat 0x7F else c

@[expose]
def Named.bytes (m : Modes) (mods : Mods) : Named → List UInt8
  | .char c =>
    if printing c then
      (if mods.alt then [0x1B] else []) ++
        String.utf8EncodeChar (if mods.ctrl then Named.ctrlChar c else c)
    else []
  | .enter => (if mods.alt then [0x1B] else []) ++ [0x0D]
  | .tab => if mods.shift then [0x1B, 0x5B, 0x5A] else (if mods.alt then [0x1B] else []) ++ [0x09]
  | .backspace => (if mods.alt then [0x1B] else []) ++ [if mods.ctrl then 0x08 else 0x7F]
  | .escape => (if mods.alt then [0x1B] else []) ++ [0x1B]
  | .up => Named.cursor m mods 0x41
  | .down => Named.cursor m mods 0x42
  | .right => Named.cursor m mods 0x43
  | .left => Named.cursor m mods 0x44
  | .home => Named.cursor m mods 0x48
  | .end_ => Named.cursor m mods 0x46
  | .insert => Named.tilde mods 2
  | .delete => Named.tilde mods 3
  | .pageUp => Named.tilde mods 5
  | .pageDown => Named.tilde mods 6
  | .f n =>
    if n.val < 4 then Named.function mods (UInt8.ofNat (0x50 + n.val))
    else Named.tilde mods ([15, 17, 18, 19, 20, 21, 23, 24].getD (n.val - 4) 0)

@[expose]
def controlPicture (c : Char) : Char :=
  if c.toNat < 0x20 then Char.ofNat (0x2400 + c.toNat)
  else if c.toNat = 0x7F then Char.ofNat 0x2421 else Char.ofNat 0xFFFD

@[expose]
def bracketedChars (text : List Char) : List Char :=
  text.map fun c => if printing c || c = '\t' || c = '\r' || c = '\n' then c else controlPicture c

@[expose]
def typedChars : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: rest => '\r' :: typedChars rest
  | '\n' :: rest => '\r' :: typedChars rest
  | c :: rest =>
    if printing c || c = '\t' || c = '\r' then c :: typedChars rest
    else controlPicture c :: typedChars rest

@[expose]
def pasteBytes (m : Modes) (text : String) : List UInt8 :=
  if m.bracketedPaste then
    Seq.bytes .pasteStart ++ (bracketedChars text.toList).flatMap String.utf8EncodeChar ++
      Seq.bytes .pasteEnd
  else (typedChars text.toList).flatMap String.utf8EncodeChar

@[expose]
def Button.code : Button → Nat
  | .left => 0
  | .middle => 1
  | .right => 2
  | .none => 3
  | .wheelUp => 64
  | .wheelDown => 65

@[expose]
def Button.held (b : Button) : Bool := b == .left || b == .middle || b == .right

@[expose]
def Tracking.reports (t : Tracking) (e : Mouse) : Bool :=
  match t, e.action with
  | .off, _ => false
  | .x10, .press => e.button.held
  | .x10, _ => false
  | _, .press => e.button != .none
  | _, .release => e.button.held
  | .normal, .motion => false
  | .button, .motion => e.button.held
  | .any, .motion => e.button.held || e.button == .none

@[expose]
def Mouse.code (m : Modes) (e : Mouse) : Nat :=
  (if e.action == .release && m.coding != .sgr && m.coding != .pixels then 3 else e.button.code) +
    (if m.tracking == .x10 then 0
    else
      (if e.mods.shift then 4 else 0) + (if e.mods.alt then 8 else 0) +
        (if e.mods.ctrl then 16 else 0)) +
    if e.action == .motion then 32 else 0

@[expose]
def Mouse.bytes (m : Modes) (e : Mouse) : List UInt8 :=
  if m.tracking.reports e then
    match m.coding with
    | .x10 =>
      if e.column + 1 ≤ 223 ∧ e.row + 1 ≤ 223 then
        [0x1B, 0x5B, 0x4D, UInt8.ofNat (32 + Mouse.code m e), UInt8.ofNat (32 + (e.column + 1)),
          UInt8.ofNat (32 + (e.row + 1))]
      else []
    | .utf8 =>
      if e.column + 1 ≤ 2015 ∧ e.row + 1 ≤ 2015 then
        [0x1B, 0x5B, 0x4D] ++ Seq.wide (Mouse.code m e) ++ Seq.wide (e.column + 1) ++
          Seq.wide (e.row + 1)
      else []
    | .sgr =>
      [0x1B, 0x5B, 0x3C] ++ Seq.decimal (Mouse.code m e) ++ [0x3B] ++ Seq.decimal (e.column + 1) ++
        [0x3B] ++
        Seq.decimal (e.row + 1) ++
        [if e.action == .release then 0x6D else 0x4D]
    | .urxvt =>
      [0x1B, 0x5B] ++ Seq.decimal (32 + Mouse.code m e) ++ [0x3B] ++ Seq.decimal (e.column + 1) ++
        [0x3B] ++
        Seq.decimal (e.row + 1) ++
        [0x4D]
    | .pixels =>
      match e.pixels with
      | some (x, y) =>
        [0x1B, 0x5B, 0x3C] ++ Seq.decimal (Mouse.code m e) ++ [0x3B] ++ Seq.decimal x ++ [0x3B] ++
          Seq.decimal y ++
          [if e.action == .release then 0x6D else 0x4D]
      | none => []
  else []

@[expose]
def Event.bytes (m : Modes) : Event → List UInt8
  | .key k mods => Named.bytes m mods k
  | .paste text => pasteBytes m text
  | .mouse e => Mouse.bytes m e

@[expose]
def Key.ofChar (c : Char) : List Key :=
  if c.toNat = 0x1B then [.escape]
  else
    if c.toNat = 8 ∨ c.toNat = 0x7F then [.backspace]
    else
      if c.toNat = 9 then [.tab]
      else
        if c.toNat = 10 ∨ c.toNat = 13 then [.enter]
        else
          if c.toNat < 0x20 then [.control (UInt8.ofNat c.toNat)]
          else if printing c then [.text c] else []

@[expose]
def Named.keys (mods : Mods) : Named → List Key
  | .char c =>
    if printing c then
      if mods.alt then
        if (if mods.ctrl then Named.ctrlChar c else c).toNat = 0x1B then [.escape] else []
      else Key.ofChar (if mods.ctrl then Named.ctrlChar c else c)
    else []
  | .enter => if mods.alt then [] else [.enter]
  | .tab => if mods.alt || mods.shift then [] else [.tab]
  | .backspace => if mods.alt then [] else [.backspace]
  | .escape => [.escape]
  | .up => if mods.param = 1 then [.up] else []
  | .down => if mods.param = 1 then [.down] else []
  | .home => if mods.param = 1 then [.home] else []
  | .end_ => if mods.param = 1 then [.end] else []
  | _ => []

@[expose]
def Event.keys (m : Modes) : Event → List Key
  | .key k mods => Named.keys mods k
  | .paste text =>
    if m.bracketedPaste then ((bracketedChars text.toList).filter printing).map Key.text
    else (typedChars text.toList).flatMap Key.ofChar
  | .mouse _ => []

@[expose]
def Event.settles (m : Modes) (e : Event) : Bool :=
  !([0x1B] : List UInt8).isSuffixOf (Event.bytes m e) &&
    !([0x1B, 0x5B] : List UInt8).isSuffixOf (Event.bytes m e) &&
    !([0x1B, 0x4F] : List UInt8).isSuffixOf (Event.bytes m e) &&
    match Event.bytes m e with
    | [0x1B, 0x5B, 0x4D, _, c, r] => !(0xC2 ≤ c && c ≤ 0xDF || 0xC2 ≤ r && r ≤ 0xDF)
    | _ => true

@[expose]
def readBack (feed : State → UInt8 → State × List Key) (flush : State → State × List Key)
    (bytes : List UInt8) : State × List Key :=
  ((flush (run feed {} bytes).1).1, (run feed {} bytes).2 ++ (flush (run feed {} bytes).1).2)

end Input
