module

public section

/-! # The keys a terminal sends

How a terminal sends the keys a person presses, as the sequences a program writes set it, in the
two protocols that change it. kitty's keyboard flags, as kitty 0.50.0 keeps them: a stack of them
on each screen, which DECSET and DECRST 1049, 1047 and 47 switch as they switch the screen, with
`CSI > f u` pushing flags, `CSI = f ; m u` setting the top entry's and `CSI < n u` popping `n`
entries. xterm's modifyOtherKeys, as xterm 414 keeps it: `CSI > 4 ; v m` sets it, the bare
`CSI > 4 m` and `CSI > m` return it to the resource the person set, and `CSI > 4 n` turns it off.
RIS and DECSTR empty both stacks and return modifyOtherKeys to the resource, and RIS shows the main
screen. Neither terminal reads the other's sequences, xterm ignoring `CSI < n u` and kitty logging
`CSI > 4 m` and doing nothing, so the state holds both protocols at once, and a state whose keys
arrive as legacy bytes (`Legacy`) is one in which each terminal sends them so.

The terminal reads its stream as ECMA-48 divides it, as xterm's parser reads it (`Scan`): an ESC
begins a sequence wherever it comes, ending the sequence or the string it interrupts. kitty 0.50
reads a stream otherwise from inside a sequence: it drops an ESC that comes inside a control
sequence, ending the sequence, and ends a string only at BEL or ST. So the claims over it read
linger's bytes from a boundary between sequences (`after`), where both read them alike, and the ST
that leads what linger writes as it repaints or hands a terminal back ends whatever a program left
open. No other sequence changes the keys or the screen the model holds: XTRESTORE (`CSI ? Pm r`),
which can switch the screen by restoring 1049, and C1 controls, which linger never writes, are not
read. Bodies are exposed: each definition here is its own specification. -/

namespace Terminal.Keys

/-- The most entries kitty keeps on a screen's stack of keyboard flags. -/
@[expose]
def depth : Nat := 8

/-- A screen's stack of kitty's keyboard flags, the top first, as kitty 0.50.0 keeps it: at most
`depth` entries, each the seven bits of flags a program pushed or set. -/
structure Stack where
  /-- The entries, the top first. -/
  flags : List Nat
  /-- At most `depth` of them. -/
  bounded : flags.length ≤ depth

/-- The empty stack, which a terminal starts with and RIS and DECSTR leave. -/
@[expose]
def Stack.empty : Stack := ⟨[], by decide⟩

/-- The flags in effect: the top entry's, and none on an empty stack. -/
@[expose]
def Stack.top (s : Stack) : Nat := s.flags.headD 0

/-- `CSI > f u`: the flags `f`, seven bits of them, pushed. A push onto a full stack drops its
bottom entry, and a push onto an empty one keeps an entry of no flags beneath, where kitty marks
the slot it found unused. -/
@[expose]
def Stack.push (f : Nat) (s : Stack) : Stack where
  flags :=
    if s.flags = [] then [f % 128, 0]
    else if s.flags.length < depth then f % 128 :: s.flags else f % 128 :: s.flags.dropLast
  bounded := by
    have h := s.bounded
    unfold depth at h ⊢
    split
    · simp
    · split
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons, List.length_dropLast]
        omega

/-- What `CSI = f ; m u` makes of an entry's flags `e`: the flags `f`, seven bits of them, for `m`
1, those of either for 2, those of `e` but `f`'s for 3, and `e` for any other. -/
@[expose]
def apply (f m e : Nat) : Nat :=
  if m = 1 then f % 128
  else if m = 2 then e ||| f % 128 else if m = 3 then e &&& (127 ^^^ f % 128) else e

/-- `CSI = f ; m u`: the top entry's flags made `apply f m` of them, where a set on an empty stack
creates the entry it sets. -/
@[expose]
def Stack.set (f m : Nat) (s : Stack) : Stack where
  flags :=
    match s.flags with
    | [] => [apply f m 0]
    | e :: es => apply f m e :: es
  bounded := by
    have h := s.bounded
    unfold depth at h ⊢
    split
    · simp
    · rename_i e es heq
      rw [heq] at h
      simpa using h

/-- `CSI < n u`: the top `n` entries popped, every entry when the stack holds fewer. -/
@[expose]
def Stack.pop (n : Nat) (s : Stack) : Stack where
  flags := s.flags.drop n
  bounded := by
    have h := s.bounded
    simp only [List.length_drop]
    omega

/-- What sets the keys a terminal sends: kitty's stack of flags on each screen, which screen is
shown, xterm's modifyOtherKeys and the modifyOtherKeys resource the person set, which xterm starts
with and returns to. -/
structure State where
  /-- The main screen's stack. -/
  main : Stack
  /-- The alternate screen's stack. -/
  alt : Stack
  /-- Whether the alternate screen is shown. -/
  onAlt : Bool
  /-- modifyOtherKeys: 0 for none, 1, 2 or 3. -/
  level : Nat
  /-- The modifyOtherKeys resource the person set, 0 unless they set it. -/
  resource : Nat

/-- The stack of the alternate screen when `alt`, else of the main one. -/
@[expose]
def State.stack (k : State) (alt : Bool) : Stack := if alt then k.alt else k.main

/-- `k` with the stack of the screen it shows made `g` of it. -/
@[expose]
def State.onShown (g : Stack → Stack) (k : State) : State :=
  if k.onAlt then { k with alt := g k.alt } else { k with main := g k.main }

/-- What RIS, when `hard`, and DECSTR make of the keys: both stacks emptied and modifyOtherKeys
the person's own, and with RIS the main screen shown. -/
@[expose]
def State.reset (hard : Bool) (k : State) : State :=
  { k with
    main := .empty, alt := .empty, onAlt := k.onAlt && !hard, level := k.resource }

/-- What xterm's `CSI > Pp ; Pv m` makes of modifyOtherKeys, of its parameters, each `none` when
empty: with no parameter it returns every modifier, modifyOtherKeys among them, to its resource;
with 4 and no value or an empty one it returns modifyOtherKeys to its resource; with 4 and a value
below 4 it sets it; and anything else leaves it. -/
@[expose]
def modify (ps : List (Option Nat)) (k : State) : State :=
  match ps with
  | [] | [some 4] | some 4 :: none :: _ => { k with level := k.resource }
  | some 4 :: some v :: _ => if v < 4 then { k with level := v } else k
  | _ => k

/-- A parameter's value, of its decimal digits. -/
@[expose]
def number (digits : List UInt8) : Nat := digits.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0

/-- The fields of a control sequence's parameter bytes, between its semicolons. -/
@[expose]
def fields : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    if b = 0x3B then [] :: fields bs
    else
      match fields bs with
      | f :: fs => (b :: f) :: fs
      | [] => [[b]]

/-- The parameters of the bytes between a control sequence's private marker and its final byte,
each `none` when empty: none at all when the bytes hold anything but digits and `;`, a
sub-parameter, an intermediate byte or a second marker, which make a sequence none of the
model's. -/
@[expose]
def params (bytes : List UInt8) : Option (List (Option Nat)) :=
  if bytes.all fun b => 0x30 ≤ b && b ≤ 0x39 || b == 0x3B then
    if bytes = [] then some []
    else some ((fields bytes).map fun ds => if ds = [] then none else some (number ds))
  else none

/-- The parameters kitty reads, of those `params` gives: an empty one as 0, but the last, which it
drops when empty. -/
@[expose]
def kitty (ps : List (Option Nat)) : List Nat :=
  (if ps.getLast? = some none then ps.dropLast else ps).map fun p => p.getD 0

/-- Whether a DEC private mode is one that switches the screen: 47, 1047 or 1049. -/
@[expose]
def screenMode (p : Option Nat) : Bool := p == some 47 || p == some 1047 || p == some 1049

/-- What a control sequence makes of the keys, of the bytes between CSI and its final byte and the
final byte. With `>`: kitty's push (`u`, of flags 0 by default), xterm's modifyOtherKeys (`m`,
`modify`) and its disabling (`CSI > 4 n`, which leaves none, as 0 does). With `<`: kitty's pop
(`u`, of one entry by default). With `=`: kitty's set (`u`, of flags 0 and mode 1 by default).
kitty reads their parameters as `kitty` gives them and does nothing with more than a push or a pop
takes, one, or a set, two. With `?`: DECSET (`h`) and DECRST (`l`) of a mode that switches the
screen (`screenMode`), which shows the alternate screen or the main one and so switches the stack
in effect, kitty switching it only as the screen changes. Without a marker, DECSTR (`CSI ! p`).
Any other sequence leaves the keys. -/
@[expose]
def csi (body : List UInt8) (final : UInt8) (k : State) : State :=
  match body with
  | 0x3E :: rest =>
    match params rest with
    | some ps =>
      if final = 0x75 then
        match kitty ps with
        | [] => k.onShown (Stack.push 0)
        | [f] => k.onShown (Stack.push f)
        | _ => k
      else
        if final = 0x6D then modify ps k
        else
          if final = 0x6E then
            match ps with
            | some 4 :: _ => { k with level := 0 }
            | _ => k
          else k
    | none => k
  | 0x3C :: rest =>
    if final = 0x75 then
      match (params rest).map kitty with
      | some [] => k.onShown (Stack.pop 1)
      | some [n] => k.onShown (Stack.pop n)
      | _ => k
    else k
  | 0x3D :: rest =>
    if final = 0x75 then
      match (params rest).map kitty with
      | some [] => k.onShown (Stack.set 0 1)
      | some [f] => k.onShown (Stack.set f 1)
      | some [f, m] => k.onShown (Stack.set f m)
      | _ => k
    else k
  | 0x3F :: rest =>
    if final = 0x68 ∨ final = 0x6C then
      match params rest with
      | some ps => if ps.any screenMode then { k with onAlt := final = 0x68 } else k
      | none => k
    else k
  | _ => if body = [0x21] ∧ final = 0x70 then k.reset false else k

/-- Where a terminal is in its stream, as far as the keys go: between sequences (`ground`), after
an ESC (`esc`), among an escape sequence's intermediate bytes (`inter`), in a control sequence,
with the parameter and intermediate bytes read so far (`csi`), or in a string (`str`), an OSC,
DCS, SOS, PM or APC. -/
inductive Scan where
  /-- Between sequences. -/
  | ground
  /-- After an ESC. -/
  | esc
  /-- Among an escape sequence's intermediate bytes. -/
  | inter
  /-- In a control sequence, with the bytes read after CSI. -/
  | csi (body : List UInt8)
  /-- In a string. -/
  | str

/-- One byte of the stream, read as ECMA-48 divides it and as xterm's parser reads it: ESC begins
a sequence from any state, CAN and SUB cancel one, a control inside a sequence leaves it open, BEL
ends a string, and the sequences the model reads act as they end: RIS (`ESC c`) and the control
sequences `csi` reads. -/
@[expose]
def step : State × Scan → UInt8 → State × Scan
  | (k, sc), b =>
    if b = 0x1B then (k, .esc)
    else
      if b = 0x18 ∨ b = 0x1A then (k, .ground)
      else
        match sc with
        | .ground => (k, .ground)
        | .esc =>
          if b = 0x5B then (k, .csi [])
          else
            if b = 0x5D ∨ b = 0x50 ∨ b = 0x58 ∨ b = 0x5E ∨ b = 0x5F then (k, .str)
            else
              if b = 0x63 then (k.reset true, .ground)
              else
                if 0x20 ≤ b ∧ b ≤ 0x2F then (k, .inter)
                else if b < 0x20 ∨ b = 0x7F then (k, .esc) else (k, .ground)
        | .inter => if b ≤ 0x2F ∨ b = 0x7F then (k, .inter) else (k, .ground)
        | .csi body =>
          if 0x20 ≤ b ∧ b ≤ 0x3F then (k, .csi (body ++ [b]))
          else
            if 0x40 ≤ b ∧ b ≤ 0x7E then (csi body b k, .ground)
            else if b < 0x20 ∨ b = 0x7F then (k, .csi body) else (k, .ground)
        | .str => if b = 0x07 then (k, .ground) else (k, .str)

/-- The keys after a terminal reads `bytes` from the keys `k`, in the state `sc` of its stream,
and where it is in its stream then. -/
@[expose]
def run (k : State) (sc : Scan) (bytes : List UInt8) : State × Scan := bytes.foldl step (k, sc)

/-- The keys after a terminal reads `bytes` from the keys `k`, between sequences. -/
@[expose]
def after (k : State) (bytes : List UInt8) : State := (run k .ground bytes).1

/-- **Keys arrive as legacy bytes** on the alternate screen when `alt`, else on the main one: its
stack holds no flags, as kitty starts, and modifyOtherKeys is the person's own, so that each key is
sent as the person set the terminal to send it, the legacy bytes unless they set modifyOtherKeys
themselves. -/
@[expose, reducible]
def Legacy (k : State) (alt : Bool) : Prop := (k.stack alt).top = 0 ∧ k.level = k.resource

/-- **Bytes that quiet the keys where they draw and where they took the terminal**: read from any
keys, between sequences, they leave keys arriving as legacy bytes on the screen they leave shown
and on the screen shown before them, the one a program that writes nothing more about the screen
hands back to. -/
@[expose, reducible]
def Quiets (bytes : List UInt8) : Prop :=
  ∀ k, Legacy (after k bytes) (after k bytes).onAlt ∧ Legacy (after k bytes) k.onAlt

/-- **Bytes that quiet the keys on both screens**: read from any keys, between sequences, they
leave keys arriving as legacy bytes on the main screen and on the alternate one. -/
@[expose, reducible]
def QuietsBoth (bytes : List UInt8) : Prop :=
  ∀ k, Legacy (after k bytes) false ∧ Legacy (after k bytes) true

/-- **Bytes that quiet the keys on a screen they show**: read from any keys, between sequences,
they leave the alternate screen shown when `alt`, else the main one, with keys arriving there as
legacy bytes. -/
@[expose, reducible]
def QuietsOn (alt : Bool) (bytes : List UInt8) : Prop :=
  ∀ k, (after k bytes).onAlt = alt ∧ Legacy (after k bytes) alt

end Terminal.Keys
