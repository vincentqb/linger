module

public section

-- \cite{kitty-keyboard, ctlseqs}
namespace Terminal.Keys

@[expose]
def depth : Nat := 8

structure Stack where
  flags : List Nat
  bounded : flags.length ≤ depth

@[expose]
def Stack.empty : Stack := ⟨[], by decide⟩

@[expose]
def Stack.top (s : Stack) : Nat := s.flags.headD 0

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

@[expose]
def apply (f m e : Nat) : Nat :=
  if m = 1 then f % 128
  else if m = 2 then e ||| f % 128 else if m = 3 then e &&& (127 ^^^ f % 128) else e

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

@[expose]
def Stack.pop (n : Nat) (s : Stack) : Stack where
  flags := s.flags.drop n
  bounded := by
    have h := s.bounded
    simp only [List.length_drop]
    omega

structure State where
  main : Stack
  alt : Stack
  onAlt : Bool
  level : Nat
  resource : Nat

@[expose]
def State.stack (k : State) (alt : Bool) : Stack := if alt then k.alt else k.main

@[expose]
def State.onShown (g : Stack → Stack) (k : State) : State :=
  if k.onAlt then { k with alt := g k.alt } else { k with main := g k.main }

@[expose]
def State.reset (hard : Bool) (k : State) : State :=
  { k with
    main := .empty, alt := .empty, onAlt := k.onAlt && !hard, level := k.resource }

@[expose]
def modify (ps : List (Option Nat)) (k : State) : State :=
  match ps with
  | [] | [some 4] | some 4 :: none :: _ => { k with level := k.resource }
  | some 4 :: some v :: _ => if v < 4 then { k with level := v } else k
  | _ => k

@[expose]
def number (digits : List UInt8) : Nat := digits.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0

@[expose]
def fields : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    if b = 0x3B then [] :: fields bs
    else
      match fields bs with
      | f :: fs => (b :: f) :: fs
      | [] => [[b]]

@[expose]
def params (bytes : List UInt8) : Option (List (Option Nat)) :=
  if bytes.all fun b => 0x30 ≤ b && b ≤ 0x39 || b == 0x3B then
    if bytes = [] then some []
    else some ((fields bytes).map fun ds => if ds = [] then none else some (number ds))
  else none

@[expose]
def kitty (ps : List (Option Nat)) : List Nat :=
  (if ps.getLast? = some none then ps.dropLast else ps).map fun p => p.getD 0

@[expose]
def screenMode (p : Option Nat) : Bool := p == some 47 || p == some 1047 || p == some 1049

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

inductive Scan where
  | ground
  | esc
  | inter
  | csi (body : List UInt8)
  | str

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

@[expose]
def run (k : State) (sc : Scan) (bytes : List UInt8) : State × Scan := bytes.foldl step (k, sc)

@[expose]
def after (k : State) (bytes : List UInt8) : State := (run k .ground bytes).1

@[expose, reducible]
def Legacy (k : State) (alt : Bool) : Prop := (k.stack alt).top = 0 ∧ k.level = k.resource

@[expose, reducible]
def Quiets (bytes : List UInt8) : Prop :=
  ∀ k, Legacy (after k bytes) (after k bytes).onAlt ∧ Legacy (after k bytes) k.onAlt

@[expose, reducible]
def QuietsBoth (bytes : List UInt8) : Prop :=
  ∀ k, Legacy (after k bytes) false ∧ Legacy (after k bytes) true

@[expose, reducible]
def QuietsOn (alt : Bool) (bytes : List UInt8) : Prop :=
  ∀ k, (after k bytes).onAlt = alt ∧ Legacy (after k bytes) alt

end Terminal.Keys
