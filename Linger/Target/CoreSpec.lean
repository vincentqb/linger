module

public section

namespace Linger.Target.Name

@[expose] def okChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '+'

@[expose] def maxLen : Nat := 80

@[expose] def Valid (s : String) : Prop :=
  s.toList.length > 0 ∧
    s.toList.length ≤ maxLen ∧ (∀ c ∈ s.toList, okChar c) ∧ s.toList.head? ≠ some '.'

-- \cite{uax9}
@[expose] def bidiControl (c : Char) : Bool :=
  c.toNat == 0x061C || c.toNat == 0x200E || c.toNat == 0x200F ||
    (0x202A ≤ c.toNat && c.toNat ≤ 0x202E) || (0x2066 ≤ c.toNat && c.toNat ≤ 0x2069)

@[expose] def textChar (c : Char) : Bool :=
  !(c.toNat < 0x20 || c.toNat == 0x7F || (0x80 ≤ c.toNat && c.toNat < 0xA0)) && !bidiControl c &&
    c != '@'

@[expose] def shown (s : String) : String :=
  String.ofList (s.toList.map fun c => if textChar c || c == '@' then c else '_')

@[expose] def maxBytes : Nat := 120

@[expose] def Usable (s : String) : Prop :=
  s.toList.any (· != ' ') = true ∧
    s.toUTF8.size ≤ maxBytes ∧ (∀ c ∈ s.toList, textChar c = true) ∧ s.toList.head? ≠ some '-'

@[expose] def Accepted (s : String) : Prop := Usable s ∨ Valid s

instance Usable.decidable (s : String) : Decidable (Usable s) :=
  inferInstanceAs
    (Decidable
      (s.toList.any (· != ' ') = true ∧
        s.toUTF8.size ≤ maxBytes ∧ (∀ c ∈ s.toList, textChar c = true) ∧ s.toList.head? ≠ some '-'))

instance Valid.decidable (s : String) : Decidable (Valid s) :=
  inferInstanceAs
    (Decidable
      (s.toList.length > 0 ∧
        s.toList.length ≤ maxLen ∧ (∀ c ∈ s.toList, okChar c) ∧ s.toList.head? ≠ some '.'))

instance Accepted.decidable (s : String) : Decidable (Accepted s) :=
  inferInstanceAs (Decidable (Usable s ∨ Valid s))

@[expose] def accepting (s : String) : Option String := if Accepted s then some s else none

@[expose] def defaultName : String := "main"

end Linger.Target.Name

namespace Linger.Target.Remote

@[expose] def hostClean (h : String) : Bool :=
  h.toList.all (fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160))

@[expose] def validOf (accept : String → Option String) (target : String) : Bool :=
  !target.isEmpty && (accept ((target.splitOn "@").headD "")).isSome && hostClean target &&
    ((target.splitOn "@").tail.isEmpty ||
      !(String.intercalate "@" (target.splitOn "@").tail).isEmpty)

@[expose] def operand (args : List String) : Option (String × List String) :=
  match args with
  | "--" :: name :: rest => some (name, rest)
  | name :: rest => if name.startsWith "-" then none else some (name, rest)
  | [] => none

structure Transport where
  command : List String
  deriving DecidableEq, Repr, Inhabited

@[expose] def dropControls (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160)))

@[expose] def firstDupHost : List String → Option String
  | [] => none
  | h :: t => if t.contains h then some h else firstDupHost t

@[expose] def exactHosts (hosts : List String) : Except String (List String) :=
  match firstDupHost hosts with
  | some h => .error s!"remote host '{dropControls h}' listed more than once"
  | none =>
    match hosts.find? (!hostClean ·) with
    | some h => .error s!"remote host '{dropControls h}' contains a control character"
    | none => .ok hosts

@[expose] def ssh (host : String) : Transport := { command := ["ssh", "-T", "--", host] }

structure Target where
  name : String
  host : Option String
  deriving BEq, Repr

@[expose] def targetOf (targetValid : String → Bool) (target : String) : Option Target :=
  if targetValid target then
    let parts := target.splitOn "@"
    some
      { name := parts.headD ""
        host := if parts.tail.isEmpty then none else some (String.intercalate "@" parts.tail) }
  else none

@[expose] def lineWords (line : String) : List String :=
  (line.splitToList Char.isWhitespace).filter (!·.isEmpty)

@[expose] def transportOf (host : String) (rest : List String) : Transport :=
  if rest.isEmpty then ssh host else { command := rest }

@[expose] def configLine (line : String) : Option (String × Transport) :=
  match lineWords line with
  | [] => none
  | host :: rest => if host.startsWith "#" then none else some (host, transportOf host rest)

@[expose] def configOf (checkHosts : List String → Except String (List String))
    (scrub : String → String) (lines : List String) :
    Except String (List (String × Transport)) := do
  let entries := lines.filterMap configLine
  let _ ← checkHosts (entries.map (·.1))
  match entries.find? (fun entry => !entry.2.command.all hostClean) with
  | some (host, _) =>
    .error s!"remote host '{scrub host}': a word of its command holds a control character"
  | none =>
    .ok entries

@[expose] def transportIn (config : List (String × Transport)) (host : String) : Transport :=
  (config.lookup host).getD (ssh host)

end Linger.Target.Remote

namespace Linger.Target

structure Targets where
  check : String → Option String
  accept : String → Option String
  fresh : String → Option String
  targetArgs : List String → Option (String × List String)
  argv : Remote.Transport → List String
  scrub : String → String
  checkHosts : List String → Except String (List String)
  targetValid : String → Bool
  config : List String → Except String (List (String × Remote.Transport))
  transportFor : List (String × Remote.Transport) → String → Remote.Transport
  parseTarget : String → Option Remote.Target

end Linger.Target
