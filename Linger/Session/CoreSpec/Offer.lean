module

public import Input.CoreSpec
public import Linger.Session.CoreSpec.Events
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Ops

public section

namespace Linger.Session.Offer

@[expose]
def typeable (line : String) : Bool := !line.isEmpty && line.toList.all Input.printing

@[expose]
def bare (c : Char) : Bool :=
  decide (97 ≤ c.toNat ∧ c.toNat ≤ 122) || decide (65 ≤ c.toNat ∧ c.toNat ≤ 90) ||
    decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) ||
    ['-', '_', '.', '/', ':', '@', '+', ','].contains c

@[expose]
def plain (begun : List Char) (c : Char) : Bool := bare c || c == '=' && begun.head? == some '-'

inductive Reading where
  | open
  | quoted
  | escaped

@[expose]
def wordsFrom : Option (List Char) → Reading → List Char → Option (List (List Char))
  | word, .open, [] => some word.toList
  | _, .quoted, [] | _, .escaped, [] => none
  | word, .open, c :: rest =>
    if c = ' ' then (wordsFrom none .open rest).map (word.toList ++ ·)
    else
      if c = '\'' then wordsFrom (some (word.getD [])) .quoted rest
      else
        if c = '\\' then wordsFrom (some (word.getD [])) .escaped rest
        else
          if plain (word.getD []) c then wordsFrom (some (word.getD [] ++ [c])) .open rest else none
  | word, .quoted, c :: rest =>
    if c = '\'' then wordsFrom word .open rest
    else if c = '\\' then none else wordsFrom (some (word.getD [] ++ [c])) .quoted rest
  | word, .escaped, c :: rest =>
    if c = '\'' ∨ c = '\\' then wordsFrom (some (word.getD [] ++ [c])) .open rest else none

@[expose]
def words (line : String) : Option (List String) :=
  (wordsFrom none .open line.toList).map (·.map String.ofList)

structure Agent where
  name : String
  resume : List String
  chooses : List String
  flags : List String
  singles : List String
  deriving DecidableEq, Repr

inductive Role where
  | values
  | value
  | past
  deriving DecidableEq, Repr

@[expose]
def isOption (w : String) : Bool := w.toList.head? == some '-'

@[expose]
def kept (a : Agent) : Role → List String → List String
  | _, [] => []
  | role, w :: rest =>
    if isOption w then
      let option := String.ofList (w.toList.takeWhile (· != '='))
      if a.chooses.contains option then kept a .past rest
      else
        w ::
          kept a
            (if option != w || a.flags.contains option then .past
            else if a.singles.contains option then .value else .values)
            rest
    else
      match role with
      | .values => w :: kept a .values rest
      | .value => w :: kept a .past rest
      | .past => kept a .past rest

@[expose]
def baseName (path : List Char) : List Char := (path.reverse.takeWhile (· != '/')).reverse

@[expose]
def goesOn (a : Agent) (id : String) (ws : List String) (lines : List (List String)) :
    List String :=
  let names (w : String) : Bool := a.name.toList.isPrefixOf (baseName w.toList)
  let handed (w : String) : Bool := ws.contains w && !(kept a .past ws).contains w
  match
    (lines.find? (·.any names)).map fun line =>
      (line.takeWhile (!names ·), line.dropWhile (!names ·)) with
  | some (before, command :: args) =>
    let own :=
      if baseName command.toList = a.name.toList then []
      else (args.takeWhile (!isOption ·)).filter (!handed ·)
    before ++ command :: own ++ a.resume ++ id :: kept a .past args
  | _ => a.name :: a.resume ++ [id]

structure Seen where
  login : Bool := false
  shell : String := ""
  own : List String := []
  front : Option (List String) := none
  wrote : Bool := false
  talk : Option (Agent × String × List String) := none
  offered : Option String := none
  due : Bool := false
  over : Bool := false

@[expose]
def opens (shell : String) (own : List String) : Bool :=
  own.head?.any (fun w => baseName w.toList == baseName shell.toList) &&
    (own.drop 1).all fun w => ["-i", "-l", "-il", "-li", "--login"].contains w

@[expose]
def Seen.opens (s : Seen) : Bool := s.login || Offer.opens s.shell s.own

@[expose]
def Seen.command (s : Seen) : Option (List String) :=
  (s.front.filter fun _ => s.wrote).or (if s.opens then none else some s.own)

@[expose]
def whole (ws : List String) : Bool :=
  ws.head?.any (fun w => w.toList.head?.any (· != '-')) &&
    ws.all (fun w => w.toList.all fun c => Input.printing c && c != '\uFFFD') &&
    decide ((ws.map fun w => w.utf8ByteSize + 1).sum < 4096)

@[expose]
def goes (s : Seen) : Option (List String) :=
  (s.talk.map fun (a, id, ws) => goesOn a id ws s.command.toList).filter whole

@[expose]
def stands {V : Type} (T : Terminal.Ops V) (v : V) (line : String) : Bool :=
  let (x, y) := T.cursorPos v
  let shown (columns : Nat) : List Char :=
    ((List.range y).flatMap (fun r => (T.getRow v r).toList) ++
          (T.getRow v y).toList.take columns).filterMap
      fun cell => if cell.width = 0 then none else some cell.base
  line.toList.isSuffixOf (shown x) ||
    x + 1 == T.colCount v && line.toList.isSuffixOf (shown (x + 1))

@[expose]
def Holds {V : Type} (T : Terminal.Ops V) (v : V) (s : Seen) (held : Option String) : Prop :=
  if s.over && s.opens then held = none
  else
    match (goes s).or s.command with
    | some ws =>
      if whole ws then ∃ line, held = some line ∧ typeable line = true ∧ words line = some ws
      else held = none
    | none => held = (s.offered.filter fun line => s.due || stands T v line).filter typeable

abbrev Ran := Option String × String

@[expose]
def quietMs : Nat := 1000

@[expose]
def busyMs : Nat := 5000

structure Due where
  line : String
  prompted : Bool := false
  deriving DecidableEq, Repr

@[expose]
def next (m : Input.Modes) (roster : List Peer) (due : Due) :
    Option (Nat × List UInt8) × Option Due :=
  if m.bracketedPaste then
    match roster.find? fun c => c.attached && c.mode == .writable && !c.follows with
    | some c => (some (c.id, Input.pasteBytes m due.line), none)
    | none => (none, some { due with prompted := true })
  else (none, if due.prompted then none else some due)

@[expose]
def typed (typed : Bool) (offered : List UInt8) : List UInt8 := if typed then [] else offered

structure Offers (V : Type) where
  holds : V → Seen → Option String
  looks : Nat → Nat → Option Nat
  saves : Option Ran → Ran → Bool
  next : V → List Peer → Due → Option (Nat × List UInt8) × Option Due

@[expose, reducible]
def Held {V : Type} (T : Terminal.Ops V) (O : Offers V) : Prop :=
  ∀ (v : V) (s : Seen), Holds T v s (O.holds v s)

@[expose, reducible]
def Known {V : Type} (O : Offers V) : Prop :=
  (∀ wrote looked : Nat,
      looked < wrote + quietMs →
        ∃ due, O.looks wrote looked = some due ∧ due ≤ wrote + quietMs ∧ due ≤ looked + busyMs) ∧
    ∀ (saved : Option Ran) (ran : Ran), O.saves saved ran = false → saved = some ran

@[expose, reducible]
def Offered {V : Type} (T : Terminal.Ops V) (O : Offers V) : Prop :=
  ∀ (v : V) (roster : List Peer) (due : Due),
    O.next v roster due = next (keyModes (T.getModes v)) roster due

namespace Offers

@[expose]
def enters {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => (O.holds v s).map (· ++ "\r") }

@[expose]
def forgets {V : Type} (O : Offers V) : Offers V := { O with holds := fun _ _ => none }

@[expose]
def clings {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => (O.holds v s).or s.offered }

@[expose]
def unquoted {V : Type} (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      match s.command with
      | some ws => some (String.ofList ([' '].intercalate (ws.map String.toList)))
      | none => O.holds v s }

@[expose]
def forgetful {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => O.holds v { s with talk := none } }

@[expose]
def believes {V : Type} (T : Terminal.Ops V) (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      let (x, y) := T.cursorPos v
      let shown := String.ofList (((T.getRow v y).toList.take x).map (·.base))
      if typeable shown then some shown else O.holds v s }

@[expose]
def startled {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => O.holds v { s with wrote := true } }

@[expose]
def nests {V : Type} (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      O.holds v
        { s with
          login := false, shell := "" } }

@[expose]
def awaits {V : Type} (O : Offers V) : Offers V :=
  { O with looks := fun wrote _ => some (wrote + quietMs) }

@[expose]
def defers {V : Type} (O : Offers V) : Offers V := { O with saves := fun _ _ => false }

@[expose]
def eager {V : Type} (O : Offers V) : Offers V :=
  { O with
    next := fun _ roster due => (roster.head?.map fun c => (c.id, due.line.toUTF8.toList), none) }

@[expose]
def unsized {V : Type} (O : Offers V) : Offers V :=
  { O with
    next := fun v roster due =>
      O.next v
        (roster.map fun c =>
          { c with
            cols := max c.cols 1, rows := max c.rows 1 })
        due }

@[expose]
def repeats {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun v roster due => ((O.next v roster due).1, some due) }

@[expose]
def lingers {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun v roster due => O.next v roster { due with prompted := false } }

end Offers

end Linger.Session.Offer
