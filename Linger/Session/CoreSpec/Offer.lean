module

public import Input.CoreSpec
public import Linger.Session.CoreSpec.Events
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Ops

public section

/-! # The command a resume offers

Every program ends as its host loses power, and a resume starts its session's shell, never the
program that ran there. So each save of a session's checkpoint holds the line of the command that
runs in it (`Holds`), as the system tells it and never as the session's output does, which any
program there may write; the daemon looks at what runs, and saves what changed, before its host can
be long without it (`Known`); and a resume offers that line at the shell's first prompt, once, to a
person who is there to read it (`next`), whose client types it unless they typed first (`typed`),
where it waits for them to run it with Enter or to clear it: linger runs no command by itself. -/

namespace Linger.Session.Offer

/-! ## A line that waits at a prompt -/

/-- Whether a line can be typed at a prompt and wait there: it holds a character, and each of its
characters is printable (`Input.printing`), so that none of them ends the line, as a newline does,
or does what a control key does. -/
@[expose]
def typeable (line : String) : Bool := !line.isEmpty && line.toList.all Input.printing

/-- Whether a character stands for itself in a word of sh, bash, zsh and fish: an ASCII letter, an
ASCII digit or one of `-_./:@+,`. -/
@[expose]
def bare (c : Char) : Bool :=
  decide (97 ≤ c.toNat ∧ c.toNat ≤ 122) || decide (65 ≤ c.toNat ∧ c.toNat ≤ 90) ||
    decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) ||
    ['-', '_', '.', '/', ':', '@', '+', ','].contains c

/-- Whether a character stands for itself after `begun` in a word of those shells: a bare one, or
the `=` of an option. -/
@[expose]
def plain (begun : List Char) (c : Char) : Bool := bare c || c == '=' && begun.head? == some '-'

/-- What a shell reads next in a line. -/
inductive Reading where
  /-- A word's next character, a blank that ends the word, or what begins one of the next two. -/
  | open
  /-- What stands between single quotes. -/
  | quoted
  /-- The character after a backslash. -/
  | escaped

/-- The words of the rest of a line, from the word read so far, if one has begun, and what is read
next, as `words` reads them. -/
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

/-- **The words sh, bash, zsh and fish all read in a line**: blanks part them, a plain character
stands for itself (`plain`), one between single quotes too, but a backslash, which fish alone reads
otherwise there, and a backslash outside quotes gives the quote or the backslash after it; none of a
line that holds anything else, which one of them may read as more than a word. -/
@[expose]
def words (line : String) : Option (List String) :=
  (wordsFrom none .open line.toList).map (·.map String.ofList)

/-! ## An agent's conversation -/

/-- An agent: a program that holds a conversation with the person at its terminal, keeps it on disk
and can go on with it later; and how its command line says which conversation to go on with. -/
structure Agent where
  /-- The name its command has, or begins with, as a person's own wrapper of it may. -/
  name : String
  /-- The words before a conversation's ID that make its command go on with that conversation. -/
  resume : List String
  /-- Its options that choose a conversation, or go with the message that begins one. -/
  chooses : List String
  /-- Its other options that no value follows. -/
  flags : List String
  /-- Its other options that one value may follow. -/
  singles : List String
  deriving DecidableEq, Repr

/-- What a word of an agent's command line is when it is no option. -/
inductive Role where
  /-- A value of the option before it, as each word after it is, up to the next option. -/
  | values
  /-- The one value of the option before it. -/
  | value
  /-- What a conversation gone on with has no use for: the value of an option that chose one, or
  the message its person began it with, which it holds already. -/
  | past
  deriving DecidableEq, Repr

/-- Whether a word of a command line is an option. -/
@[expose]
def isOption (w : String) : Bool := w.toList.head? == some '-'

/-- The words after an agent's command that a command line keeps as it goes on with a conversation:
each option with its values, but those of `Agent.chooses`, and no message. An option the
agent does not name keeps each word up to the next one. -/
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

/-- The last name of a path. -/
@[expose]
def baseName (path : List Char) : List Char := (path.reverse.takeWhile (· != '/')).reverse

/-- **The words of a command line that goes on with the conversation `id` of the agent `a`**, which
runs with the words `ws` under one of the command lines `lines`: the first of them that names its
command, up to that name, then the words that go on with the conversation, and the options it had
(`kept`); or, when none names it, the agent's name and those words alone. A wrapper, whose name only
begins with the agent's, keeps where they were the words before its first option that it takes for
itself: those it does not hand to the agent as a command of its or as a message. -/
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

/-! ## What a save holds -/

/-- What a daemon knows of the command that runs in its session, as its last look that could tell
found it. -/
structure Seen where
  /-- Whether the session began with no command, so that its own program is its person's shell. -/
  login : Bool := false
  /-- The shell a resume opens, as SHELL names it. -/
  shell : String := ""
  /-- The words the session's own program runs with. -/
  own : List String := []
  /-- The words the program in the foreground of the session's terminal runs with, none where that is
  the session's own. -/
  front : Option (List String) := none
  /-- Whether the session's own program had written anything before that look. -/
  wrote : Bool := false
  /-- The agent in the foreground, the ID of the conversation it is in and the words it runs with,
  when the look finds them. -/
  talk : Option (Agent × String × List String) := none
  /-- The line this session's resume offers. -/
  offered : Option String := none
  /-- Whether that line has yet to be offered. -/
  due : Bool := false
  /-- Whether the session's own program ended by itself. -/
  over : Bool := false

/-- Whether the words `own` run the shell `shell` as a resume opens it: by its name, with no word but
an option that makes it a person's or a login shell. -/
@[expose]
def opens (shell : String) (own : List String) : Bool :=
  own.head?.any (fun w => baseName w.toList == baseName shell.toList) &&
    (own.drop 1).all fun w => ["-i", "-l", "-il", "-li", "--login"].contains w

/-- Whether the session's own program is the shell that a resume opens in any case. -/
@[expose]
def Seen.opens (s : Seen) : Bool := s.login || Offer.opens s.shell s.own

/-- The words of the command that runs in a session: those of the program in the foreground, once
the session's own has written anything, since what runs before is part of its start; and else those of
the session's own, unless a resume opens it in any case (`Seen.opens`). -/
@[expose]
def Seen.command (s : Seen) : Option (List String) :=
  (s.front.filter fun _ => s.wrote).or (if s.opens then none else some s.own)

/-- Whether the words a program runs with are its whole command line and can be typed again: the
first is not empty and begins with no dash, which marks a login shell's; every character is
printable and none is U+FFFD, which stands for a byte that is no text; and, with the NUL after each,
they take fewer bytes than the 4096 that a reader of them reads. -/
@[expose]
def whole (ws : List String) : Bool :=
  ws.head?.any (fun w => w.toList.head?.any (· != '-')) &&
    ws.all (fun w => w.toList.all fun c => Input.printing c && c != '\uFFFD') &&
    decide ((ws.map fun w => w.utf8ByteSize + 1).sum < 4096)

/-- The words of the command that goes on with the conversation of the agent in the foreground
(`goesOn`), by the words the command and it run with, when the look found one and they can be typed
(`whole`). -/
@[expose]
def goes (s : Seen) : Option (List String) :=
  (s.talk.map fun (a, id, ws) => goesOn a id ws s.command.toList).filter whole

/-- Whether a line stands typed on the screen of the terminal `v`, of the emulator `T`, unrun: the
characters the screen shows before its cursor, or up to it on the last column, where a cursor waits
to wrap, end with the line's, row after row and without what a row pads a wide character with. -/
@[expose]
def stands {V : Type} (T : Terminal.Ops V) (v : V) (line : String) : Bool :=
  let (x, y) := T.cursorPos v
  let shown (columns : Nat) : List Char :=
    ((List.range y).flatMap (fun r => (T.getRow v r).toList) ++
          (T.getRow v y).toList.take columns).filterMap
      fun cell => if cell.width = 0 then none else some cell.base
  line.toList.isSuffixOf (shown x) ||
    x + 1 == T.colCount v && line.toList.isSuffixOf (shown (x + 1))

/-- **What a save holds of the command that runs in its session**, `held`, of what the daemon knows,
`s`, and the session's terminal `v`, of the emulator `T`, so that a resume offers it: for an agent in
a conversation, a line that sh, bash, zsh and fish read (`words`) as the command that goes on with
that very conversation (`goes`); for any other command (`Seen.command`), a line they read as the very
words it runs with, when they can be typed again (`whole`); where none runs, the line a resume
offered while it is yet to be offered or stands at the prompt unrun (`stands`); and none once the
session's shell ended by itself. Every line it holds can be typed and then waits (`typeable`). -/
@[expose]
def Holds {V : Type} (T : Terminal.Ops V) (v : V) (s : Seen) (held : Option String) : Prop :=
  if s.over && s.opens then held = none
  else
    match (goes s).or s.command with
    | some ws =>
      if whole ws then ∃ line, held = some line ∧ typeable line = true ∧ words line = some ws
      else held = none
    | none => held = (s.offered.filter fun line => s.due || stands T v line).filter typeable

/-! ## When a daemon looks, and what it then saves -/

/-- What a save holds of what runs in its session: the line of its command, and the directory of the
session's own program. -/
abbrev Ran := Option String × String

/-- How long a session's program has written nothing when its daemon looks at what runs: a second, by
which a command someone typed runs and a shell whose command ended is back at its prompt. -/
@[expose]
def quietMs : Nat := 1000

/-- How long after a look the next one comes while the program goes on writing. -/
@[expose]
def busyMs : Nat := 5000

/-! ## When a resume offers it, and who types it -/

/-- The line a resume has yet to offer. -/
structure Due where
  /-- The line. -/
  line : String
  /-- Whether the program has taken pastes since the resume, as a shell does at a prompt. -/
  prompted : Bool := false
  deriving DecidableEq, Repr

/-- **To whom a resume offers its line**, as a round of its session ends, of the modes `m` its
terminal then has: the bytes that type the line as a paste, to the first of the connections `roster`
on which a person can type and whose terminal has a size (`Peer.follows`), once the program takes
pastes, as a shell does from its first prompt on; and what it then has yet to offer. A client that
attaches for a terminal elsewhere says that terminal's size only after what was typed there before,
so that no line meets a key pressed before anything showed. It offers the line once, and never once
the program took pastes and no longer does, since whoever ran something at that prompt has gone on
without it. -/
@[expose]
def next (m : Input.Modes) (roster : List Peer) (due : Due) :
    Option (Nat × List UInt8) × Option Due :=
  if m.bracketedPaste then
    match roster.find? fun c => c.attached && c.mode == .writable && !c.follows with
    | some c => (some (c.id, Input.pasteBytes m due.line), none)
    | none => (none, some { due with prompted := true })
  else (none, if due.prompted then none else some due)

/-- **What a client types of a line it is offered**, the bytes `offered`, of whether its person
`typed` anything since it attached: all of it, or nothing once they did, so that what they typed
joins no line they did not see. -/
@[expose]
def typed (typed : Bool) (offered : List UInt8) : List UInt8 := if typed then [] else offered

/-! ## linger's part -/

/-- What linger does with the command that runs in a session, over terminals of type `V`. -/
structure Offers (V : Type) where
  /-- The line a save of the session's checkpoint holds, of the session's terminal and what the
  daemon knows. -/
  holds : V → Seen → Option String
  /-- When the daemon next looks at what runs, if at all before the program writes again, of when the
  program last wrote and when the daemon last looked, in milliseconds. -/
  looks : Nat → Nat → Option Nat
  /-- Whether a look asks a save, of what the save last asked holds and what the look found. -/
  saves : Option Ran → Ran → Bool
  /-- What the daemon offers as a round ends, to which connection, and what it has yet to offer, of
  the session's terminal and connections after the round and what it had yet to offer. -/
  next : V → List Peer → Due → Option (Nat × List UInt8) × Option Due

/-- **A save holds the command that runs in its session** (`command_held`), of linger's part `O`
and the emulator `T`: at every terminal and whatever the daemon knows, the line `Holds` says. -/
@[expose, reducible]
def Held {V : Type} (T : Terminal.Ops V) (O : Offers V) : Prop :=
  ∀ (v : V) (s : Seen), Holds T v s (O.holds v s)

/-- **A save is never far behind what runs in its session** (`command_known`), of linger's part `O`:
the daemon's next look at the command and the directory comes no later than a second after the
program last wrote and than five seconds after its last look, unless it looked since that second, and
a look asks a save unless the save last asked holds what it found. So a host that loses power, or
ends every program as it shuts down, takes no more with it than that, and what changed without a
word. -/
@[expose, reducible]
def Known {V : Type} (O : Offers V) : Prop :=
  (∀ wrote looked : Nat,
      looked < wrote + quietMs →
        ∃ due, O.looks wrote looked = some due ∧ due ≤ wrote + quietMs ∧ due ≤ looked + busyMs) ∧
    ∀ (saved : Option Ran) (ran : Ran), O.saves saved ran = false → saved = some ran

/-- **A resume offers the command once, to a person at a prompt** (`command_offered`), of linger's
part `O` and the emulator `T`: at every terminal, connections and line, what `next` says under the
modes the terminal has. What the client it offers it to types of it, `attach_goes_on` says. -/
@[expose, reducible]
def Offered {V : Type} (T : Terminal.Ops V) (O : Offers V) : Prop :=
  ∀ (v : V) (roster : List Peer) (due : Due),
    O.next v roster due = next (keyModes (T.getModes v)) roster due

/-! ## Wrong parts -/

namespace Offers

/-- A wrong part: `O`, whose saves end each line they hold with a carriage return, so that a resume
runs the command by itself. -/
@[expose]
def enters {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => (O.holds v s).map (· ++ "\r") }

/-- A wrong part: `O`, whose saves hold no command. -/
@[expose]
def forgets {V : Type} (O : Offers V) : Offers V := { O with holds := fun _ _ => none }

/-- A wrong part: `O`, whose saves go on holding the line a resume offered once it was run. -/
@[expose]
def clings {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => (O.holds v s).or s.offered }

/-- A wrong part: `O`, whose saves join a program's words with blanks, quoting none, so that a shell
reads a word that holds a blank as two. -/
@[expose]
def unquoted {V : Type} (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      match s.command with
      | some ws => some (String.ofList ([' '].intercalate (ws.map String.toList)))
      | none => O.holds v s }

/-- A wrong part: `O`, whose saves hold an agent's command as it was typed, which begins another
conversation or goes on with whichever was its directory's last. -/
@[expose]
def forgetful {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => O.holds v { s with talk := none } }

/-- A wrong part: `O`, whose saves hold what the terminal shows before its cursor, which any program
of the session may have written there. -/
@[expose]
def believes {V : Type} (T : Terminal.Ops V) (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      let (x, y) := T.cursorPos v
      let shown := String.ofList (((T.getRow v y).toList.take x).map (·.base))
      if typeable shown then some shown else O.holds v s }

/-- A wrong part: `O`, whose saves take what the session's program runs as it starts for its
command. -/
@[expose]
def startled {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => O.holds v { s with wrote := true } }

/-- A wrong part: `O`, whose saves take the shell that a resume opens in any case for a command, which
the resume then offers to run within itself. -/
@[expose]
def nests {V : Type} (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      O.holds v
        { s with
          login := false, shell := "" } }

/-- A wrong part: `O`, whose daemon looks only once the program is quiet, however long it goes on
writing. -/
@[expose]
def awaits {V : Type} (O : Offers V) : Offers V :=
  { O with looks := fun wrote _ => some (wrote + quietMs) }

/-- A wrong part: `O`, whose looks ask no save, so that what they find waits for one that something
else asks. -/
@[expose]
def defers {V : Type} (O : Offers V) : Offers V := { O with saves := fun _ _ => false }

/-- A wrong part: `O`, which offers the line whatever reads it, so that a program the shell's start
runs may read it. -/
@[expose]
def eager {V : Type} (O : Offers V) : Offers V :=
  { O with
    next := fun _ roster due => (roster.head?.map fun c => (c.id, due.line.toUTF8.toList), none) }

/-- A wrong part: `O`, which offers the line to a client that has yet to say its terminal's size. -/
@[expose]
def unsized {V : Type} (O : Offers V) : Offers V :=
  { O with
    next := fun v roster due =>
      O.next v
        (roster.map fun c =>
          { c with
            cols := max c.cols 1, rows := max c.rows 1 })
        due }

/-- A wrong part: `O`, which still has to offer the line it offered, and so offers it again. -/
@[expose]
def repeats {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun v roster due => ((O.next v roster due).1, some due) }

/-- A wrong part: `O`, which offers the line at a later prompt than the first. -/
@[expose]
def lingers {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun v roster due => O.next v roster { due with prompted := false } }

end Offers

end Linger.Session.Offer
