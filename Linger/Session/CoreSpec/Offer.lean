module

public import Input.CoreSpec
public import Linger.Session.CoreSpec.Events
public import Terminal.CoreSpec
public import Terminal.CoreSpec.Ops

public section

/-! # The command a resume offers

Every program ends as its host loses power, and a resume starts its session's shell, never the
program that ran there. So each save of a session's checkpoint holds the line of the command that
runs in it (`Holds`), and a resume types that line at the shell's prompt, once and to a person who
is there to read it (`next`), where it waits for them to run it with Enter or to clear it: linger
runs no command by itself. -/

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

/-- What stands in the foreground of a session's terminal, as a save of its checkpoint finds it. -/
inductive Front where
  /-- The save cannot tell: the host reports none, the session's shell is still starting, or a
  signal ends the session, which ends the programs in it as well. -/
  | unseen
  /-- The session's shell itself. -/
  | shell
  /-- A program, which runs with these words. -/
  | program (words : List String)
  /-- Nothing more: the session's shell ended by itself. -/
  | ended
  deriving DecidableEq, Repr

/-- What a save sees of the command that runs in its session. -/
structure Seen where
  /-- What stands in the foreground of the session's terminal. -/
  front : Front := .unseen
  /-- The command line its shell's marks say it runs (`Commands.running`), if any. -/
  told : Option Terminal.Mediation.Cmdline := none
  /-- The line the last save held, or, before any, the line this session's resume offers. -/
  last : Option String := none
  /-- Whether that line is one a resume has yet to type. -/
  due : Bool := false
  /-- The agent in the foreground, the ID of the conversation it is in and the words it runs with,
  when the save finds them. -/
  talk : Option (Agent × String × List String) := none

/-- Whether the words a program runs with are its whole command line and can be typed again: the
first is not empty and begins with no dash, which marks a login shell's; every character is
printable and none is U+FFFD, which stands for a byte that is no text; and, with the NUL after each,
they take fewer bytes than the 4096 that a reader of them reads. -/
@[expose]
def whole (ws : List String) : Bool :=
  ws.head?.any (fun w => w.toList.head?.any (· != '-')) &&
    ws.all (fun w => w.toList.all fun c => Input.printing c && c != '\uFFFD') &&
    decide ((ws.map fun w => w.utf8ByteSize + 1).sum < 4096)

/-- The programs that pass another shell's output on as it is, its marks with it, so that a line
those marks tell may be another host's or another user's. -/
@[expose]
def relays : List String := ["ssh", "docker", "podman", "kubectl", "sudo", "su", "linger"]

/-- Whether a line told while this stands in the foreground is told by the shell beyond it: a relay
runs there (`relays`), and the line does not begin with its name. -/
@[expose]
def beyond (front : Front) (line : String) : Bool :=
  match front with
  | .program (w :: _) =>
    (relays.map String.toList).contains (baseName w.toList) &&
      baseName (line.toList.takeWhile (· != ' ')) != baseName w.toList
  | _ => false

/-- The line the session's own shell told it runs: the one its marks tell, when it is all of it,
can be typed (`typeable`) and is not told by a shell beyond it (`beyond`). -/
@[expose]
def toldLine (s : Seen) : Option String :=
  (s.told.bind fun c => if c.whole then String.fromUTF8? ⟨c.bytes.toArray⟩ else none).filter
    fun line => typeable line && !beyond s.front line

/-- The words of the command that goes on with the conversation of the agent in the foreground
(`goesOn`), by the line its shell told and the words it runs with, when the save found one and they
can be typed (`whole`). -/
@[expose]
def goes (s : Seen) : Option (List String) :=
  (s.talk.map fun (a, id, ws) =>
        goesOn a id ws
          (((toldLine s).bind words).toList ++
            match s.front with
            | .program ws => [ws]
            | _ => [])).filter
    whole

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

/-- **What a save holds of the command that runs in its session**, `held`, of what the save sees
`s` and the session's terminal `v`, of the emulator `T`, so that a resume offers it: for an agent in
a conversation, a line that sh, bash, zsh and fish read (`words`) as the command that goes on with
that very conversation (`goes`); else the line the session's shell told, as the person typed it
(`toldLine`); else, with a program in the foreground, a line they read as the very words it runs
with, when they can be typed again (`whole`); with the shell there, the line a resume offered while
it is yet to be typed or stands at the prompt unrun (`stands`), and none once the command ended;
when the save cannot tell what is there, the line it knew last; and none once the shell ended by
itself. Every line it holds can be typed and then waits (`typeable`). -/
@[expose]
def Holds {V : Type} (T : Terminal.Ops V) (v : V) (s : Seen) (held : Option String) : Prop :=
  match s.front, goes s, toldLine s with
  | .ended, _, _ => held = none
  | _, some ws, _ => ∃ line, held = some line ∧ typeable line = true ∧ words line = some ws
  | _, none, some line => held = some line
  | .program ws, none, none =>
    if whole ws then ∃ line, held = some line ∧ typeable line = true ∧ words line = some ws
    else held = none
  | .shell, none, none =>
    held = (s.last.filter fun line => s.due || stands T v line).filter typeable
  | .unseen, none, none => held = s.last.filter typeable

/-! ## When a resume types it -/

/-- Whether an event is a connection giving the session's program something to read. -/
@[expose]
def gives : Event → Bool
  | .msg _ (.input _) | .msg _ (.keys _) => true
  | _ => false

/-- **When a resume types the line it offers**, `offer`, as a round of its session ends: what it
types then, and what it has yet to type. A round that gave the program what a connection sent
withdraws the offer, so that nobody's input follows a line they did not see; else it types the line
once a person who can type is attached, among the connections `roster`, and the program at the
terminal takes pastes (`takes`), as a shell does from its first prompt on; and until then it keeps
it. A line is typed once: what it types it no longer has to type. -/
@[expose]
def next (takes : Bool) (roster : List Peer) (evs : List Event) (offer : Option String) :
    Option String × Option String :=
  if evs.any gives then (none, none)
  else
    if takes && roster.any fun c => c.attached && c.mode == .writable then (offer, none)
    else (none, offer)

/-! ## linger's part -/

/-- What linger does with the command that runs in a session, over terminals of type `V`. -/
structure Offers (V : Type) where
  /-- The line a save of the session's checkpoint holds, of the session's terminal and what the
  save sees. -/
  holds : V → Seen → Option String
  /-- What the daemon types as a round ends, and what it has yet to type, of the session's terminal
  and connections after the round, the round's events and what it had yet to type. -/
  next : V → List Peer → List Event → Option String → Option String × Option String

/-- **A save holds the command that runs in its session** (`command_held`), of linger's part `O`
and the emulator `T`: at every terminal and whatever the save sees, the line `Holds` says. -/
@[expose, reducible]
def Held {V : Type} (T : Terminal.Ops V) (O : Offers V) : Prop :=
  ∀ (v : V) (s : Seen), Holds T v s (O.holds v s)

/-- **A resume offers the command once, to a person at a prompt** (`command_offered`), of linger's
part `O` and the emulator `T`: at every terminal, connections, events and line, what `next` says
under the modes the terminal holds. -/
@[expose, reducible]
def Offered {V : Type} (T : Terminal.Ops V) (O : Offers V) : Prop :=
  ∀ (v : V) (roster : List Peer) (evs : List Event) (offer : Option String),
    O.next v roster evs offer = next (T.getModes v).bracketedPaste roster evs offer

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

/-- A wrong part: `O`, whose saves go on holding a command that ended. -/
@[expose]
def clings {V : Type} (O : Offers V) : Offers V := { O with holds := fun _ s => s.last }

/-- A wrong part: `O`, whose saves join a program's words with blanks, quoting none, so that a shell
reads a word that holds a blank as two. -/
@[expose]
def unquoted {V : Type} (O : Offers V) : Offers V :=
  { O with
    holds := fun v s =>
      match s.front with
      | .program ws => some (String.ofList ([' '].intercalate (ws.map String.toList)))
      | _ => O.holds v s }

/-- A wrong part: `O`, whose saves hold an agent's command as it was typed, which begins another
conversation or goes on with whichever was its directory's last. -/
@[expose]
def forgetful {V : Type} (O : Offers V) : Offers V :=
  { O with holds := fun v s => O.holds v { s with talk := none } }

/-- A wrong part: `O`, which types the line whatever reads it, so that a program the shell's start
runs may read it. -/
@[expose]
def eager {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun _ _ _ offer => (offer, none) }

/-- A wrong part: `O`, which still has to type the line it typed, and so types it again. -/
@[expose]
def repeats {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun v roster evs offer => ((O.next v roster evs offer).1, offer) }

/-- A wrong part: `O`, which types the line though a connection gave the program something first. -/
@[expose]
def overtypes {V : Type} (O : Offers V) : Offers V :=
  { O with next := fun v roster _ offer => O.next v roster [] offer }

end Offers

end Linger.Session.Offer
