module

public section

/-! # What session names and remote commands are judged by

A session's name is clean text (`Usable`): it is not empty or all spaces, holds no control
character, no bidirectional control (`bidiControl`), which would reorder what a terminal shows
after it, and no `@`, which marks a host, does not start with `-`, which reads as an option, and
takes at most `maxBytes` bytes. Spaces and any other printable Unicode are names' too, since a
session's files are keyed by its ID, never by its name. A key, a name that can be its session's own
ID as every name an older linger kept was, is nonempty, at most `maxLen` characters, made only of
`okChar`s, and does not begin with a dot (`Valid`), so it cannot name a path outside the socket
directory. A command takes a key, and clean text as linger 502 and older took it, which may hold
bidirectional controls (`Kept`, `Accepted`), so every name an older linger kept stays reachable, on
a host running one too, and the load that renames such a session (`Session.Names.migrate`) reads
its entry; a new name, which `start`, an attach that creates a session and `rename` give, is clean
text, so no new name starts with `-` or holds a bidirectional control.

A remote command runs through a transport, a command that runs linger elsewhere: ssh, or a
command such as `docker exec`. Every remote command runs `linger serve` there, through the host's
`Transport`, and speaks JSON-RPC to it on the command's standard input and output, so no word of
the command reaches a shell: the world claim `Transport.Delivers` (`Linger.Target.WorldSpec`) says
that a transport carries the bytes either way exactly, or runs nothing. The remotes file gives each
host it names a transport, ssh for a host it gives no command (`configOf`, `transportIn`, `ssh`),
and a target splits at its first `@` (`targetOf`). What linger reads and checks of names, targets
and hosts is one bundle (`Targets`), which `names_one_to_one`, `one_request` and `listing_exact`
state; the wrong bundles the kills put in place of linger's are in `Linger.Target.CoreSpec.Wrong`.
Bodies are exposed: each definition here is its own specification. -/

namespace Linger.Target.Name

/-- Characters a name may contain: ASCII alphanumerics plus `-_.+`.
`@` is deliberately excluded — it is reserved as the `name@host`
remote-target delimiter, so a name never collides with that syntax. -/
@[expose] def okChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '+'

/-- The longest valid name, in characters. -/
@[expose] def maxLen : Nat := 80

/-- A valid session name, over the character list so proofs stay in list-land. -/
@[expose] def Valid (s : String) : Prop :=
  s.toList.length > 0 ∧
    s.toList.length ≤ maxLen ∧ (∀ c ∈ s.toList, okChar c) ∧ s.toList.head? ≠ some '.'

/-- **The twelve bidirectional controls**, the characters Unicode's `Bidi_Control` property holds
(PropList.txt): U+061C ARABIC LETTER MARK, U+200E LEFT-TO-RIGHT MARK and U+200F RIGHT-TO-LEFT
MARK, the embeddings, the pop and the overrides U+202A to U+202E, and the isolates U+2066 to
U+2069. A terminal that applies the bidirectional algorithm (UAX #9) reorders the text after one, so
that what it shows is not what was written: no new name holds one, and linger draws none. -/
@[expose] def bidiControl (c : Char) : Bool :=
  c.toNat == 0x061C || c.toNat == 0x200E || c.toNat == 0x200F ||
    (0x202A ≤ c.toNat && c.toNat ≤ 0x202E) || (0x2066 ≤ c.toNat && c.toNat ≤ 0x2069)

/-- A character a name may hold: any but a control character, C0, DEL or C1, a bidirectional
control (`bidiControl`), and `@`, which marks a host. -/
@[expose] def textChar (c : Char) : Bool :=
  !(c.toNat < 0x20 || c.toNat == 0x7F || (0x80 ≤ c.toNat && c.toNat < 0xA0)) && !bidiControl c &&
    c != '@'

/-- A name as a title shows it: each character a name may not hold, but `@`, as `_`. -/
@[expose] def shown (s : String) : String :=
  String.ofList (s.toList.map fun c => if textChar c || c == '@' then c else '_')

/-- The most bytes a name takes in UTF-8, so that its entry in the names directory, which spells a
name that is no key in hexadecimal, stays within a file name's 255 bytes. -/
@[expose] def maxBytes : Nat := 120

/-- A name a session can have: not empty or all spaces, at most `maxBytes` bytes, made of
`textChar`s, and not starting with `-`. -/
@[expose] def Usable (s : String) : Prop :=
  s.toList.any (· != ' ') = true ∧
    s.toUTF8.size ≤ maxBytes ∧ (∀ c ∈ s.toList, textChar c = true) ∧ s.toList.head? ≠ some '-'

/-- A name an older linger may have given a session: clean text as linger 502 and older took it,
which is `Usable` but that it may hold bidirectional controls (`bidiControl`). A command takes it,
so that a session such a linger named stays reachable, on a host that still runs one too, until a
load renames it (`Session.Names.migrate`). -/
@[expose] def Kept (s : String) : Prop :=
  s.toList.any (· != ' ') = true ∧
    s.toUTF8.size ≤ maxBytes ∧ (∀ c ∈ s.toList, (textChar c || bidiControl c) = true) ∧
      s.toList.head? ≠ some '-'

/-- A name a command takes: clean text as an older linger took it (`Kept`), or a key an older
linger kept (`Valid`), which may start with `-` and so follows `--`, so that every session an older
linger named stays reachable by its name. A new name is clean text (`Usable`). -/
@[expose] def Accepted (s : String) : Prop := Kept s ∨ Valid s

/-- Whether a name is clean text (`Usable`) is decided by its characters and its size. -/
instance Usable.decidable (s : String) : Decidable (Usable s) :=
  inferInstanceAs
    (Decidable
      (s.toList.any (· != ' ') = true ∧
        s.toUTF8.size ≤ maxBytes ∧ (∀ c ∈ s.toList, textChar c = true) ∧ s.toList.head? ≠ some '-'))

/-- Whether a name is clean text as an older linger took it (`Kept`) is decided by its characters
and its size. -/
instance Kept.decidable (s : String) : Decidable (Kept s) :=
  inferInstanceAs
    (Decidable
      (s.toList.any (· != ' ') = true ∧
        s.toUTF8.size ≤ maxBytes ∧ (∀ c ∈ s.toList, (textChar c || bidiControl c) = true) ∧
          s.toList.head? ≠ some '-'))

/-- Whether a name is a key (`Valid`) is decided by its characters and its length. -/
instance Valid.decidable (s : String) : Decidable (Valid s) :=
  inferInstanceAs
    (Decidable
      (s.toList.length > 0 ∧
        s.toList.length ≤ maxLen ∧ (∀ c ∈ s.toList, okChar c) ∧ s.toList.head? ≠ some '.'))

/-- Whether a command takes a name (`Accepted`) is decided as older clean text and as a key are. -/
instance Accepted.decidable (s : String) : Decidable (Accepted s) :=
  inferInstanceAs (Decidable (Kept s ∨ Valid s))

/-- A name as a command takes it: itself when a command takes it (`Accepted`), and none
otherwise. -/
@[expose] def accepting (s : String) : Option String := if Accepted s then some s else none

/-- The name an empty query offers to create in the chooser. -/
@[expose] def defaultName : String := "main"

end Linger.Target.Name

namespace Linger.Target.Remote

/-- A host fit to hand to a transport's argv: no C0 or C1 control character and no DEL. Not
`Name.sanitize`, which would be wrong twice over: `@` is not an `okChar`, so it would destroy a
legitimate `user@host` target, and silently rewriting a host means connecting somewhere the user
did not ask for. -/
@[expose] def hostClean (h : String) : Bool :=
  h.toList.all (fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160))

/-- The one target grammar, of command arguments, listed targets and a selector's creation, over
how a name is accepted (`accept`): a target is a word, clean as a host is, whose part before its
first `@` is an accepted name, and whose part after it, when it has one, is not empty. -/
@[expose] def validOf (accept : String → Option String) (target : String) : Bool :=
  !target.isEmpty && (accept ((target.splitOn "@").headD "")).isSome && hostClean target &&
    ((target.splitOn "@").tail.isEmpty ||
      !(String.intercalate "@" (target.splitOn "@").tail).isEmpty)

/-- A command's target among its words after its options, and the words after it: the word after
`--` when they begin with it, so that a name that starts with `-` stays a name, and otherwise the
first word, unless it starts with `-`, and none when there is no word; the `targetArgs` of linger's
targets (`Linger.Target.impl`). -/
@[expose] def operand (args : List String) : Option (String × List String) :=
  match args with
  | "--" :: name :: rest => some (name, rest)
  | name :: rest => if name.startsWith "-" then none else some (name, rest)
  | [] => none

/-- How linger reaches a host: the command that runs linger there, as the words a command line
holds before `linger`, and what it does is the transport's. -/
structure Transport where
  /-- The command that runs linger there. -/
  command : List String
  deriving DecidableEq, Repr, Inhabited

/-- Untrusted text, its C0 and C1 controls and DEL dropped: the `scrub` of linger's targets
(`Linger.Target.impl`). -/
@[expose] def dropControls (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160)))

/-- First host that appears more than once (for the error message). -/
@[expose] def firstDupHost : List String → Option String
  | [] => none
  | h :: t => if t.contains h then some h else firstDupHost t

/-- A list of hosts exactly as it is, or the first mistake in it, a host listed twice before a
host that holds a control character, named with its controls dropped: the `checkHosts` of linger's
targets (`Linger.Target.impl`). -/
@[expose] def exactHosts (hosts : List String) : Except String (List String) :=
  match firstDupHost hosts with
  | some h => .error s!"remote host '{dropControls h}' listed more than once"
  | none =>
    match hosts.find? (!hostClean ·) with
    | some h => .error s!"remote host '{dropControls h}' contains a control character"
    | none => .ok hosts

/-- The transport of a host the remotes file gives no command: ssh, with `-T`, since no command
wants a terminal at the far end, and `--` before the host, so that no host is read as an
option. -/
@[expose] def ssh (host : String) : Transport := { command := ["ssh", "-T", "--", host] }

/-- Exact local name and optional host. -/
structure Target where
  /-- The session name: everything before the first `@`. -/
  name : String
  /-- Everything after the first `@`, verbatim, or `none` without one. -/
  host : Option String
  deriving BEq, Repr

/-- Split a target that `targetValid` accepts at its first `@`, and refuse any other
(`parseTarget_exact`). -/
@[expose] def targetOf (targetValid : String → Bool) (target : String) : Option Target :=
  if targetValid target then
    let parts := target.splitOn "@"
    some
      { name := parts.headD ""
        host := if parts.tail.isEmpty then none else some (String.intercalate "@" parts.tail) }
  else none

/-! ## The remotes file

`$HOME/.config/linger/remotes` (`Env.remotesFile`) names the hosts `ls -r` lists and how linger
reaches each one, one host to a line. A line's words are its runs of characters between blanks,
none quoted, escaped or expanded, since what they mean is the transport's: the host, then the
command that runs linger there, as a command line would hold it before `linger`. A line that is
only a host reaches it with ssh (`ssh`), as such a line always did. An empty line, or one whose
first word starts with `#`, names nothing. -/

/-- A line's words: its runs of characters between blanks, which are ASCII whitespace. -/
@[expose] def lineWords (line : String) : List String :=
  (line.splitToList Char.isWhitespace).filter (!·.isEmpty)

/-- The transport the words after a host name: ssh when there are none, else those words, every
one of them, as the command that runs linger there. -/
@[expose] def transportOf (host : String) (rest : List String) : Transport :=
  if rest.isEmpty then ssh host else { command := rest }

/-- What one line of the remotes file says: nothing for an empty line or a comment, else its host
and the transport that reaches it. -/
@[expose] def configLine (line : String) : Option (String × Transport) :=
  match lineWords line with
  | [] => none
  | host :: rest => if host.startsWith "#" then none else some (host, transportOf host rest)

/-- The remotes file's hosts, in order, each with its transport. A host listed twice or holding a
control character refuses the whole file (`checkHosts`), and so does a command word that holds a
control character: each is a mistake with no valid meaning, named, scrubbed, before any command
runs. -/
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

/-- The transport the remotes file gives `host`, or ssh for a host it does not name. -/
@[expose] def transportIn (config : List (String × Transport)) (host : String) : Transport :=
  (config.lookup host).getD (ssh host)

end Linger.Target.Remote

namespace Linger.Target

/-- How linger reads and checks what names a session, a target and a host: which names are keys
and which a command takes, a command's target among its words, the words that run a host's
`serve`, untrusted text made clean, a list of hosts checked, which words are targets, what the
remotes file says, the transport it gives a host and how a target splits. `names_one_to_one` and
`one_request` state each field. -/
structure Targets where
  /-- A name as a key, a name that can be its session's own ID, exactly when it is one. -/
  check : String → Option String
  /-- A name as a command takes it, exactly when it takes it. -/
  accept : String → Option String
  /-- A name as a new session takes it, exactly when a session can have it. -/
  fresh : String → Option String
  /-- A command's target, read from its words after its options, and the words after it. -/
  targetArgs : List String → Option (String × List String)
  /-- The words that run a host's `serve` through its transport. -/
  argv : Remote.Transport → List String
  /-- Untrusted text, its control characters dropped. -/
  scrub : String → String
  /-- A list of hosts, as it is when no host repeats and each is clean, or why it is refused. -/
  checkHosts : List String → Except String (List String)
  /-- Whether a word is a target. -/
  targetValid : String → Bool
  /-- The remotes file's hosts, in order, each with its transport, of its lines, or why the file
  is refused. -/
  config : List String → Except String (List (String × Remote.Transport))
  /-- The transport that reaches a host, of the remotes file's hosts and transports. -/
  transportFor : List (String × Remote.Transport) → String → Remote.Transport
  /-- A target split at its first `@`, exactly when it is one. -/
  parseTarget : String → Option Remote.Target

end Linger.Target
