module

import Linger.Target.CoreCode.Name
public import Linger.Target.CoreSpec

public section

/-! # Linger.Target.Remote — other machines' targets, transports and the remotes file

A session verb on a `name@host` target, and the overview (`linger ls -r`), reach the host through
its transport (`transportFor`), which runs `linger serve` there (`argv`): every word linger runs is
the transport's command and those two, and what a command asks of the host it writes as JSON-RPC on
the command's standard input, never as a word, so no shell reads it. A target is split at its
first `@` (`parseTarget`), its name validated without rewriting and its host kept verbatim.

What linger reads and checks of names, targets and hosts is one bundle, linger's targets
(`Linger.Target.impl`), which `names_one_to_one`, `one_request` and `listing_exact` state: its
fields are five functions here and two of `Linger/Target/CoreCode/Name.lean`, each under a name of
its own, and the program calls each by its field's name (`Name.check`, `Remote.argv`), which is
that field. -/

namespace Linger.Target.Remote

/-- Untrusted text, its C0 and C1 controls and DEL dropped: the `scrub` of linger's targets
(`Linger.Target.impl`). -/
def dropControls (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160)))

/-- First host that appears more than once (for the error message). -/
def firstDupHost : List String → Option String
  | [] => none
  | h :: t => if t.contains h then some h else firstDupHost t

/-- A list of hosts exactly as it is, or the first mistake in it, a host listed twice before a
host that holds a control character, named with its controls dropped: the `checkHosts` of linger's
targets (`Linger.Target.impl`). -/
def exactHosts (hosts : List String) : Except String (List String) :=
  match firstDupHost hosts with
  | some h => .error s!"remote host '{dropControls h}' listed more than once"
  | none =>
    match hosts.find? (!hostClean ·) with
    | some h => .error s!"remote host '{dropControls h}' contains a control character"
    | none => .ok hosts

/-- Whether a word is a target by the one target grammar: its part before its first `@` a name a
command takes (`Name.exactName`), the word clean as a host is, and its part after that `@`, when it
has one, not empty: the `targetValid` of linger's targets (`Linger.Target.impl`). -/
def isTarget (target : String) : Bool :=
  let parts := target.splitOn "@"
  let name := parts.headD ""
  !target.isEmpty && (Linger.Target.Name.exactName name).isSome && hostClean target &&
    (parts.tail.isEmpty || !(String.intercalate "@" parts.tail).isEmpty)

/-- A command's target among its words after its options, after `--` when it starts with `-`, and
the words after it: the `targetArgs` of linger's targets (`Linger.Target.impl`). -/
def operand (args : List String) : Option (String × List String) :=
  match args with
  | "--" :: name :: rest => some (name, rest)
  | name :: rest => if name.startsWith "-" then none else some (name, rest)
  | [] => none

/-! ## Transports

A transport is a command that runs linger elsewhere (`Transport.Delivers`): linger runs its words,
then `linger serve`, and nothing else. -/

/-- The transport of a host the remotes file gives no command: ssh, with `-T`, since no command
wants a terminal at the far end, and `--` before the host, so that no host is read as an
option. -/
def ssh (host : String) : Transport := { command := ["ssh", "-T", "--", host] }

/-- A transport's command, then `linger serve`: the `argv` of linger's targets
(`Linger.Target.impl`). -/
def serveArgv (transport : Transport) : List String := transport.command ++ ["linger", "serve"]

end Linger.Target.Remote

/-! ## linger's targets

The bundle the headlines state, and each of its fields under the name the program calls it by. -/

namespace Linger.Target

/-- linger's targets: how it checks a key (`Name.exactKey`) and accepts a name
(`Name.exactName`), reads a command's target (`Remote.operand`), runs a host's `serve`
(`Remote.serveArgv`), makes untrusted text clean (`Remote.dropControls`), checks a list of hosts
(`Remote.exactHosts`) and tells a target (`Remote.isTarget`). -/
def impl : Targets where
  check := Name.exactKey
  accept := Name.exactName
  targetArgs := Remote.operand
  argv := Remote.serveArgv
  scrub := Remote.dropControls
  checkHosts := Remote.exactHosts
  targetValid := Remote.isTarget

end Linger.Target

namespace Linger.Target.Name

/-- Accept an exact key, a name that can be its session's own ID (`impl`'s `check`). Validation
must never select a different name. -/
@[expose]
def check : String → Option String := impl.check

/-- Accept an exact session name (`impl`'s `accept`): clean text (`Usable`), or a key an older
linger kept (`Accepted`). Validation must never select a different name. -/
@[expose]
def accept : String → Option String := impl.accept

end Linger.Target.Name

namespace Linger.Target.Remote

/-- Drop C0 and C1 controls and DEL from untrusted text (`impl`'s `scrub`): `ls -r --porcelain`
prints a remote `cmd` verbatim, and `Client.replyText` prints a daemon's reason. -/
@[expose]
def scrub : String → String := impl.scrub

/-- Validate the `-r` host list (`impl`'s `checkHosts`). Two rejections, both **loud**, because
each is a configuration mistake with no valid meaning: a repeated host would double-query and
show duplicate rows, and a host with a control byte in it goes into a transport's argv, so
scrubbing it would connect somewhere the user did not name. Reject rather than
silently dedup or rewrite. The overview runs this *before* any connection is
attempted, so a bad list refuses immediately and names the offender. Pure; the `IO`
caller turns `.error` into `IO.userError`.

The message reports the offending host **scrubbed**: it is printed to a terminal,
and echoing the raw bytes back is how a hostile remotes file would inject an escape
sequence through the error path rather than the listing (`terminalListing` covers the
listing; this covers here). -/
@[expose]
def checkHosts : List String → Except String (List String) := impl.checkHosts

/-- One target grammar for command arguments, listed targets and selector creation (`impl`'s
`targetValid`). The host is preserved verbatim, including a possible `user@host` suffix. -/
@[expose]
def targetValid : String → Bool := impl.targetValid

/-- A positional target after optional flags (`impl`'s `targetArgs`). `--` preserves option-like
names; everything after the target belongs to the command, without reinterpretation. -/
@[expose]
def targetArgs : List String → Option (String × List String) := impl.targetArgs

/-- **The argv that runs a host's `serve`**: its transport's command, then `linger serve`
(`impl`'s `argv`). -/
@[expose]
def argv : Transport → List String := impl.argv

/-- Exact local name and optional host. -/
structure Target where
  /-- The session name: everything before the first `@`. -/
  name : String
  /-- Everything after the first `@`, verbatim, or `none` without one. -/
  host : Option String
  deriving BEq, Repr

/-- Split a target that `targetValid` accepts at its first `@`, and refuse any other
(`parseTarget_exact`). -/
def parseTarget (target : String) : Option Target :=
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
def lineWords (line : String) : List String :=
  (line.splitToList Char.isWhitespace).filter (!·.isEmpty)

/-- The transport the words after a host name: ssh when there are none, else those words, every
one of them, as the command that runs linger there. -/
def transportOf (host : String) (rest : List String) : Transport :=
  if rest.isEmpty then ssh host else { command := rest }

/-- What one line of the remotes file says: nothing for an empty line or a comment, else its host
and the transport that reaches it. -/
def configLine (line : String) : Option (String × Transport) :=
  match lineWords line with
  | [] => none
  | host :: rest => if host.startsWith "#" then none else some (host, transportOf host rest)

/-- The remotes file's hosts, in order, each with its transport. A host listed twice or holding a
control character refuses the whole file (`checkHosts`), and so does a command word that holds a
control character: each is a mistake with no valid meaning, named, scrubbed, before any command
runs. -/
def config (lines : List String) : Except String (List (String × Transport)) := do
  let entries := lines.filterMap configLine
  let _ ← checkHosts (entries.map (·.1))
  match entries.find? (fun entry => !entry.2.command.all hostClean) with
  | some (host, _) =>
    .error s!"remote host '{scrub host}': a word of its command holds a control character"
  | none =>
    .ok entries

/-- The transport the remotes file gives `host`, or ssh for a host it does not name. -/
def transportFor (config : List (String × Transport)) (host : String) : Transport :=
  (config.lookup host).getD (ssh host)

end Linger.Target.Remote
