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
fields are three functions here, two of `Linger/Target/CoreCode/Name.lean` and five of the spec's
(`Linger.Target.CoreSpec`), each under a name of its own, and the program calls each by its field's
name (`Name.check`, `Remote.argv`, `Remote.config`), which is that field. -/

namespace Linger.Target.Remote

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

/-- A transport's command, then `linger serve`: the `argv` of linger's targets
(`Linger.Target.impl`). -/
def serveArgv (transport : Transport) : List String := transport.command ++ ["linger", "serve"]

end Linger.Target.Remote

/-! ## linger's targets

The bundle the headlines state, and each of its fields under the name the program calls it by. -/

namespace Linger.Target

/-- linger's targets: how it checks a key (`Name.exactKey`), accepts a name (`Name.exactName`)
and a new session's (`Name.freshName`), reads a command's target (`Remote.operand`), runs a host's `serve`
(`Remote.serveArgv`), makes untrusted text clean (`Remote.dropControls`), checks a list of hosts
(`Remote.exactHosts`), tells a target (`Remote.isTarget`), reads the remotes file with that check
and that cleaning (`Remote.configOf`), gives a host the transport the file gives it
(`Remote.transportIn`) and splits a target it tells (`Remote.targetOf`). -/
def impl : Targets where
  check := Name.exactKey
  accept := Name.exactName
  fresh := Name.freshName
  targetArgs := Remote.operand
  argv := Remote.serveArgv
  scrub := Remote.dropControls
  checkHosts := Remote.exactHosts
  targetValid := Remote.isTarget
  config := Remote.configOf Remote.exactHosts Remote.dropControls
  transportFor := Remote.transportIn
  parseTarget := Remote.targetOf Remote.isTarget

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

/-- Accept a new session's name (`impl`'s `fresh`): clean text (`Usable`), so that no new name
starts with `-`. Validation must never select a different name. -/
@[expose]
def fresh : String → Option String := impl.fresh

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

/-- **A target split at its first `@`** (`impl`'s `parseTarget`): a target that `targetValid`
accepts, its name exact and its host verbatim, and none for any other word (`parseTarget_exact`). -/
@[expose]
def parseTarget : String → Option Target := impl.parseTarget

/-- **The remotes file's hosts**, in order, each with its transport (`impl`'s `config`). A host
listed twice or holding a control character refuses the whole file (`checkHosts`), and so does a
command word that holds a control character: each is a mistake with no valid meaning, named,
scrubbed, before any command runs. -/
@[expose]
def config : List String → Except String (List (String × Transport)) := impl.config

/-- The transport the remotes file gives a host, or ssh for a host it does not name (`impl`'s
`transportFor`). -/
@[expose]
def transportFor : List (String × Transport) → String → Transport := impl.transportFor

end Linger.Target.Remote
