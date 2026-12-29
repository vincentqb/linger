module

public import Linger.Target.CoreSpec

public section

/-! # The targets' wrong parts

The wrong targets the kills put in place of linger's, and the check of keys alone and the checks of
a list of hosts some of them take, over `Linger.Target.CoreSpec`. `Challenge.lean` imports this
module for its kills. Bodies are exposed: each definition here is its own specification. -/

namespace Linger.Target.Name

/-- A wrong acceptance: the one before names were clean text, which takes only a key, so a name
with a space or a letter beyond ASCII is refused. The headline that a name round-trips through
every command is shown to reject it. -/
@[expose]
def keyed (s : String) : Option String :=
  if
      s.toList.length > 0 && s.toList.length ≤ maxLen && s.toList.all okChar &&
        s.toList.head? != some '.' then
    some s
  else none

end Linger.Target.Name

namespace Linger.Target.Remote

/-- A wrong check of a list of hosts: linger's (`exactHosts`), but a host that holds a control
character named before a host listed twice, so that a remotes file that has both is refused for
its later mistake. The headline that a remote call is exact is shown to reject targets that check
so. -/
@[expose]
def cleanFirst (hosts : List String) : Except String (List String) :=
  match hosts.find? (!hostClean ·) with
  | some h => .error s!"remote host '{dropControls h}' contains a control character"
  | none =>
    match firstDupHost hosts with
    | some h => .error s!"remote host '{dropControls h}' listed more than once"
    | none => .ok hosts

/-- A wrong check of a list of hosts: linger's (`exactHosts`), but a refusal that names no host. The
headline that a remote call is exact is shown to reject targets that check so. -/
@[expose]
def nameless (hosts : List String) : Except String (List String) :=
  match exactHosts hosts with
  | .error _ => .error "the remotes file lists a host twice or one with a control character"
  | .ok result => .ok result

end Linger.Target.Remote

namespace Linger.Target

/-- Targets that accept only keys, as linger did before names were clean text (`Name.keyed`), so
that a name with a space or a letter beyond ASCII is refused: `names_one_to_one` rejects them. -/
@[expose]
def keysOnly (T : Targets) : Targets := { T with accept := Name.keyed }

/-- Targets that give a new session any name a command takes (`accept`), as linger's `start` did,
so that `-x`, a key that starts with `-`, names a new session: `cli_orthogonal` rejects them. -/
@[expose]
def freshAccepts (T : Targets) : Targets := { T with fresh := T.accept }

/-- Targets that give a new session a name that is clean text but for the bidirectional controls it
holds, as linger did before it refused those, so that `a`, U+202E RIGHT-TO-LEFT OVERRIDE and `b`
names a new session whose name a terminal shows reversed after the override: `cli_orthogonal`
rejects them. -/
@[expose]
def bidiFresh (T : Targets) : Targets :=
  { T with
    fresh := fun s =>
      if Name.Usable (String.ofList (s.toList.filter fun c => !Name.bidiControl c)) then some s
      else none }

/-- Targets whose reader of a command's words takes no `--`, so that it refuses a name that follows
one, as a key that starts with `-` must: `names_one_to_one` rejects them. -/
@[expose]
def noSeparator (T : Targets) : Targets :=
  { T with
    targetArgs := fun args =>
      args.head?.bind fun name => if name.startsWith "-" then none else some (name, args.tail) }

/-- Targets whose reader of a command's words gives the words after its target in reverse order,
so that `a x y` runs `y x`: `names_one_to_one` rejects them. -/
@[expose]
def reversedRest (T : Targets) : Targets :=
  { T with targetArgs := fun args => (T.targetArgs args).map fun read => (read.1, read.2.reverse) }

/-- Targets whose check takes every word as a key, the empty one and `..` included:
`names_one_to_one` rejects them. -/
@[expose]
def anyKey (T : Targets) : Targets := { T with check := fun s => some s }

/-- Targets that take every word as a target, the empty one included: `names_one_to_one` rejects
them. -/
@[expose]
def anyTarget (T : Targets) : Targets := { T with targetValid := fun _ => true }

/-- Targets that take every list of hosts, one that repeats a host included: `names_one_to_one`
rejects them. -/
@[expose]
def anyHosts (T : Targets) : Targets := { T with checkHosts := fun hosts => .ok hosts }

/-- Targets whose transports run `serve` as the one word `linger serve`, as a command line that
quoted it would, so that a host looks for a program of that name: `one_request` rejects them. -/
@[expose]
def oneWord (T : Targets) : Targets := { T with argv := fun t => t.command ++ ["linger serve"] }

/-- Targets whose remotes file names no host, whatever its lines: `one_request` rejects them. -/
@[expose]
def noRemotes (T : Targets) : Targets := { T with config := fun _ => .ok [] }

/-- Targets whose remotes file refuses nothing, each line's host kept with its transport, a host
listed twice and a control character included: `one_request` rejects them. -/
@[expose]
def anyFile (T : Targets) : Targets :=
  { T with config := fun lines => .ok (lines.filterMap Remote.configLine) }

/-- Targets that reach every host with ssh, whatever command the remotes file gives it:
`one_request` rejects them. -/
@[expose]
def fileless (T : Targets) : Targets := { T with transportFor := fun _ host => Remote.ssh host }

/-- Targets whose ssh, the transport of a host the remotes file gives no command, has no `--`
before the host, so that a host that starts with `-` reaches ssh as an option: `one_request`
rejects them. -/
@[expose]
def dashless (T : Targets) : Targets :=
  { T with
    transportFor := fun config host =>
      (config.lookup host).getD
        { Remote.ssh host with command := (Remote.ssh host).command.erase "--" } }

/-- Targets whose ssh, the transport of a host the remotes file gives no command, has no `-T`, so
that ssh asks for a terminal at the far end: `one_request` rejects them. -/
@[expose]
def withTerminal (T : Targets) : Targets :=
  { T with
    transportFor := fun config host =>
      (config.lookup host).getD
        { Remote.ssh host with command := (Remote.ssh host).command.erase "-T" } }

/-- Targets that check a list of hosts as `Remote.cleanFirst` does, naming a host that holds a
control character before a host listed twice, and read the remotes file with that check:
`one_request` rejects them. -/
@[expose]
def cleanFirst (T : Targets) : Targets :=
  { T with
    checkHosts := Remote.cleanFirst
    config := Remote.configOf Remote.cleanFirst T.scrub }

/-- Targets whose refusal of a list of hosts names no host (`Remote.nameless`), and which read the
remotes file with that check: `one_request` rejects them. -/
@[expose]
def nameless (T : Targets) : Targets :=
  { T with
    checkHosts := Remote.nameless
    config := Remote.configOf Remote.nameless T.scrub }

/-- Targets that make untrusted text blank, every character of it dropped, the remotes file's
refusals included: `one_request` rejects them. -/
@[expose]
def blank (T : Targets) : Targets :=
  { T with
    scrub := fun _ => ""
    config := Remote.configOf T.checkHosts fun _ => "" }

/-- Targets that read every target as a local name, its host dropped: `names_one_to_one` rejects
them. -/
@[expose]
def localOnly (T : Targets) : Targets :=
  { T with
    parseTarget := fun target =>
      if T.targetValid target then some { name := target, host := none } else none }

/-- Targets that split every word as a target, the empty one included: `names_one_to_one` rejects
them. -/
@[expose]
def unchecked (T : Targets) : Targets := { T with parseTarget := Remote.targetOf fun _ => true }

end Linger.Target
