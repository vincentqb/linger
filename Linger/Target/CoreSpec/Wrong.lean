module

public import Linger.Target.CoreSpec

public section

/-! # The targets' wrong parts

The wrong targets the kills put in place of linger's, and the check of keys alone one of them
takes, over `Linger.Target.CoreSpec`. `Challenge.lean` imports this module for its kills. Bodies
are exposed: each definition here is its own specification. -/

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

namespace Linger.Target

/-- Targets that accept only keys, as linger did before names were clean text (`Name.keyed`), so
that a name with a space or a letter beyond ASCII is refused: `names_one_to_one` rejects them. -/
@[expose]
def keysOnly (T : Targets) : Targets := { T with accept := Name.keyed }

/-- Targets whose reader of a command's words takes no `--`, so that it refuses a name that follows
one, as a key an older linger kept that starts with `-` must: `names_one_to_one` rejects them. -/
@[expose]
def noSeparator (T : Targets) : Targets :=
  { T with
    targetArgs := fun args =>
      args.head?.bind fun name => if name.startsWith "-" then none else some (name, args.tail) }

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

end Linger.Target
