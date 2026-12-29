module

public import Linger.Target.CoreSpec

public section

namespace Linger.Target.Name

@[expose]
def keyed (s : String) : Option String :=
  if
      s.toList.length > 0 && s.toList.length ≤ maxLen && s.toList.all okChar &&
        s.toList.head? != some '.' then
    some s
  else none

end Linger.Target.Name

namespace Linger.Target.Remote

@[expose]
def cleanFirst (hosts : List String) : Except String (List String) :=
  match hosts.find? (!hostClean ·) with
  | some h => .error s!"remote host '{dropControls h}' contains a control character"
  | none =>
    match firstDupHost hosts with
    | some h => .error s!"remote host '{dropControls h}' listed more than once"
    | none => .ok hosts

@[expose]
def nameless (hosts : List String) : Except String (List String) :=
  match exactHosts hosts with
  | .error _ => .error "the remotes file lists a host twice or one with a control character"
  | .ok result => .ok result

end Linger.Target.Remote

namespace Linger.Target

@[expose]
def keysOnly (T : Targets) : Targets := { T with accept := Name.keyed }

@[expose]
def freshAccepts (T : Targets) : Targets := { T with fresh := T.accept }

@[expose]
def bidiFresh (T : Targets) : Targets :=
  { T with
    fresh := fun s =>
      if Name.Usable (String.ofList (s.toList.filter fun c => !Name.bidiControl c)) then some s
      else none }

@[expose]
def noSeparator (T : Targets) : Targets :=
  { T with
    targetArgs := fun args =>
      args.head?.bind fun name => if name.startsWith "-" then none else some (name, args.tail) }

@[expose]
def reversedRest (T : Targets) : Targets :=
  { T with targetArgs := fun args => (T.targetArgs args).map fun read => (read.1, read.2.reverse) }

@[expose]
def anyKey (T : Targets) : Targets := { T with check := fun s => some s }

@[expose]
def anyTarget (T : Targets) : Targets := { T with targetValid := fun _ => true }

@[expose]
def anyHosts (T : Targets) : Targets := { T with checkHosts := fun hosts => .ok hosts }

@[expose]
def oneWord (T : Targets) : Targets := { T with argv := fun t => t.command ++ ["linger serve"] }

@[expose]
def noRemotes (T : Targets) : Targets := { T with config := fun _ => .ok [] }

@[expose]
def anyFile (T : Targets) : Targets :=
  { T with config := fun lines => .ok (lines.filterMap Remote.configLine) }

@[expose]
def fileless (T : Targets) : Targets := { T with transportFor := fun _ host => Remote.ssh host }

@[expose]
def dashless (T : Targets) : Targets :=
  { T with
    transportFor := fun config host =>
      (config.lookup host).getD
        { Remote.ssh host with command := (Remote.ssh host).command.erase "--" } }

@[expose]
def withTerminal (T : Targets) : Targets :=
  { T with
    transportFor := fun config host =>
      (config.lookup host).getD
        { Remote.ssh host with command := (Remote.ssh host).command.erase "-T" } }

@[expose]
def cleanFirst (T : Targets) : Targets :=
  { T with
    checkHosts := Remote.cleanFirst
    config := Remote.configOf Remote.cleanFirst T.scrub }

@[expose]
def nameless (T : Targets) : Targets :=
  { T with
    checkHosts := Remote.nameless
    config := Remote.configOf Remote.nameless T.scrub }

@[expose]
def blank (T : Targets) : Targets :=
  { T with
    scrub := fun _ => ""
    config := Remote.configOf T.checkHosts fun _ => "" }

@[expose]
def localOnly (T : Targets) : Targets :=
  { T with
    parseTarget := fun target =>
      if T.targetValid target then some { name := target, host := none } else none }

@[expose]
def unchecked (T : Targets) : Targets := { T with parseTarget := Remote.targetOf fun _ => true }

end Linger.Target
