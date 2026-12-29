module

import Linger.Target.CoreCode.Name
public import Linger.Target.CoreSpec

public section

namespace Linger.Target.Remote

def isTarget (target : String) : Bool :=
  let parts := target.splitOn "@"
  let name := parts.headD ""
  !target.isEmpty && (Linger.Target.Name.exactName name).isSome && hostClean target &&
    (parts.tail.isEmpty || !(String.intercalate "@" parts.tail).isEmpty)

def serveArgv (transport : Transport) : List String := transport.command ++ ["linger", "serve"]

end Linger.Target.Remote

namespace Linger.Target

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

@[expose]
def check : String → Option String := impl.check

@[expose]
def accept : String → Option String := impl.accept

@[expose]
def fresh : String → Option String := impl.fresh

end Linger.Target.Name

namespace Linger.Target.Remote

@[expose]
def scrub : String → String := impl.scrub

@[expose]
def checkHosts : List String → Except String (List String) := impl.checkHosts

@[expose]
def targetValid : String → Bool := impl.targetValid

@[expose]
def targetArgs : List String → Option (String × List String) := impl.targetArgs

@[expose]
def argv : Transport → List String := impl.argv

@[expose]
def parseTarget : String → Option Target := impl.parseTarget

@[expose]
def config : List String → Except String (List (String × Transport)) := impl.config

@[expose]
def transportFor : List (String × Transport) → String → Transport := impl.transportFor

end Linger.Target.Remote
