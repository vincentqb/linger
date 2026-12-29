module

import Linger.Target.CoreSpec

public section

namespace Linger.Target.Name

def sanitize (s : String) : String :=
  let mapped := s.toList.take maxLen |>.map (fun c => if okChar c then c else '_')
  String.ofList <|
    match mapped with
    | [] => ['_']
    | c :: rest => (if c == '.' then '_' else c) :: rest

def exactKey (s : String) : Option String := if sanitize s == s then some s else none

def usable (s : String) : Bool :=
  s.toList.any (· != ' ') && decide (s.utf8ByteSize ≤ maxBytes) && s.toList.all textChar &&
    s.toList.head? != some '-'

def exactName (s : String) : Option String :=
  if usable s || (exactKey s).isSome then some s else none

def freshName (s : String) : Option String := if usable s then some s else none

end Linger.Target.Name
