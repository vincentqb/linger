module

import Linger.Target.CoreSpec

public section

/-! # Linger.Target.Name — session names as clean text, and the keys among them

A session name is clean text (`Usable`, in `Linger/Target/CoreSpec.lean`), which commands and
remote listings accept as it is (`exactName`), as they accept one an older linger gave, which may
hold bidirectional controls (`Kept`). A key, a name that is also its session's ID and so
becomes a socket path (`<dir>/<name>.sock`) and a checkpoint path, is in canonical form
(`Valid`, `exactKey`), so it cannot escape its directory. Validation never rewrites the requested
identity. The two are the `check` and `accept` of linger's targets, `Linger.Target.impl`
(`Linger/Target/CoreCode/Remote.lean`), which the program calls by those names.
-/

namespace Linger.Target.Name

/-- Total sanitizer: bad characters become `_`, a leading dot becomes
`_` (no hidden files, no `.`/`..`), overlong names truncate, the empty
name becomes `"_"`. Valid names pass through unchanged. -/
def sanitize (s : String) : String :=
  let mapped := s.toList.take maxLen |>.map (fun c => if okChar c then c else '_')
  String.ofList <|
    match mapped with
    | [] => ['_']
    | c :: rest => (if c == '.' then '_' else c) :: rest

/-- A key exactly as it is, a name `sanitize` leaves as it is, and none for any other word: the
`check` of linger's targets (`Linger.Target.impl`). -/
def exactKey (s : String) : Option String := if sanitize s == s then some s else none

/-- Whether `s` is a name a session can have (`Usable`). -/
def usable (s : String) : Bool :=
  s.toList.any (· != ' ') && decide (s.utf8ByteSize ≤ maxBytes) && s.toList.all textChar &&
    s.toList.head? != some '-'

/-- Whether `s` is a name an older linger may have given a session (`Kept`): clean text, which
may hold bidirectional controls. -/
def kept (s : String) : Bool :=
  s.toList.any (· != ' ') && decide (s.utf8ByteSize ≤ maxBytes) &&
    s.toList.all (fun c => textChar c || bidiControl c) &&
    s.toList.head? != some '-'

/-- A name exactly as it is when a command takes it, clean text as an older linger took it
(`kept`) or a key (`exactKey`), and none for any other word: the `accept` of linger's targets
(`Linger.Target.impl`). -/
def exactName (s : String) : Option String := if kept s || (exactKey s).isSome then some s else none

/-- A name exactly as it is when a new session can have it, clean text (`usable`), and none for
any other word, a key an older linger kept that starts with `-` included: the `fresh` of linger's
targets (`Linger.Target.impl`). -/
def freshName (s : String) : Option String := if usable s then some s else none

end Linger.Target.Name
