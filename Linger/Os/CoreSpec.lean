module

public section

namespace Linger.Os

inductive Answer where
  | done
  | notDone
  | usage
  | timedOut
  | failed
  | cannotRun
  | notFound
  | cancelled
  | stopped (signal : UInt8)
  | saved (signal : UInt8)
  | program (status : UInt32)
  deriving Repr, DecidableEq

@[expose]
def Answer.Own : Answer → Prop
  | .stopped _ | .saved _ | .program _ => False
  | _ => True

-- \cite{timeout, fzf}
@[expose]
def Answer.standard : Answer → UInt32
  | .done => 0
  | .notDone => 1
  | .usage => 2
  | .timedOut => 124
  | .failed => 125
  | .cannotRun => 126
  | .notFound => 127
  | .cancelled => 130
  | .stopped signal => 128 + signal.toUInt32
  | .saved signal => 128 + signal.toUInt32
  | .program status => status

@[expose]
def Answer.listed : List Answer :=
  [.done, .notDone, .usage, .timedOut, .failed, .cannotRun, .notFound, .cancelled]

@[expose]
def Answer.meaning : Answer → String
  | .done => "done"
  | .notDone => "refused or failed"
  | .usage => "usage"
  | .timedOut => "timed out"
  | .failed => "linger failed"
  | .cannotRun => "cannot run"
  | .notFound => "not found"
  | .cancelled => "cancelled"
  | .stopped _ => "stopped by its signal"
  | .saved _ => "saved by its daemon's signal"
  | .program _ => "the program's own"

@[expose]
def Answer.ofCode (status : UInt32) : Answer :=
  (listed.find? (·.standard == status)).getD (.program status)

@[expose]
def Env.shellPolicy (shell : Option String) : String := (shell.filter (· != "")).getD "sh"

@[expose]
def Env.detachPolicy (readOnly : Bool) (flag : Option String) : Bool := readOnly || flag.isNone

@[expose]
def Env.absolute (path : String) : Bool := path.toUTF8.data.toList.head? == some 47

@[expose]
def Env.homeOf (home account : Option String) : Option String :=
  (home.filter Env.absolute).or (account.filter Env.absolute)

@[expose]
def Env.remotesOf (home : Option String) : Option String :=
  (home.filter (· != "")).map (· ++ "/.config/linger/remotes")

@[expose]
def Env.resumeOf (home : Option String) (saved : String) (savedIsDir : Bool) : Option String :=
  if savedIsDir then some saved else home.filter (· != "")

inductive Env.StateDir where
  | named (dir : String)
  | chosen (base host : String)
  deriving Repr, DecidableEq

-- \cite{xdg-basedir}
@[expose]
def Env.stateOf (dir stateHome home : Option String) (host : String) : Option Env.StateDir :=
  match dir, stateHome.filter Env.absolute, home with
  | some dir, _, _ => some (.named dir)
  | none, some stateHome, _ => some (.chosen (stateHome ++ "/linger") host)
  | none, none, some home => some (.chosen (home ++ "/.local/state/linger") host)
  | none, none, none => none

@[expose]
def Env.escapesOf (terminal : Bool) (term : Option String) : Bool := terminal && term != some "dumb"

-- \cite{no-color}
@[expose]
def Env.colorOf (terminal : Bool) (noColor term : Option String) : Bool :=
  escapesOf terminal term && (noColor == none || noColor == some "")

inductive Env.PathRead where
  | unset
  | text (value : String)
  | unreadable
  deriving Repr, DecidableEq

@[expose]
def Env.pathPolicy : Option (List UInt8) → Env.PathRead
  | none => .unset
  | some bytes =>
    match String.fromUTF8? bytes.toByteArray with
    | some text => .text text
    | none => .unreadable

-- \cite{xdg-basedir}
@[expose]
def Env.xdgPolicy (value : Option (List UInt8)) : Env.PathRead :=
  if value.any (·.head? == some 47) then pathPolicy value else .unset

inductive Env.Entry where
  | missing
  | link
  | other
  | directory (owner mode : UInt32)
  deriving Repr, DecidableEq

inductive Env.Refusal where
  | link
  | notDirectory
  | owner (uid : UInt32)
  | opened (mode : UInt32)
  | unusable (mode : UInt32)
  deriving Repr, DecidableEq

@[expose]
def Env.octal (mode : UInt32) : String := String.ofList (Nat.toDigits 8 mode.toNat)

@[expose]
def Env.ownerLacks (mode : UInt32) : List String :=
  [(0o400, "read"), (0o200, "write in"), (0o100, "enter")].filterMap fun (bit, what) =>
    if mode &&& bit == 0 then some what else none

@[expose]
def Env.Refusal.words : Env.Refusal → String
  | .link => "a link"
  | .notDirectory => "not a directory"
  | .owner uid => s!"owned by uid {uid}"
  | .opened mode => s!"open to others (mode {Env.octal mode})"
  | .unusable mode =>
    match Env.ownerLacks mode with
    | [one] => s!"its owner may not {one} it (mode {Env.octal mode})"
    | [one, two] => s!"its owner may not {one} or {two} it (mode {Env.octal mode})"
    | _ => s!"its owner may not read, write in or enter it (mode {Env.octal mode})"

inductive Env.DirUse where
  | use
  | make
  | close
  | follow
  | refuse (why : Env.Refusal)
  deriving Repr, DecidableEq

@[expose]
def Env.dirPolicy (mode uid : UInt32) (named : Bool) : Env.Entry → Env.DirUse
  | .missing => .make
  | .link => if named then .follow else .refuse .link
  | .other => .refuse .notDirectory
  | .directory owner bits =>
    if owner != uid then .refuse (.owner owner)
    else
      if named then
        if bits &&& 0o077 != 0 then .refuse (.opened bits)
        else if bits &&& 0o700 != 0o700 then .refuse (.unusable bits) else .use
      else if bits != mode then .close else .use

structure Env.Policy where
  shellOf : Option String → String
  homeDir : Option String → Option String → Option String
  remotesFile : Option String → Option String
  detachEnabled : Bool → Option String → Bool
  resumeDir : Option String → String → Bool → Option String
  stateDir : Option String → Option String → Option String → String → Option Env.StateDir
  pathOf : Option (List UInt8) → Env.PathRead
  xdgOf : Option (List UInt8) → Env.PathRead
  escapes : Bool → Option String → Bool
  withColor : Bool → Option String → Option String → Bool
  dirMode : UInt32
  fileMode : UInt32
  dirUse : UInt32 → Bool → Env.Entry → Env.DirUse

end Linger.Os
