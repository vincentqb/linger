module

public import Linger.Os.CoreSpec

public section

namespace Linger.Os

def env : Env.Policy where
  shellOf
    | some shell => if shell.isEmpty then "sh" else shell
    | none => "sh"
  homeDir home account :=
    match home.filter Env.absolute with
    | some dir => some dir
    | none => account.filter Env.absolute
  remotesFile
    | some dir => if dir.isEmpty then none else some (dir ++ "/.config/linger/remotes")
    | none => none
  detachEnabled readOnly flag := readOnly || flag.isNone
  resumeDir home saved savedIsDir :=
    if savedIsDir then some saved
    else
      match home with
      | some dir => if dir.isEmpty then none else some dir
      | none => none
  stateDir dir stateHome home host :=
    match dir with
    | some named => some (.named named)
    | none =>
      match stateHome.filter Env.absolute with
      | some base => some (.chosen (base ++ "/linger") host)
      | none => home.map fun home => .chosen (home ++ "/.local/state/linger") host
  pathOf
    | some bytes =>
      match String.fromUTF8? bytes.toByteArray with
      | some text => .text text
      | none => .unreadable
    | none => .unset
  xdgOf
    | some bytes =>
      if bytes.head? == some 47 then
        match String.fromUTF8? bytes.toByteArray with
        | some text => .text text
        | none => .unreadable
      else .unset
    | none => .unset
  escapes terminal term := terminal && term.getD "" != "dumb"
  withColor terminal noColor term := terminal && term.getD "" != "dumb" && (noColor.getD "").isEmpty
  dirMode := 0o700
  fileMode := 0o600
  dirUse uid named
    | .directory owner mode =>
      if owner != uid then .refuse (.owner owner)
      else
        if !named then (if mode == 0o700 then .use else .close)
        else
          if mode &&& 0o077 != 0 then .refuse (.opened mode)
          else if mode &&& 0o700 == 0o700 then .use else .refuse (.unusable mode)
    | .link => if named then .follow else .refuse .link
    | .missing => .make
    | .other => .refuse .notDirectory

namespace Env

def shellOf : Option String → String := env.shellOf

def homeDir : Option String → Option String → Option String := env.homeDir

def remotesFile : Option String → Option String := env.remotesFile

def detachEnabled : Bool → Option String → Bool := env.detachEnabled

def resumeDir : Option String → String → Bool → Option String := env.resumeDir

def stateDir : Option String → Option String → Option String → String → Option Env.StateDir :=
  env.stateDir

def stateRefusal : String :=
  "no directory for linger's state: HOME and XDG_STATE_HOME are not absolute paths, the account \
    has no absolute home and LINGER_DIR is unset; set HOME, XDG_STATE_HOME or LINGER_DIR"

def pathOf : Option (List UInt8) → Env.PathRead := env.pathOf

def xdgOf : Option (List UInt8) → Env.PathRead := env.xdgOf

def unreadableWhy (name : String) : String :=
  s!"{name} is not UTF-8, so it names no path linger can open"

def PathRead.value (name : String) : Env.PathRead → Except String (Option String)
  | .unset => .ok none
  | .text value => .ok (some value)
  | .unreadable => .error (unreadableWhy name)

def resumeIn (name : String) (home : Option String) (dir : String) (present : Bool) :
    Except String String :=
  match resumeDir home dir present with
  | some run => .ok run
  | none =>
    .error
      s!"session '{name}' cannot resume: its directory {dir} is gone, and there is no home: \
        HOME is not an absolute path and the account has no absolute home"

def escapes : Bool → Option String → Bool := env.escapes

def withColor : Bool → Option String → Option String → Bool := env.withColor

def inSession (value : Option String) : Option String := value.filter (!·.isEmpty)

def dirMode : UInt32 := env.dirMode

def fileMode : UInt32 := env.fileMode

def dirUse : UInt32 → Bool → Env.Entry → Env.DirUse := env.dirUse

end Env

end Linger.Os
