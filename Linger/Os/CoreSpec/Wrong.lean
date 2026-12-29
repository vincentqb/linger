module

public import Linger.Os.CoreSpec

public section

namespace Linger.Os

@[expose]
def Answer.lumped : Answer → UInt32
  | .done => 0
  | .notDone => 1
  | .usage => 2
  | .timedOut => 124
  | .failed => 125
  | .cannotRun => 126
  | .notFound => 127
  | .cancelled | .stopped _ | .saved _ => 130
  | .program status => status

@[expose]
def Env.colorByPresence (E : Env.Policy) : Env.Policy :=
  { E with withColor := fun terminal noColor _ => terminal && noColor.isNone }

@[expose]
def Env.alwaysEscapes (E : Env.Policy) : Env.Policy :=
  { E with escapes := fun terminal _ => terminal }

@[expose]
def Env.unsetDumb (E : Env.Policy) : Env.Policy :=
  { E with
    escapes := fun terminal term => terminal && term.any fun name => name != "" && name != "dumb"
    withColor := fun terminal noColor term =>
      terminal && (noColor == none || noColor == some "") &&
        term.any fun name => name != "" && name != "dumb" }

@[expose]
def Env.fixedShell (E : Env.Policy) : Env.Policy := { E with shellOf := fun _ => "sh" }

@[expose]
def Env.neverDetaches (E : Env.Policy) : Env.Policy := { E with detachEnabled := fun _ _ => false }

@[expose]
def Env.sharedRemotes (E : Env.Policy) : Env.Policy :=
  { E with remotesFile := fun _ => some "remotes" }

@[expose]
def Env.unsetHome (E : Env.Policy) : Env.Policy :=
  { E with homeDir := fun home _ => home.filter (· != "") }

@[expose]
def Env.relativeHome (E : Env.Policy) : Env.Policy :=
  { E with homeDir := fun home account => (home.filter (· != "")).or (account.filter Env.absolute) }

@[expose]
def Env.relativeAccount (E : Env.Policy) : Env.Policy :=
  { E with homeDir := fun home account => (home.filter Env.absolute).or (account.filter (· != "")) }

@[expose]
def Env.tempState (E : Env.Policy) : Env.Policy :=
  { E with
    stateDir := fun dir stateHome home host =>
      (E.stateDir dir stateHome home host).or (some (.chosen "/tmp/linger-state" host)) }

@[expose]
def Env.relativeStateHome (E : Env.Policy) : Env.Policy :=
  { E with
    stateDir := fun dir stateHome home host =>
      match dir, stateHome with
      | none, some base => some (.chosen (base ++ "/linger") host)
      | _, _ => E.stateDir dir stateHome home host }

@[expose]
def Env.goneResume (E : Env.Policy) : Env.Policy :=
  { E with resumeDir := fun _ saved _ => some saved }

@[expose]
def Env.lossyPath (E : Env.Policy) : Env.Policy :=
  { E with
    pathOf := fun
      | none => .unset
      | some bytes => .text (String.fromUTF8Lossy bytes.toByteArray) }

@[expose]
def Env.relativeXdg (E : Env.Policy) : Env.Policy := { E with xdgOf := E.pathOf }

@[expose]
def Env.sharedDirs (E : Env.Policy) : Env.Policy := { E with dirMode := 0o755 }

@[expose]
def Env.sharedFiles (E : Env.Policy) : Env.Policy := { E with fileMode := 0o644 }

@[expose]
def Env.followsAny (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | _, _, .link => .follow
      | uid, named, entry => E.dirUse uid named entry }

@[expose]
def Env.anyOwner (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, named, .directory _ mode => E.dirUse uid named (.directory uid mode)
      | uid, named, entry => E.dirUse uid named entry }

@[expose]
def Env.keepsBits (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, named, .directory owner mode =>
        if owner = uid then .use else E.dirUse uid named (.directory owner mode)
      | uid, named, entry => E.dirUse uid named entry }

@[expose]
def Env.closesNamed (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, true, .directory owner mode =>
        if owner = uid ∧ mode &&& 0o077 ≠ 0 then .close
        else E.dirUse uid true (.directory owner mode)
      | uid, named, entry => E.dirUse uid named entry }

@[expose]
def Env.usesUnusable (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, true, .directory owner mode =>
        if owner = uid ∧ mode &&& 0o077 = 0 then .use else E.dirUse uid true (.directory owner mode)
      | uid, named, entry => E.dirUse uid named entry }

end Linger.Os
