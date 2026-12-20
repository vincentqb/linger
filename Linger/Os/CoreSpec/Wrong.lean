module

public import Linger.Os.CoreSpec

public section

/-! # The exit statuses' and the environment's wrong parts

The codes linger gave before a status said which signal it stood for, and the wrong environment
policies, which the kills put in place of linger's, over `Linger.Os.CoreSpec`. `Challenge.lean`
imports this module for its kills. Bodies are exposed: each definition here is its own
specification. -/

namespace Linger.Os

/-- The codes linger gave before a status said which signal it stood for: every signal that
stopped a command, or a session's daemon, gave 130, the status of SIGINT, which a cancelled
chooser also gives. -/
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

/-- A policy that colors by NO_COLOR's presence and ignores TERM, so that an empty NO_COLOR turns
color off and a `dumb` terminal takes escape sequences: `signals_standard` rejects it. -/
@[expose]
def Env.colorByPresence (E : Env.Policy) : Env.Policy :=
  { E with withColor := fun terminal noColor _ => terminal && noColor.isNone }

/-- A policy that writes escape sequences to every terminal, a `dumb` one included, so that the
chooser and an attach draw with sequences that a terminal taking none shows as text:
`signals_standard` rejects it. -/
@[expose]
def Env.alwaysEscapes (E : Env.Policy) : Env.Policy :=
  { E with escapes := fun terminal _ => terminal }

/-- A policy that reads an unset or empty TERM as it reads `dumb`, so that where TERM says nothing
of the terminal, the chooser and an attach refuse and `ls` paints plain: `signals_standard`
rejects it. -/
@[expose]
def Env.unsetDumb (E : Env.Policy) : Env.Policy :=
  { E with
    escapes := fun terminal term => terminal && term.any fun name => name != "" && name != "dumb"
    withColor := fun terminal noColor term =>
      terminal && (noColor == none || noColor == some "") &&
        term.any fun name => name != "" && name != "dumb" }

/-- A policy that starts `sh` whatever SHELL names: `signals_standard` rejects it. -/
@[expose]
def Env.fixedShell (E : Env.Policy) : Env.Policy := { E with shellOf := fun _ => "sh" }

/-- A policy whose detach key never detaches, so that a read-only view has no way out:
`signals_standard` rejects it. -/
@[expose]
def Env.neverDetaches (E : Env.Policy) : Env.Policy := { E with detachEnabled := fun _ _ => false }

/-- A policy that reads one remote hosts file whatever HOME is, unset or empty included, so that
another account could choose the hosts: `signals_standard` rejects it. -/
@[expose]
def Env.sharedRemotes (E : Env.Policy) : Env.Policy :=
  { E with remotesFile := fun _ => some "remotes" }

/-- A policy that reads no account entry, as linger read HOME before it took the entry's home, so
that where HOME is unset or empty there is no home: linger keeps no state, and a resume whose
directory is gone runs nowhere, where bash would run it in the user's home: `signals_standard`
rejects it. -/
@[expose]
def Env.unsetHome (E : Env.Policy) : Env.Policy :=
  { E with homeDir := fun home _ => home.filter (· != "") }

/-- A policy that takes a relative HOME for the home, as linger took one before it read the
account entry's, so that its state, its remote hosts file and a resume follow the directory linger
runs in: `signals_standard` rejects it. -/
@[expose]
def Env.relativeHome (E : Env.Policy) : Env.Policy :=
  { E with homeDir := fun home account => (home.filter (· != "")).or (account.filter Env.absolute) }

/-- A policy that takes the account entry's home when it is relative, so that where HOME names no
home, linger's state and a resume follow the directory linger runs in: `signals_standard` rejects
it. -/
@[expose]
def Env.relativeAccount (E : Env.Policy) : Env.Policy :=
  { E with homeDir := fun home account => (home.filter Env.absolute).or (account.filter (· != "")) }

/-- A policy that keeps the state below `/tmp` where there is no home, as linger kept it below
`/tmp/linger-$UID/state` before it read the account entry's home, where a reboot or a cleaner
empties it: `signals_standard` rejects it. -/
@[expose]
def Env.tempState (E : Env.Policy) : Env.Policy :=
  { E with
    stateDir := fun dir stateHome home host =>
      (E.stateDir dir stateHome home host).or (some (.chosen "/tmp/linger-state" host)) }

/-- A policy that keeps the state below any XDG_STATE_HOME, a relative one included, which the XDG
Base Directory Specification has ignored, so that the state follows the directory linger runs in:
`signals_standard` rejects it. -/
@[expose]
def Env.relativeStateHome (E : Env.Policy) : Env.Policy :=
  { E with
    stateDir := fun dir stateHome home host =>
      match dir, stateHome with
      | none, some base => some (.chosen (base ++ "/linger") host)
      | _, _ => E.stateDir dir stateHome home host }

/-- A policy that resumes in the saved directory even once it is gone: `signals_standard` rejects
it. -/
@[expose]
def Env.goneResume (E : Env.Policy) : Env.Policy :=
  { E with resumeDir := fun _ saved _ => some saved }

/-- A policy that reads a variable naming a path as `IO.getEnv` reads it, with U+FFFD in place of
what is not UTF-8, so that a LINGER_DIR that is not UTF-8 names another directory, which linger
then makes: `signals_standard` rejects it. -/
@[expose]
def Env.lossyPath (E : Env.Policy) : Env.Policy :=
  { E with
    pathOf := fun
      | none => .unset
      | some bytes => .text (String.fromUTF8Lossy bytes.toByteArray) }

/-- A policy that reads an XDG base directory variable as any variable that names a path, so that
a relative XDG_RUNTIME_DIR names a directory under wherever linger runs: `signals_standard` rejects
it. -/
@[expose]
def Env.relativeXdg (E : Env.Policy) : Env.Policy := { E with xdgOf := E.pathOf }

/-- A policy whose directories every account may read and enter, 0755: `user_alone` rejects
it. -/
@[expose]
def Env.sharedDirs (E : Env.Policy) : Env.Policy := { E with dirMode := 0o755 }

/-- A policy whose files every account may read, 0644: `user_alone` rejects it. -/
@[expose]
def Env.sharedFiles (E : Env.Policy) : Env.Policy := { E with fileMode := 0o644 }

/-- A policy that opens through a link wherever it finds one, as `mkdir -p` does, so that a link
another user planted at `/tmp/linger-$UID` leads linger's sockets into a directory of the user's
that the other one chose: `user_alone` rejects it. -/
@[expose]
def Env.followsAny (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | _, _, .link => .follow
      | uid, named, entry => E.dirUse uid named entry }

/-- A policy that judges every directory as the user's own, as one that reads its mode alone does,
so that linger keeps its sockets in a directory another user made and owns, who may then reach
them: `user_alone` rejects it. -/
@[expose]
def Env.anyOwner (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, named, .directory _ mode => E.dirUse uid named (.directory uid mode)
      | uid, named, entry => E.dirUse uid named entry }

/-- A policy that uses a directory of the user's own whatever its mode, so that one others may
enter stays open to them: `user_alone` rejects it. -/
@[expose]
def Env.keepsBits (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, named, .directory owner mode =>
        if owner = uid then .use else E.dirUse uid named (.directory owner mode)
      | uid, named, entry => E.dirUse uid named entry }

/-- A policy that closes a directory of the user's own that the person named to 0700 when others may
enter it, as linger did before it refused one, so that a LINGER_DIR of the person's home takes away
every other user's way into the home: `user_alone` rejects it. -/
@[expose]
def Env.closesNamed (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, true, .directory owner mode =>
        if owner = uid ∧ mode &&& 0o077 ≠ 0 then .close
        else E.dirUse uid true (.directory owner mode)
      | uid, named, entry => E.dirUse uid named entry }

/-- A policy that uses a directory of the user's own that the person named whenever no one else may
enter it, so that linger takes one its owner may not write in, as 0500, and fails only as it first
makes something there, in the system's words: `user_alone` rejects it. -/
@[expose]
def Env.usesUnusable (E : Env.Policy) : Env.Policy :=
  { E with
    dirUse := fun
      | uid, true, .directory owner mode =>
        if owner = uid ∧ mode &&& 0o077 = 0 then .use else E.dirUse uid true (.directory owner mode)
      | uid, named, entry => E.dirUse uid named entry }

end Linger.Os
