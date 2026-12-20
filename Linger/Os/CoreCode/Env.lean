module

public import Linger.Os.CoreSpec

public section

/-! # Linger.Os.Env — what an environment value means

The runtime reads SHELL, LINGER_NO_DETACH_KEY, the chooser's LINGER_SESSION and the home once
each, NO_COLOR and TERM once for each listing that may color, those of `ls` and the chooser's, and
TERM once for an attach on this process's terminal, and passes the result here, so what an unset
or empty value means is a pure decision with a theorem (`Linger/Os/Proofs/Env.lean`). The suites
run the program with both. The home is one read, which the state, the remote hosts file, a resume
and a save's `~` share: HOME when it is an absolute path, and otherwise the account entry's home
when that is one (`homeDir`), which, with LINGER_DIR and an absolute XDG_STATE_HOME, gives the
state its directory (`stateDir`). A variable that names a path, LINGER_DIR, HOME, SHELL or an XDG
base directory, is read of its bytes first (`pathOf`, `xdgOf`): one that is not UTF-8 is refused,
naming it (`unreadableWhy`), and never read as unset or as another text, and a relative XDG base
directory is ignored. The modes linger gives the
directories it keeps sessions in and the files it writes there are fixed here too, since no value
of the environment changes them, the umask included (`user_alone`), and so is how linger judges
such a directory before it keeps anything there: only a directory of the user's own that no one
else may enter, through a link and as it is only where the person named it, and closed to 0700
where linger chose it (`dirUse`). Each of these is a field of
one policy, `Linger.Os.env`, which `signals_standard` and `user_alone` state, and the runtime reads
it through the names below, each its field.
-/

namespace Linger.Os

/-- linger's environment policy: what the values of SHELL, HOME, LINGER_NO_DETACH_KEY, NO_COLOR
and TERM mean, unset and empty included, the one home and where the state goes, how the bytes of
a variable that names a path read, the
modes linger gives the directories it keeps sessions in and the files it writes there, and how it
judges such a directory. The names of `Linger.Os.Env` give each field. -/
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

/-- The program a session starts without a command: `$SHELL`, or `sh` when SHELL is
unset or empty, since an empty word names no program (`env`'s `shellOf`). -/
def shellOf : Option String → String := env.shellOf

/-- The one home linger reads, for its state, the remote hosts file, a resume and a save's `~`, of
HOME's value and the home of the user's entry in the account database: HOME when it is an absolute
path, and otherwise the entry's home when that is one, or none (`env`'s `homeDir`). -/
def homeDir : Option String → Option String → Option String := env.homeDir

/-- The remote hosts file, `.config/linger/remotes` in the home (`homeDir`). Without a home linger
configures none: a fallback such as world-writable `/tmp` would let another account choose the
hosts (`env`'s `remotesFile`). -/
def remotesFile : Option String → Option String := env.remotesFile

/-- Whether the detach key detaches. A read-only view forwards no input and raw mode
clears ISIG, so the key is its only exit; `LINGER_NO_DETACH_KEY`, set to any value,
disables it for writable attach only (`env`'s `detachEnabled`). -/
def detachEnabled : Bool → Option String → Bool := env.detachEnabled

/-- Where a resumed session runs: its saved directory while that is a directory, else the home
(`homeDir`). Without a home it runs nowhere, so the resume refuses rather than run anywhere else
(`env`'s `resumeDir`). -/
def resumeDir : Option String → String → Bool → Option String := env.resumeDir

/-- Where linger keeps its state, of LINGER_DIR, XDG_STATE_HOME, the home (`homeDir`) and the
host's name: the directory LINGER_DIR names, else `<host>` below `$XDG_STATE_HOME/linger` when
XDG_STATE_HOME is an absolute path, else below `<home>/.local/state/linger`, and nowhere without a
home, where linger refuses (`stateRefusal`) (`env`'s `stateDir`). -/
def stateDir : Option String → Option String → Option String → String → Option Env.StateDir :=
  env.stateDir

/-- Why linger refuses to keep its state where the environment names no directory for it
(`stateDir`): there is no home, and neither XDG_STATE_HOME nor LINGER_DIR names a directory. -/
def stateRefusal : String :=
  "no directory for linger's state: HOME and XDG_STATE_HOME are not absolute paths, the account \
    has no absolute home and LINGER_DIR is unset; set HOME, XDG_STATE_HOME or LINGER_DIR"

/-- How a variable that names a path reads, LINGER_DIR, HOME or SHELL, of its bytes, `none` when
it is unset: as unset, as the text they are when they are UTF-8, and otherwise as unreadable,
which linger refuses, saying why (`unreadableWhy`), and never as unset or as another text, such as
the one with U+FFFD that `IO.getEnv` reads, which names another file (`env`'s `pathOf`). -/
def pathOf : Option (List UInt8) → Env.PathRead := env.pathOf

/-- How an XDG base directory variable reads, XDG_RUNTIME_DIR, XDG_STATE_HOME or XDG_DATA_HOME, of
its bytes: as `pathOf` reads an absolute path, one that begins with `/`, and as unset a relative
one, an empty one included, which the XDG Base Directory Specification has ignored; a relative one
that is not UTF-8 is ignored too (`env`'s `xdgOf`). -/
def xdgOf : Option (List UInt8) → Env.PathRead := env.xdgOf

/-- Why linger refuses a variable that names a path a run reads, `name`, whose bytes are not
UTF-8: they name no path linger can open, since a path linger opens is text. -/
def unreadableWhy (name : String) : String :=
  s!"{name} is not UTF-8, so it names no path linger can open"

/-- What a read of the variable `name`, which names a path, gives the policies that take its value:
its text, or none when it is unset; and for one whose bytes are not UTF-8, why linger refuses it
(`unreadableWhy`). -/
def PathRead.value (name : String) : Env.PathRead → Except String (Option String)
  | .unset => .ok none
  | .text value => .ok (some value)
  | .unreadable => .error (unreadableWhy name)

/-- Where a resume of the session `name`, saved in the directory `dir`, runs (`resumeDir`), of
the home, `home` (`homeDir`), and whether `dir` is a directory, `present`; or, where `dir` is gone
and there is no home, why it cannot resume, which its daemon says and an adoption of a saved tmux
pane says before it writes the pane's checkpoint. -/
def resumeIn (name : String) (home : Option String) (dir : String) (present : Bool) :
    Except String String :=
  match resumeDir home dir present with
  | some run => .ok run
  | none =>
    .error
      s!"session '{name}' cannot resume: its directory {dir} is gone, and there is no home: \
        HOME is not an absolute path and the account has no absolute home"

/-- Whether linger writes escape sequences where it writes: exactly when it writes to a terminal
and TERM does not name `dumb`, which takes none; an unset or empty TERM says nothing of the
terminal, so linger writes them as to any terminal (`env`'s `escapes`). -/
def escapes : Bool → Option String → Bool := env.escapes

/-- Whether linger colors what it writes: exactly when it writes escape sequences there
(`escapes`) and NO_COLOR is unset or empty, since a NO_COLOR of any other value turns color off
(no-color.org) (`env`'s `withColor`). -/
def withColor : Bool → Option String → Option String → Bool := env.withColor

/-- The session linger runs inside: `LINGER_SESSION`, which a session's start sets to its ID,
when it is set and not empty; none when it is unset or empty, since an empty word names no
session. -/
def inSession (value : Option String) : Option String := value.filter (!·.isEmpty)

/-- The mode of each directory linger keeps its sessions in: its owner reads, writes and enters
it, and no one else does anything (`env`'s `dirMode`, which `user_alone` states). -/
def dirMode : UInt32 := env.dirMode

/-- The mode of each file linger writes in those directories: its owner reads and writes it, and
no one else does anything (`env`'s `fileMode`, which `user_alone` states). -/
def fileMode : UInt32 := env.fileMode

/-- What linger does with a directory it would keep sockets or state in, running as the user `uid`,
of whether the person named it, `named`, and of what it finds there: it makes one where nothing
is; opens through a link where the person named the directory, as LINGER_DIR and a namespace a
caller of the Lean API names one, and refuses one where linger chose it, as `/tmp/linger-$UID`, the
state directory below it, `$XDG_RUNTIME_DIR/linger` and the state's `<host>` below XDG_STATE_HOME
or HOME, at which another user may have planted it; refuses anything else that is not a directory,
and a directory another user owns; refuses a directory of the user's own that the person named
when its group or others may enter it or its owner may not read, write in or enter it, and uses
any other as it is; and gives one of the user's own that linger chose exactly 0700 when it has
another mode, which closes it to everyone else (`env`'s `dirUse`, which `user_alone` states). -/
def dirUse : UInt32 → Bool → Env.Entry → Env.DirUse := env.dirUse

/-- Whether the group or others of a directory with the mode bits `mode` may write in it, their `w`
as `ls -l` shows it, so that another user may put a file there: where an older linger kept its
sessions, a file linger would then read as one of theirs. -/
def othersWrite (mode : UInt32) : Bool := mode &&& 0o022 != 0

end Env

end Linger.Os
