module

public section

/-! # What exit-status headlines are stated in

The answers a command gives, as its exit status gives them: an answer of linger's own, the
signal that stopped it or the session it attached to or waited for, or the status of the program
the command waited for. An exit status is the operating system's, and the selector answers as
the session commands do, so the answers sit in the bottom layer, where
every component that answers can name them; the statuses and the environment variables' meanings
their standards give, and the answer a status read back gives, which `signals_standard` holds
linger's parts to; and what an environment
policy holds (`Env.Policy`), the variables' meanings, the one home (`Env.homeOf`) and where the
state goes (`Env.stateOf`), how linger reads one that names a path
(`Env.pathPolicy`, `Env.xdgPolicy`), the modes of what linger keeps, and how it judges a
directory it would keep sockets or state in (`Env.dirPolicy`). The codes
linger gave before a status said which signal it stood for, and the wrong policies, which the
kills put in place of linger's, are in `Linger.Os.CoreSpec.Wrong`. -/

namespace Linger.Os

/-- What a command answers, as its exit status gives it: an answer of linger's own, the signal
that stopped it or the session it attached to or waited for, or the status of the program the
command waited for. The statuses are a shell's, and a program may exit with one linger also uses,
as with `timeout` and `env`, so a status alone cannot tell the two apart; the porcelain output
says exactly. -/
inductive Answer where
  /-- It did what was asked. -/
  | done
  /-- It did not, refused or failed, and linger says why. -/
  | notDone
  /-- Its command line is not one linger takes. -/
  | usage
  /-- Its time limit passed first. -/
  | timedOut
  /-- linger failed, or could not find out what was asked. -/
  | failed
  /-- The program it was to run cannot be run. -/
  | cannotRun
  /-- The program, or the session, it names does not exist. -/
  | notFound
  /-- Its chooser was cancelled, by a key or by the end of its input, as fzf answers a chooser
  cancelled with Esc or ^C. -/
  | cancelled
  /-- The signal with this number stopped it, once it had handed its terminal back: it ends as
  the signal ends a program that does not catch it, which a shell reports as 128 plus the
  number. -/
  | stopped (signal : UInt8)
  /-- The session it attached to or waited for was saved when the signal with this number
  stopped its daemon, which a shell reports as it reports a job that signal stopped, 128 plus the
  number. -/
  | saved (signal : UInt8)
  /-- The program it waited for ended with this status, as a shell reports it: the program's
  code, or 128 plus the number of the signal that killed it. -/
  | program (status : UInt32)
  deriving Repr, DecidableEq

/-- Whether an answer is linger's own, and not the status a signal or a program gives. -/
@[expose]
def Answer.Own : Answer → Prop
  | .stopped _ | .saved _ | .program _ => False
  | _ => True

/-- The exit status each answer gives, as its standard means it: 0, 1 and 2 for done, refused or
failed, and usage; 124 for a time limit, 125 for a failure of linger's own, 126 for a program
that cannot be run and 127 for one, or a session, that does not exist, as `timeout` and `env` use
them; 130 for a cancelled chooser, as fzf answers one; 128 + N for signal N, as a shell reports a
job the signal stopped; and a program's own status as it gave it. -/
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

/-- linger's own answers, in the order `linger --help` lists them. -/
@[expose]
def Answer.listed : List Answer :=
  [.done, .notDone, .usage, .timedOut, .failed, .cannotRun, .notFound, .cancelled]

/-- What an answer means, in the words `linger --help` gives it after its code. -/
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

/-- The answer an exit status gives when that status is all linger has, as for a daemon's report
of a program that could not start or a listing that failed: the listed answer whose standard
status it is (`Answer.standard`), and otherwise a program's status. -/
@[expose]
def Answer.ofCode (status : UInt32) : Answer :=
  (listed.find? (·.standard == status)).getD (.program status)

/-- The program a session starts without a command, as SHELL names it: its value, when it is set
and not empty, and `sh` otherwise, since an empty word names no program. -/
@[expose]
def Env.shellPolicy (shell : Option String) : String := (shell.filter (· != "")).getD "sh"

/-- Whether the detach key detaches: always in a read-only view, which forwards no input, so the
key is its only exit, and in a writable one exactly when LINGER_NO_DETACH_KEY is unset. -/
@[expose]
def Env.detachPolicy (readOnly : Bool) (flag : Option String) : Bool := readOnly || flag.isNone

/-- Whether a path is absolute: whether its first byte is `/`, as `xdgPolicy` reads a variable's
bytes. -/
@[expose]
def Env.absolute (path : String) : Bool := path.toUTF8.data.toList.head? == some 47

/-- The one home linger reads, for its state, the remote hosts file, a resume and a save's `~`, of
HOME's value and the home of the user's entry in the account database, `account`, as getpwuid_r(3)
reads it of the user's id: HOME when it is an absolute path, and otherwise the entry's home when
that is one, where bash, ssh, glib and Python's `expanduser` find a home without HOME; none when
neither is, as where the user has no entry or its home is empty or relative. -/
@[expose]
def Env.homeOf (home account : Option String) : Option String :=
  (home.filter Env.absolute).or (account.filter Env.absolute)

/-- The remote hosts file the home names (`homeOf`): `.config/linger/remotes` under a set and
nonempty home, and none where there is no home, which names no directory. -/
@[expose]
def Env.remotesOf (home : Option String) : Option String :=
  (home.filter (· != "")).map (· ++ "/.config/linger/remotes")

/-- Where a resume runs: its saved directory while that is a directory, and otherwise a set and
nonempty home (`homeOf`), or nowhere. -/
@[expose]
def Env.resumeOf (home : Option String) (saved : String) (savedIsDir : Bool) : Option String :=
  if savedIsDir then some saved else home.filter (· != "")

/-- Where linger keeps its state, as the environment names it (`stateOf`). -/
inductive Env.StateDir where
  /-- The directory LINGER_DIR names, which the person named and linger takes as it is. -/
  | named (dir : String)
  /-- The directory `host` below `base`, `$XDG_STATE_HOME/linger` or `<home>/.local/state/linger`,
  which linger makes where it is missing: linger chose `host`, which it judges as it judges every
  directory it chose. -/
  | chosen (base host : String)
  deriving Repr, DecidableEq

/-- Where linger keeps its state, of LINGER_DIR's and XDG_STATE_HOME's values as linger reads them
(`pathPolicy`, `xdgPolicy`), the one home (`homeOf`) and the host's name, `host`: the directory
LINGER_DIR names, an empty one included; else `host` below `$XDG_STATE_HOME/linger` when
XDG_STATE_HOME is an absolute path, since the XDG Base Directory Specification has a relative one
ignored; else `host` below `<home>/.local/state/linger`, the specification's default; and nowhere
without a home, where linger refuses, naming HOME, XDG_STATE_HOME and LINGER_DIR, rather than keep
its state in `/tmp`, which a reboot or a cleaner empties. -/
@[expose]
def Env.stateOf (dir stateHome home : Option String) (host : String) : Option Env.StateDir :=
  match dir, stateHome.filter Env.absolute, home with
  | some dir, _, _ => some (.named dir)
  | none, some stateHome, _ => some (.chosen (stateHome ++ "/linger") host)
  | none, none, some home => some (.chosen (home ++ "/.local/state/linger") host)
  | none, none, none => none

/-- Whether linger writes escape sequences where it writes: when it writes to a terminal and TERM
does not name `dumb`, the terminal that takes none, as its terminfo entry says; an unset or empty
TERM says nothing of the terminal, so linger writes them as to any terminal. -/
@[expose]
def Env.escapesOf (terminal : Bool) (term : Option String) : Bool := terminal && term != some "dumb"

/-- Whether linger colors what it writes: when it writes escape sequences there (`escapesOf`) and
NO_COLOR is unset or empty, since a NO_COLOR of any other value turns color off (no-color.org). -/
@[expose]
def Env.colorOf (terminal : Bool) (noColor term : Option String) : Bool :=
  escapesOf terminal term && (noColor == none || noColor == some "")

/-- What linger reads of a variable that names a path, LINGER_DIR, HOME, SHELL or an XDG base
directory, of its bytes: that it is unset, the text they are, which is the path, or that they are
no text, so that they name no path linger can open, a path being text as Lean's `System.FilePath`
holds it. -/
inductive Env.PathRead where
  /-- The variable is unset, or names nothing its standard has linger read. -/
  | unset
  /-- The variable's bytes are UTF-8, this text. -/
  | text (value : String)
  /-- The variable's bytes are not UTF-8: linger refuses, naming it, and never reads it as unset or
  as another text. -/
  | unreadable
  deriving Repr, DecidableEq

/-- How linger reads a variable that names a path, LINGER_DIR, HOME or SHELL, of its bytes, `none`
when it is unset: as unset, as the text they are when they are UTF-8, and otherwise as unreadable,
which linger refuses, and never as unset or as another text, such as the one with U+FFFD in place
of what is not UTF-8, which names another file. -/
@[expose]
def Env.pathPolicy : Option (List UInt8) → Env.PathRead
  | none => .unset
  | some bytes =>
    match String.fromUTF8? bytes.toByteArray with
    | some text => .text text
    | none => .unreadable

/-- How linger reads an XDG base directory variable, XDG_RUNTIME_DIR, XDG_STATE_HOME or
XDG_DATA_HOME, of its bytes: as a variable that names a path (`pathPolicy`) when its value is an
absolute path, one that begins with `/`, and otherwise, an empty value included, as unset, since
the XDG Base Directory Specification has a relative path there ignored. A value is relative by its
bytes, so a relative one that is not UTF-8 is ignored, not refused. -/
@[expose]
def Env.xdgPolicy (value : Option (List UInt8)) : Env.PathRead :=
  if value.any (·.head? == some 47) then pathPolicy value else .unset

/-- What linger finds at the path of a directory it would keep sockets or state in. -/
inductive Env.Entry where
  /-- Nothing is there. -/
  | missing
  /-- A link is, which linger has not opened through. -/
  | link
  /-- Something that is not a directory is, or a link to no directory, which linger opened
  through. -/
  | other
  /-- A directory, owned by the user `owner`, with the mode bits `mode`. -/
  | directory (owner mode : UInt32)
  deriving Repr, DecidableEq

/-- Why linger refuses a directory it would keep sockets or state in. -/
inductive Env.Refusal where
  /-- It is a link, where linger chose the directory. -/
  | link
  /-- It is not a directory. -/
  | notDirectory
  /-- Another user owns it, the user with this id. -/
  | owner (uid : UInt32)
  /-- The person named it, and its group or others may enter it, its mode bits being `mode`. -/
  | opened (mode : UInt32)
  /-- The person named it, and its owner may not read, write in or enter it, its mode bits being
  `mode`. -/
  | unusable (mode : UInt32)
  deriving Repr, DecidableEq

/-- Mode bits in octal digits, as `chmod` takes them and `stat -c %a` prints them: `755`, `2700`,
`0`. -/
@[expose]
def Env.octal (mode : UInt32) : String := String.ofList (Nat.toDigits 8 mode.toNat)

/-- What the owner of a directory with the mode bits `mode` may not do in it, of reading it,
writing in it and entering it, the owner's `r`, `w` and `x` as `ls -l` shows them. -/
@[expose]
def Env.ownerLacks (mode : UInt32) : List String :=
  [(0o400, "read"), (0o200, "write in"), (0o100, "enter")].filterMap fun (bit, what) =>
    if mode &&& bit == 0 then some what else none

/-- How linger says why it refuses a directory: `a link`, `not a directory`, `owned by uid N`,
`open to others (mode N)`, or what its owner may not do in it, as `its owner may not write in it
(mode 500)`, as tmux refuses a `/tmp/tmux-$UID` that is not a directory of the user's own that no
one else may enter. -/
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

/-- What linger does with a directory it would keep sockets or state in, of what it finds there. -/
inductive Env.DirUse where
  /-- Use it as it is. -/
  | use
  /-- Make it, where nothing is, with linger's mode, and judge what is there then. -/
  | make
  /-- Give it exactly linger's mode, which closes it to everyone but its owner, through the
  descriptor that holds it. -/
  | close
  /-- Open it through the link there, which the person named, and judge what that leads to. -/
  | follow
  /-- Refuse it, for this reason. -/
  | refuse (why : Env.Refusal)
  deriving Repr, DecidableEq

/-- How linger judges a directory it would keep sockets or state in, running as the user `uid`, of
whether the person named the directory (`named`), as LINGER_DIR and a namespace a caller of the
Lean API names one, and of what linger finds there, its directories' mode being `mode`: where
nothing is, it makes one; a link it opens through where the person named the directory, and
refuses where linger chose it, as `/tmp/linger-$UID`, `$XDG_RUNTIME_DIR/linger` and the state's
`<host>`, at which another user may plant one; anything else that is not a directory it refuses;
and a directory it refuses when another user owns it. A directory of the user's own that the person
named it never changes: it refuses one whose group or others hold any of its mode bits, which they
may then enter, and one its owner may not read, write in or enter, and uses any other as it is,
whatever its other bits. One linger chose it gives exactly `mode` when it has any other mode, which
closes it to everyone but its owner, and otherwise uses as it is, as tmux uses `/tmp/tmux-$UID`
only when it is a directory of the user's own that no one else may enter. -/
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

/-- What the values of the environment linger reads mean, the modes it gives what it keeps and how
it judges a directory it would keep sockets or state in: `signals_standard` holds the meanings to
their standards and `user_alone` states the modes and the judgement. -/
structure Env.Policy where
  /-- The program a session starts without a command, of SHELL's value. -/
  shellOf : Option String → String
  /-- The one home, of HOME's value and the home of the user's entry in the account database. -/
  homeDir : Option String → Option String → Option String
  /-- The remote hosts file, of the home. -/
  remotesFile : Option String → Option String
  /-- Whether the detach key detaches, of whether the view is read-only and of
  LINGER_NO_DETACH_KEY's value. -/
  detachEnabled : Bool → Option String → Bool
  /-- Where a resume runs, of the home, the saved directory and whether that is still a
  directory. -/
  resumeDir : Option String → String → Bool → Option String
  /-- Where linger keeps its state, of LINGER_DIR's and XDG_STATE_HOME's values, the home and the
  host's name. -/
  stateDir : Option String → Option String → Option String → String → Option Env.StateDir
  /-- How a variable that names a path reads, LINGER_DIR, HOME or SHELL, of its bytes. -/
  pathOf : Option (List UInt8) → Env.PathRead
  /-- How an XDG base directory variable reads, of its bytes. -/
  xdgOf : Option (List UInt8) → Env.PathRead
  /-- Whether linger writes escape sequences where it writes, of whether that is a terminal and of
  TERM's value. -/
  escapes : Bool → Option String → Bool
  /-- Whether linger colors what it writes, of whether it writes to a terminal and of NO_COLOR's
  and TERM's values. -/
  withColor : Bool → Option String → Option String → Bool
  /-- The mode linger gives each directory it makes or closes to keep its sessions in (`dirUse`):
  one the person named, it uses as it is. -/
  dirMode : UInt32
  /-- The mode of each file linger writes in those directories. -/
  fileMode : UInt32
  /-- What linger does with a directory it would keep sockets or state in, of the user it runs as,
  of whether the person named the directory and of what it finds there. -/
  dirUse : UInt32 → Bool → Env.Entry → Env.DirUse

end Linger.Os
