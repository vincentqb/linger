module

public import Linger.App.CoreSpec.Commands
public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Checkpoint

public section

/-! # Linger.App.Recovery — what a command does with a saved session

A name no live session holds may have a checkpoint: what a detach, an ended program, a signal
that stopped its daemon or the cadence last saved. A command that may start a session, as
`attach` does, starts a new one only
when there is no file; one that may not, as `resume` and the offline readers, answers `notFound`
then, and no file is there only where the system said so, ENOENT alone saying it. A file whose
bytes decode resumes the session they saved. A file whose bytes do not decode is never taken for
no file: the command starts nothing, leaves it as it is and answers `notDone`, so a torn or
emptied file, or one in a newer format, never costs the session itself; and a read that failed for
any other reason starts nothing either, answering `failed` (`recovery_exact`).

An attach to a saved session whose end record says its program ended shows its result to whoever
attaches, typist or watcher: its last screen, then how its program ended, and then discards it,
since it has been seen. Any other saved session, one a signal to its daemon saved or one whose
daemon ended without saying how its program ended, an attach resumes, or a watcher views
(`answers_true`).

A writable attach that finds no session at its name begins a daemon for it, once: one whose
daemon hangs up before it says what it is, as one whose program cannot start does, looks at the
name again, and answers from what that daemon left, beginning no other (`starts_once`). -/

namespace Linger.App.Recovery

/-- What a command does with a name no live session holds, from what its read of the name's
checkpoint found: start a new session when there is no file and `create` allows it, resume the
session the bytes decode to (`Checkpoint.loadBytes`), and otherwise start nothing, answering
`notFound` for no file, `notDone` for bytes that do not decode and `failed` for a read that failed
otherwise. -/
def decide (create : Bool) :
    Os.Found ByteArray → Recovery (Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt)
  | .missing => if create then .fresh else .refuse .notFound
  | .found bytes =>
    ((Linger.Session.Checkpoint.loadBytes bytes).map .resume).getD (.refuse .notDone)
  | .failed _ => .refuse .failed

/-- Whether a writable attach whose look at a name found no session begins a daemon for it: when it
began none at an earlier look, so that one command begins one daemon at most for its name. -/
def starts (began : Bool) : Bool := !began

/-- What a listing of every session says of a session whose records its sweep keeps though no name
leads to it (`Session.Names.orphaned`), of the session's ID and the state directory that holds
them: that no name leads to it, and that they stay as they are there, since only a person can
tell whose they are. -/
def orphaned (id state : String) : String :=
  s!"no name leads to the session with ID {id}, whose records stay as they are in {state}"

/-- What a listing of every session says of an entry its sweep placed (`Session.Names.relinked`),
of the name, the session's ID and the state directory that holds its records: that no name led to
it, and that the name leads to it from then on, as a crash, a bug or a person may lose an
entry. -/
def relinked (name id state : String) : String :=
  s!"no name led to the session with ID {id}, whose records are in {state}: '{name}' leads to it \
    now"

/-- What a listing of every session says of a write its sweep started that failed
(`Session.Names.Told`), of the write, the state directory and why, in the system's words: which
write it was, and that the next listing makes it again. -/
def writeFailed (write : Session.Names.Write) (state why : String) : String :=
  match write with
  | .relink name id =>
    s!"'{name}' could not be given to the session with ID {id}, whose records are in {state}, \
      which the next listing tries again: {why}"
  | .record id name =>
    s!"the name record {state}/{id}.name could not be written to carry '{name}', which the next \
      listing tries again: {why}"
  | .remove id =>
    s!"the files no name leads to of the ID {id} in {state} could not all be removed, which the \
      next listing tries again: {why}"

/-- What a listing of every session says of the writes its sweep did not start, as its time had
passed (`Session.Names.Told`), of those writes: how many of each kind are left, which the next
listing makes. -/
def writesLeft (left : List Session.Names.Write) : String :=
  let count := fun (p : Session.Names.Write → Bool) => (left.filter p).length
  s!"the listing's sweep ran out of time and left {count (· matches .relink ..)} names to give \
    back, {count (· matches .record ..)} name records to write and \
    {count (· matches .remove ..)} sessions' files to remove, which the next listing makes"

end Linger.App.Recovery
