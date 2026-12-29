module

public import Linger.App.CoreSpec.Commands
public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Checkpoint

public section

namespace Linger.App.Recovery

def decide (create : Bool) :
    Os.Found ByteArray → Recovery (Linger.Session.Checkpoint.Ckpt Terminal.Vt.Vt)
  | .missing => if create then .fresh else .refuse .notFound
  | .found bytes =>
    ((Linger.Session.Checkpoint.loadBytes bytes).map .resume).getD (.refuse .notDone)
  | .failed _ => .refuse .failed

def starts (began : Bool) : Bool := !began

def orphaned (id state : String) : String :=
  s!"no name leads to the session with ID {id}, whose records stay as they are in {state}"

def relinked (name id state : String) : String :=
  s!"no name led to the session with ID {id}, whose records are in {state}: '{name}' leads to it \
    now"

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

def writesLeft (left : List Session.Names.Write) : String :=
  let count := fun (p : Session.Names.Write → Bool) => (left.filter p).length
  s!"the listing's sweep ran out of time and left {count (· matches .relink ..)} names to give \
    back, {count (· matches .record ..)} name records to write and \
    {count (· matches .remove ..)} sessions' files to remove, which the next listing makes"

end Linger.App.Recovery
