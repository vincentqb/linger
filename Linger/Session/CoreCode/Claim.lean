module

public import Linger.Session.CoreSpec.Names

public section

namespace Linger.Session.Claim

def enters (socket checkpoint : Bool) : Bool := socket && checkpoint

def move : Option Holder → Bool → Move
  | none, _ => .proceed
  | some .daemon, _ => .live
  | some .transient, expired => if expired then .live else .wait

end Linger.Session.Claim

namespace Linger.Session.Locks

def release (records : Linger.Session.Records) (name : String) : Linger.Session.Records :=
  { records with locks := records.locks.filter fun held => held != name || records.holds held }

end Linger.Session.Locks
