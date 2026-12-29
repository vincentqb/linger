module

import Linger.Session.CoreCode.Checkpoint

open Linger.Session.Checkpoint

example (c : Ckpt Terminal.Vt.Vt) : Option (Ckpt Terminal.Vt.Vt) := loadBytes (saveBytes c)

example : List UInt8 := magic

/-- Unknown identifier `Linger.Session.Checkpoint.load` -/
#guard_msgs (error, substring := true) in
#check Linger.Session.Checkpoint.load

/-- Unknown identifier `Linger.Session.Checkpoint.save` -/
#guard_msgs (error, substring := true) in
#check Linger.Session.Checkpoint.save

/-- Unknown identifier `Linger.Session.Checkpoint.rVtB` -/
#guard_msgs (error, substring := true) in
#check Linger.Session.Checkpoint.rVtB
