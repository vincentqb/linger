module

import Linger.Session.Proofs.Ending
import Linger.Session.Proofs.Start

open Linger Linger.Session Terminal

example := @Start.plan_take_iff

example := @Start.start_one_owner

example := @step_record_iff

example := @records_kept_or_unknown

example := @step_ending_order

example := @step_hangs_up_before

example := @step_told_iff_recorded

example := @trace_msg_wait_waiting

example :
    ∀ (vt : Vt.Vt) (fields metadata : List (String × String)) (id : Nat),
      ((trace step (State.boot vt fields metadata) [.connected id, .msg id .wait]).1.peers.any
          fun c => c.id == id && (c.attached || c.waiting)) =
        true := trace_wait_waiting
