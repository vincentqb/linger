module

import Linger.Session.Proofs.Ending
import Linger.Session.Proofs.Start

/-! Ordinary imports reach the session's public lemmas by name, as a project that requires linger
as a package reads them: who owns a name a start takes, what an ending records and tells and in
what order, how a record reads back, and that a connection that asked to wait is waiting. A lemma
that turns private or changes its name fails here, and the last keeps its statement. -/

open Linger Linger.Session Terminal

example := @Start.plan_take_iff

example := @Start.start_one_owner

example := @step_record_iff

example := @records_kept_or_unknown

example := @step_ending_order

example := @step_stops_before

example := @step_told_iff_recorded

example := @trace_bytes_wait_waiting

example :
    ∀ (vt : Vt.Vt) (fields metadata : List (String × String)) (id : Nat),
      ((trace step (State.boot vt fields metadata)
              [.connected id, .bytes id (Wire.encode .wait)]).1.roster.any
          fun c => c.id == id && (c.attached || c.waiting)) =
        true := trace_wait_waiting
