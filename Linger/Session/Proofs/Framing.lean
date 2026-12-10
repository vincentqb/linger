module

public import Linger.Session.CoreSpec

/-! # A message reads as a read of its one frame

The session's models read a connection's messages as `.msg` events and the bytes its framer
cannot read as `.malformed`, beside the reads of `.bytes`. Each model reads a message as it reads
a read whose frames decode to that message alone, and bytes the framer cannot read as a read whose
frames fail to decode, so that the new cases keep the meaning the models give reads. Each lemma
takes a read that decodes, through the decoder `feed` from its connection's record, to exactly one
message without failing, as the framer reads a frame of a message that fits one from a decoder
that holds nothing (`Session.wire_feed_frame`), or that fails to decode. The size rule and the
repaints it asks also read whether the connection's record answered a request, which a read resets
before its first message: they agree at a record that answered none. These statements read no
implementation. -/

public section

namespace Linger.Session

variable (feed : Wire.Decoder → List UInt8 → Wire.Decoder × List Wire.Msg)
  (client? : Nat → Option Client) {id : Nat} {c : Client} {chunk : List UInt8} {d : Wire.Decoder}
  {m : Wire.Msg}

/-- A writer's kill: a message reads as a read of it alone. -/
theorem Event.kills_msg (hc : client? id = some c) (read : feed c.decoder chunk = (d, [m]))
    (healthy : d.errored = false) :
    Event.kills feed client? (.bytes id chunk) = Event.kills feed client? (.msg id m) := by
  simp [Event.kills, Kill.chunk, hc, read, healthy]

/-- A writer's kill: bytes the framer cannot read read as a read whose frames fail to decode. -/
theorem Event.kills_malformed (hc : client? id = some c)
    (failed : (feed c.decoder chunk).1.errored = true) :
    Event.kills feed client? (.bytes id chunk) = Event.kills feed client? (.malformed id) := by
  simp [Event.kills, Kill.chunk, hc, failed]

/-- A connection's leaving: a message reads as a read of it alone. -/
theorem Event.leaves_msg (hc : client? id = some c) (read : feed c.decoder chunk = (d, [m]))
    (healthy : d.errored = false) :
    Event.leaves feed client? (.bytes id chunk) = Event.leaves feed client? (.msg id m) := by
  simp [Event.leaves, hc, read, healthy]

/-- A connection's leaving: bytes the framer cannot read read as a read whose frames fail to
decode. -/
theorem Event.leaves_malformed (hc : client? id = some c)
    (failed : (feed c.decoder chunk).1.errored = true) :
    Event.leaves feed client? (.bytes id chunk) = Event.leaves feed client? (.malformed id) := by
  simp [Event.leaves, hc, failed]

/-- The rights of every connection: a message reads as a read of it alone. -/
theorem Rights.after_msg (count who : Nat) (hc : client? id = some c)
    (read : feed c.decoder chunk = (d, [m])) (healthy : d.errored = false) :
    Rights.after feed client? count (.bytes id chunk) who =
      Rights.after feed client? count (.msg id m) who := by
  simp only [Rights.after]
  split
  · rename_i same
    rw [beq_iff_eq] at same
    subst same
    simp [hc, read, healthy]
  · rfl

/-- The rights of every connection: bytes the framer cannot read read as a read whose frames fail
to decode. -/
theorem Rights.after_malformed (count who : Nat) (hc : client? id = some c)
    (failed : (feed c.decoder chunk).1.errored = true) :
    Rights.after feed client? count (.bytes id chunk) who =
      Rights.after feed client? count (.malformed id) who := by
  simp only [Rights.after]
  split
  · rename_i same
    rw [beq_iff_eq] at same
    subst same
    simp [hc, failed]
  · rfl

/-- The sizes the pty is owed: a message, from a record that answered no request, reads as a read
of it alone. -/
theorem Size.owed_msg (roster : List Client) (size : Nat × Nat) (hc : client? id = some c)
    (unanswered : c.answered = false) (read : feed c.decoder chunk = (d, [m]))
    (healthy : d.errored = false) :
    Size.owed feed client? roster size (.bytes id chunk) =
      Size.owed feed client? roster size (.msg id m) := by
  simp [Size.owed, hc, read, healthy, unanswered]

/-- The sizes the pty is owed: bytes the framer cannot read read as a read whose frames fail to
decode. -/
theorem Size.owed_malformed (roster : List Client) (size : Nat × Nat) (hc : client? id = some c)
    (failed : (feed c.decoder chunk).1.errored = true) :
    Size.owed feed client? roster size (.bytes id chunk) =
      Size.owed feed client? roster size (.malformed id) := by
  simp [Size.owed, hc, failed]

/-- What the program is owed: a message reads as a read of it alone. -/
theorem Hears.owed_msg {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (events : Bool) (roster : List Client) (v : V × Terminal.Mediation.Scan)
    (hc : client? id = some c) (read : feed c.decoder chunk = (d, [m]))
    (healthy : d.errored = false) :
    Hears.owed feed mediate events client? roster v (.bytes id chunk) =
      Hears.owed feed mediate events client? roster v (.msg id m) := by
  simp [Hears.owed, hc, read, healthy]

/-- What the program is owed: bytes the framer cannot read read as a read whose frames fail to
decode. -/
theorem Hears.owed_malformed {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (events : Bool) (roster : List Client) (v : V × Terminal.Mediation.Scan)
    (hc : client? id = some c) (failed : (feed c.decoder chunk).1.errored = true) :
    Hears.owed feed mediate events client? roster v (.bytes id chunk) =
      Hears.owed feed mediate events client? roster v (.malformed id) := by
  simp [Hears.owed, hc, failed]

/-- The pty's resizes and the repaints owed: a message, from a record that answered no request,
reads as a read of it alone. -/
theorem Repaint.owed_msg {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (roster : List Client) (size : Nat × Nat) (v : V) (hc : client? id = some c)
    (unanswered : c.answered = false) (read : feed c.decoder chunk = (d, [m]))
    (healthy : d.errored = false) :
    Repaint.owed feed resize start client? roster size v (.bytes id chunk) =
      Repaint.owed feed resize start client? roster size v (.msg id m) := by
  simp [Repaint.owed, hc, read, healthy, unanswered]

/-- The pty's resizes and the repaints owed: bytes the framer cannot read read as a read whose
frames fail to decode. -/
theorem Repaint.owed_malformed {V Plan : Type} (resize : V → Nat → Nat → V) (start : V → Plan)
    (roster : List Client) (size : Nat × Nat) (v : V) (hc : client? id = some c)
    (failed : (feed c.decoder chunk).1.errored = true) :
    Repaint.owed feed resize start client? roster size v (.bytes id chunk) =
      Repaint.owed feed resize start client? roster size v (.malformed id) := by
  simp [Repaint.owed, hc, failed]

/-- The bytes released to the attached connections: of a message, and of bytes the framer cannot
read, as of a read, nothing is said. -/
theorem Output.released_msg {V : Type}
    (mediate : V → Terminal.Mediation.Scan → List UInt8 → Terminal.Mediation.Result V)
    (finish : Terminal.Mediation.Scan → List UInt8 × Terminal.Mediation.Scan)
    (v : V × Terminal.Mediation.Scan) (id : Nat) (chunk : List UInt8) (m : Wire.Msg) :
    Output.released mediate finish v (.bytes id chunk) =
        Output.released mediate finish v (.msg id m) ∧
      Output.released mediate finish v (.bytes id chunk) =
        Output.released mediate finish v (.malformed id) := ⟨rfl, rfl⟩

/-- Two messages differ only in input (`Typed.msg`) under the premises two reads differ only in
input under (`Typed.input`), each read the frame of one of them: they fit a frame, and read the
same but for the bytes their input carries. -/
theorem Typed.msg_premises (m m' : Wire.Msg) :
    ((∀ x ∈ [m], x.Fits) ∧
        (∀ x ∈ [m'], x.Fits) ∧ [m].map Wire.Msg.blind = [m'].map Wire.Msg.blind) ↔
      m.Fits ∧ m'.Fits ∧ m.blind = m'.blind := by
  simp

end Linger.Session
