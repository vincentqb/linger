module

public import Linger.Session.CoreSpec
import Linger.Session.CoreCode.Wire

public section

/-! # Linger.Session.Record — what a name's end record says

A session writes its name's end record when it takes the name, before its program starts, and
again when the session ends, before it gives the name up: with how its program ended, or, when a
signal stopped its daemon, that the daemon saved the session first. While the program runs, its
daemon also writes what it last saw of the output whenever that changes, so a summary reads the
record instead of waking the daemon to ask. The record stays until the next session takes the
name, so a reader learns from it how the last session ended, however long ago (`answer`). Only a
running record needs the name held to read: whether its daemon still lives decides its answer
(`settled`).

Format: the magic `LNGE`, version 1, then 0 for a running program, 1 and the ending as
`Wire.outcomeBytes` writes it, 2 and the number of the signal that stopped the daemon, for a
session it saved, or 3, for a saved tmux pane a kill dismissed, which no program ran; or version 3,
0 and one byte of what the daemon saw (1 for a command its shell's marks say runs, 2 for new lines
in the history, 4 for a bell or a notification since the last look, and 8 times the progress its
program declared, 0 for none and 1 to 4 for ConEmu's states), for a running program whose daemon
says so; or version 4, 0, that byte and then when the ask began, in milliseconds of the host's
monotonic clock, base 256, the most significant byte first, for a running program whose daemon
says so and dated its ask (`askStart`). A reader from before saved sessions reads one as no
record, so it answers that the ending is unknown, and lists it resumable, and a reader from before
dismissals reads one as no record too. Version 2, whose byte said whether output was recent and
whether any arrived unseen, is read as no record, as a reader from before version 3 reads a
version 3 record and one from before version 4 a version 4 record, so each asks the daemon. The
record says nothing of how the shell's last command ended: that is no status, and the summary that
reads the record shows statuses alone, so what it reads is what asking would tell it
(`rowStatus_published`). -/

namespace Linger.Session

namespace Record

/-- A declared progress state's number in ConEmu's report, 0 for none. -/
def progressCode : Option Terminal.Mediation.Progress → UInt8
  | none => 0
  | some .normal => 1
  | some .error => 2
  | some .indeterminate => 3
  | some .paused => 4

/-- Back from `progressCode`; any other number is no progress. -/
def progressOfCode : UInt8 → Option Terminal.Mediation.Progress
  | 1 => some .normal
  | 2 => some .error
  | 3 => some .indeterminate
  | 4 => some .paused
  | _ => none

/-- The byte of what a daemon saw: 1 for a command running, plus 2 for new lines in the history,
plus 4 for an ask, plus 8 times the declared progress's number. -/
def seenByte (seen : Seen) : UInt8 :=
  8 * progressCode seen.progress + (if seen.running then 1 else 0) +
    (if seen.unseen then 2 else 0) +
    (if seen.asks then 4 else 0)

/-- What a daemon saw, back from `seenByte`, with no start; `none` for a byte no answer has. -/
def seenOfByte (flags : UInt8) : Option Seen :=
  if flags < 40 then
    some
      { progress := progressOfCode (flags / 8), running := flags &&& 1 != 0,
        unseen := flags &&& 2 != 0, asks := flags &&& 4 != 0 }
  else none

/-- A number's bytes, base 256, the most significant first, as few as hold it: one for a number
below 256. `bytesNat` reads them back (`bytesNat_natBytes`). -/
def natBytes (n : Nat) : List UInt8 :=
  if n < 256 then [n.toUInt8] else natBytes (n / 256) ++ [(n % 256).toUInt8]
termination_by n
decreasing_by omega

/-- The number these bytes hold, base 256, the most significant first. -/
def bytesNat (bytes : List UInt8) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- The start a daemon publishes of the ask it sees at `now`, from what it last published of its
ask, `before`: `none` for no ask, else `some` the start it gave it, itself `none` for an ask with
no start. An ask keeps its start, a new one begins `now`, and no ask has none. A daemon's image
begins as if an ask with no start stood, `some none`, so that an ask it finds standing, which
began before the image, has no start, as one that began before any attach. -/
def askStart (before : Option (Option Nat)) (asks : Bool) (now : Nat) : Option (Option Nat) :=
  if asks then some (before.getD (some now)) else none

/-- The record's bytes; `decode` reads them back (`decode_encode`). -/
def encode : Record → List UInt8
  | .running none => [0x4C, 0x4E, 0x47, 0x45, 1, 0]
  | .running (some seen) =>
    match seen.askedAt with
    | none => [0x4C, 0x4E, 0x47, 0x45, 3, 0, seenByte seen]
    | some start => [0x4C, 0x4E, 0x47, 0x45, 4, 0, seenByte seen] ++ natBytes start
  | .ended outcome => [0x4C, 0x4E, 0x47, 0x45, 1, 1] ++ Wire.outcomeBytes outcome
  | .saved signal => [0x4C, 0x4E, 0x47, 0x45, 1, 2, signal]
  | .dismissed => [0x4C, 0x4E, 0x47, 0x45, 1, 3]

/-- The record these bytes hold, or `none` for bytes no version 1, 3 or 4 record has. -/
def decode : List UInt8 → Option Record
  | [0x4C, 0x4E, 0x47, 0x45, 1, 0] => some (.running none)
  | [0x4C, 0x4E, 0x47, 0x45, 3, 0, flags] => (seenOfByte flags).map fun seen => .running (some seen)
  | 0x4C :: 0x4E :: 0x47 :: 0x45 :: 4 :: 0 :: flags :: start =>
    (seenOfByte flags).map fun seen =>
      .running (some { seen with askedAt := some (bytesNat start) })
  | [0x4C, 0x4E, 0x47, 0x45, 1, 1, kind, code] => some (.ended (Wire.readOutcome [kind, code]))
  | [0x4C, 0x4E, 0x47, 0x45, 1, 2, signal] => some (.saved signal)
  | [0x4C, 0x4E, 0x47, 0x45, 1, 3] => some .dismissed
  | _ => none

/-- What a running record says its daemon saw, for a reader that would otherwise ask the daemon:
`none` for any other record, or for bytes that are no record, which leaves the reader to ask. -/
def published (bytes : List UInt8) : Option Seen :=
  match decode bytes with
  | some (.running seen) => seen
  | _ => none

/-- What a reader holding the name learns from the name's end record file: with no file, that no
session has taken the name (`none`); from an ended record, how its program ended; from a saved
record, that a signal stopped its daemon, which saved the session, and no outcome of its
program; from a dismissed record, that a kill dismissed a saved tmux pane and nothing ended; and
from a running record, whose session gave the name up without saying how it ended,
or from bytes that are no record, that its program's ending is unknown. -/
def answer : Option (List UInt8) → Option Ending
  | none => none
  | some bytes =>
    match decode bytes with
    | some (.ended outcome) => some (.program outcome)
    | some (.saved signal) => some (.saved signal)
    | some .dismissed => some .dismissed
    | _ => some (.program .unknown)

/-- What a reader learns from the record file without holding the name: `answer`'s answer when
there is no file or the record says how the session ended, which stays true until the next
session replaces the record (`settled_answer`); `none` for a running record, or bytes that are
no record, whose answer depends on whether the session's daemon still holds the name. -/
def settled : Option (List UInt8) → Option (Option Ending)
  | none => some none
  | some bytes =>
    match decode bytes with
    | some (.ended outcome) => some (some (.program outcome))
    | some (.saved signal) => some (some (.saved signal))
    | some .dismissed => some (some .dismissed)
    | _ => none

end Record

end Linger.Session
