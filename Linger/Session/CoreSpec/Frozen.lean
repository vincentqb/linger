module

public section

/-! # The bytes earlier builds wrote, frozen

The bytes of what `Linger.Session.CoreSpec` states each of linger's formats reads as, of each format
that build 619, the oldest linger whose sessions this one serves, writes, as the build that wrote
each wrote it: a handoff, with the checkpoint this version's store saves of the state it loads, and
a checkpoint; the names directories the daemons of build 439 left, each file's name and its bytes,
one of them with a key that begins with `-`; a name record; and the note of what a session's clients
ask of it, as a worker says it to the session's holder. -/

namespace Linger.Session.Frozen

/-- A handoff of format 17, as the worker of linger build 607 packed it for the image an upgrade
replaced it with: the session w17, of 6×3 cells in `/usr/include`, with the connection that asked.
-/
@[expose]
def handoff17 : List UInt8 :=
  [76, 78, 71, 72, 17, 191, 1, 76, 78, 71, 82, 13, 0, 0, 0, 0, 6, 3, 3, 3, 1, 118, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 49, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 1, 118, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 50, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 118, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 51, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 3, 116, 49, 55, 0, 0, 0, 2, 51, 0, 0, 0, 0, 0, 0, 1, 16, 80, 24, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 10, 115, 116, 97, 114, 116, 101, 100, 95, 98, 121, 3, 99, 108, 105, 5, 4, 110, 97, 109,
    101, 3, 119, 49, 55, 3, 112, 105, 100, 7, 51, 51, 56, 53, 48, 53, 56, 7, 99, 114, 101, 97, 116,
    101, 100, 10, 49, 55, 57, 56, 50, 54, 51, 57, 50, 53, 3, 99, 109, 100, 80, 115, 104, 32, 45, 99,
    32, 115, 116, 116, 121, 32, 45, 101, 99, 104, 111, 59, 32, 114, 101, 97, 100, 32, 120, 59, 32,
    112, 114, 105, 110, 116, 102, 32, 39, 92, 48, 51, 51, 93, 50, 59, 116, 49, 55, 92, 48, 48, 55,
    118, 49, 92, 114, 92, 110, 118, 50, 92, 114, 92, 110, 118, 51, 39, 59, 32, 101, 120, 101, 99,
    32, 115, 108, 101, 101, 112, 32, 55, 52, 55, 52, 9, 115, 116, 97, 114, 116, 95, 100, 105, 114,
    12, 47, 117, 115, 114, 47, 105, 110, 99, 108, 117, 100, 101, 0, 1, 173, 246, 223, 136, 2, 0, 1,
    1, 0, 0, 0, 0, 1, 1, 186, 246, 223, 136, 2, 1, 183, 250, 223, 136, 2, 246, 168, 189, 217, 6, 0,
    1, 226, 205, 206, 1, 2, 5, 115, 108, 101, 101, 112, 4, 55, 52, 55, 52, 12, 47, 117, 115, 114,
    47, 105, 110, 99, 108, 117, 100, 101, 1, 0, 0, 0, 0, 0, 0, 0, 1, 245, 168, 189, 217, 6, 12, 17,
    226, 205, 206, 1, 14, 15, 3, 3, 11, 13, 1, 16, 0, 0, 0, 0, 16, 0]

/-- The checkpoint this version's store saves of the session `handoff17` holds. -/
@[expose]
def snapshot17 : List UInt8 :=
  [76, 78, 71, 82, 13, 0, 0, 0, 0, 6, 3, 3, 3, 1, 118, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 49, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 118, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 50, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    3, 1, 118, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 51, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 116, 49, 55, 0, 0,
    0, 2, 51, 12, 47, 117, 115, 114, 47, 105, 110, 99, 108, 117, 100, 101, 1, 10, 115, 116, 97, 114,
    116, 101, 100, 95, 98, 121, 3, 99, 108, 105]

/-- A checkpoint of format 13, as the daemon of linger build 595 wrote it: the session w14, of
6×3 cells in `/usr/share`, with its starter, asked at second 1798137337 since the epoch, whose
history counts five rows pushed, one a grow took back and one erasure. -/
@[expose]
def checkpoint13 : List UInt8 :=
  [76, 78, 71, 82, 13, 1, 249, 203, 181, 217, 6, 5, 1, 1, 6, 3, 3, 3, 1, 98, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 49, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1,
    98, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 50, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 3, 1, 98, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 51, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, 0, 0, 0, 3, 3, 1, 97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 50, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 97, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 51, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 32, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 3, 1, 97, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 52, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    4, 32, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 116, 49,
    52, 0, 0, 0, 18, 51, 3, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 10, 47, 117, 115, 114, 47, 115, 104,
    97, 114, 101, 1, 10, 115, 116, 97, 114, 116, 101, 100, 95, 98, 121, 3, 99, 108, 105]

/-- The names directory the daemons of linger build 439 left, each file's name and then its bytes,
of two sessions: one started as `p439` and renamed `q439`, whose entry leads its new name to the
key it started under, and then another started as `p439`, whose entry leads that key to the ID its
start gave it; and of a third, started as `r 439 ✓`, a name that is no key, whose entry's file
spells the name in hexadecimal. -/
@[expose]
def names439 : List (String × List UInt8) :=
  [("p439", [46, 98, 54, 101, 55, 102, 50, 56, 55, 101, 56, 99, 98, 52, 55, 98, 48]),
    ("q439", [112, 52, 51, 57]),
    ("=x722034333920e29c93",
      [46, 49, 97, 100, 50, 53, 56, 102, 54, 97, 49, 51, 99, 48, 49, 55, 54])]

/-- The names directory the daemons of linger build 439 left of a key that begins with `-`, each
file's name and then its bytes: a session started as `-s439` through `serve` and renamed `t439`,
and then another started as `-s439`. -/
@[expose]
def names439Dash : List (String × List UInt8) :=
  [("-s439", [46, 54, 101, 52, 98, 56, 53, 100, 100, 98, 49, 55, 100, 98, 102, 48, 99]),
    ("t439", [45, 115, 52, 51, 57])]

/-- A name record of format 1, the first, as the rename of the linger build that first wrote one
wrote it of a session it named `r ✓`, a name that is no key: the header, then the name's UTF-8. -/
@[expose]
def nameRecord1 : List UInt8 := [76, 78, 71, 78, 1, 114, 32, 226, 156, 147]

/-- The note of one message of each kind that a client sends a session, as linger build 607 writes
it for the session's holder: that of the events of `Hold.asked1`. -/
@[expose]
def note1 : List UInt8 :=
  [1, 9, 9, 0, 3, 0, 0, 0, 108, 115, 13, 1, 14, 9, 2, 8, 0, 0, 0, 132, 0, 0, 0, 43, 0, 0, 0, 1, 15,
    9, 18, 9, 0, 0, 0, 0, 80, 0, 0, 0, 24, 0, 0, 0, 1, 15, 9, 18, 9, 0, 0, 0, 1, 44, 1, 0, 0, 112,
    17, 1, 0, 1, 6, 9, 4, 0, 0, 0, 0, 1, 6, 9, 5, 0, 0, 0, 0, 1, 6, 9, 6, 0, 0, 0, 0, 1, 6, 9, 8, 0,
    0, 0, 0, 1, 6, 9, 10, 0, 0, 0, 0, 1, 6, 9, 16, 0, 0, 0, 0, 1, 12, 9, 20, 6, 0, 0, 0, 47, 98,
    105, 110, 47, 108, 1, 43, 9, 23, 37, 0, 0, 0, 0, 0, 233, 1, 2, 0, 1, 1, 0, 5, 4, 3, 3, 97, 10,
    98, 1, 1, 99, 2, 0, 0, 0, 172, 2, 2, 0, 2, 2, 3, 0, 0, 0, 1, 5, 232, 7]

end Linger.Session.Frozen
