module

import Input.CoreCode
meta import Input.CoreCode

/-! Byte-level fixtures exercise incremental state, including paste boundaries, as physical
events before any application binds them. Unicode validation is Lean's bounded UTF-8
conversion, not a second decoder. -/

namespace Input.Tests

def decoded (state : State) (bytes : List UInt8) : State × List Key :=
  bytes.foldl
    (fun (state, keys) byte =>
      let (next, emitted) := feed state byte
      (next, keys ++ emitted))
    (state, [])

-- These six value checks also compile against the predecessor and fail there.
#guard (feed init 0).2.length == 1

#guard (feed init 18).2.length == 1

#guard (feed init 16).2 != (feed { mode := .ss3 } 0x41).2

#guard (feed init 14).2 != (feed init 9).2

#guard (feed init 3).2 != (feed init 4).2

#guard (feed init 3).2 != (flush { mode := .escape }).2

-- All idle byte events, including C0 bytes that have no application binding.
#guard
  (List.range 256).all fun n =>
    let byte := UInt8.ofNat n
    let expected : List Key :=
      match n with
      | 8 | 127 => [.backspace]
      | 9 => [.tab]
      | 10 | 13 => [.enter]
      | 27 => []
      | _ => if n < 32 then [.control byte] else if n < 127 then [.text (Char.ofNat n)] else []
    (feed init byte).2 == expected

#guard
  (decoded init [0, 18, 21, 16, 14, 3, 4, 9, 8, 127, 13, 10]).2 ==
    [.control 0, .control 18, .control 21, .control 16, .control 14, .control 3, .control 4, .tab,
      .backspace, .backspace, .enter, .enter]

#guard
  (decoded init "\x1b[A\x1b[B\x1b[H\x1b[F\x1bOA\x1bOB\x1bOH\x1bOF".toUTF8.toList).2 ==
    [.up, .down, .home, .end, .up, .down, .home, .end]

#guard (decoded init "\x1b[1~\x1b[7~\x1b[4~\x1b[8~".toUTF8.toList).2 == [.home, .home, .end, .end]

#guard
  (decoded init "é界🙂é".toUTF8.toList).2 == [.text 'é', .text '界', .text '🙂', .text 'e', .text '́']

#guard (decoded init [0xe2, 0x82, 0x61, 0xc3, 13, 0xc3, 18]).2 == [.text 'a', .enter, .control 18]

#guard
  let (state, events) := feed init 27
  events.isEmpty && pending state && flush state == (init, [.escape]) &&
    flush (flush state).1 == (init, [])

#guard
  let pasted := (decoded init "\x1b[200~".toUTF8.toList).1
  (List.range 32).all (fun n => (feed pasted (UInt8.ofNat n)).2.isEmpty) &&
    (decoded pasted "\x1b[A\x1bOB\x1b[7~\x1b[8~".toUTF8.toList).2.isEmpty &&
    (decoded pasted "é界🙂".toUTF8.toList).2 == [.text 'é', .text '界', .text '🙂']

#guard
  ["\x1b", "\x1b[", "\x1b[20", "\x1bO"].all fun suffix =>
    let state := (decoded { paste := true } suffix.toUTF8.toList).1
    let (flushed, events) := flush state
    events.isEmpty && flushed.paste && !pending flushed &&
      (List.range 32).all (fun n => (feed flushed (UInt8.ofNat n)).2.isEmpty)

-- An end marker split by a flush, at any of its bytes, still ends the paste, and the Enter after
-- it is a key again.
#guard
  let marker := "\x1b[201~".toUTF8.toList
  (List.range 7).all fun split =>
    let held := (decoded { paste := true } (marker.take split)).1
    decoded (flush held).1 (marker.drop split ++ [13]) == (init, [.enter])

-- A mouse report is no key: an X10 left press at column 10, row 5, and a wheel step.
#guard (decoded init [0x1B, 0x5B, 0x4D, 32, 42, 37]).2 == []

#guard (decoded init [0x1B, 0x5B, 0x4D, 32 + 64, 32 + 3, 32 + 2]).2 == []

-- Private mode 1005: the column 200 as two bytes.
#guard (decoded init [0x1B, 0x5B, 0x4D, 0x20, 0xC3, 0xA8, 0x25]).2 == []

-- X10 with a column byte that leads a two-byte scalar, no continuation after it.
#guard (decoded init [0x1B, 0x5B, 0x4D, 0x20, 0xC5, 0x25]).1 == init

-- Typing goes on after a report.
#guard
  (decoded init ([0x1B, 0x5B, 0x4D, 32, 42, 37] ++ "ab".toUTF8.toList)).2 == [.text 'a', .text 'b']

-- ESC is never a value: it abandons a report cut short, and begins a sequence, after a value,
-- after a lead, which is a value of its own, and after a lead that is the last value.
#guard (decoded init [0x1B, 0x5B, 0x4D, 32, 0x1B, 0x5B, 0x41]).2 == [.up]

#guard (decoded init [0x1B, 0x5B, 0x4D, 0x20, 0xC5, 0x1B, 0x5B, 0x41]).2 == [.up]

#guard decoded init [0x1B, 0x5B, 0x4D, 0x20, 0x20, 0xC5, 0x1B, 0x5B, 0x41] == (init, [.up])

-- A C0 byte other than ESC is a value.
#guard (decoded init ([0x1B, 0x5B, 0x4D, 0x03, 0x0D, 0x09] ++ "a".toUTF8.toList)).2 == [.text 'a']

-- The end of the wait discards a report cut short.
#guard pending (decoded init [0x1B, 0x5B, 0x4D, 32]).1

#guard flush (decoded init [0x1B, 0x5B, 0x4D, 32]).1 == (init, [])

-- Inside a paste, `CSI M` and the bytes after it are pasted.
#guard (decoded { paste := true } [0x1B, 0x5B, 0x4D, 0x61]).2 == [.text 'a']

-- SGR's reports (1006, 1016), urxvt's (1015), focus reports and replies to queries are no key.
#guard
  decoded init
      ("\x1b[<0;10;5M\x1b[<0;10;5m\x1b[32;10;5M\x1b[I\x1b[O".toUTF8.toList ++
        "\x1b[?62;22c\x1b[>41;400;0c\x1b[?2004;2$y".toUTF8.toList ++
        "\x1b[?1u\x1b[>4;2m\x1b[?5;7;1R".toUTF8.toList) ==
    (init, [])

end Input.Tests
