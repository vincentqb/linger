module

import Input.CoreCode
import Input.CoreCode.Encode
meta import Input.CoreCode
meta import Input.CoreCode.Encode

namespace Input.Tests

def decoded (state : State) (bytes : List UInt8) : State × List Key :=
  bytes.foldl
    (fun (state, keys) byte =>
      let (next, emitted) := feed state byte
      (next, keys ++ emitted))
    (state, [])

#guard (feed init 0).2.length == 1

#guard (feed init 18).2.length == 1

#guard (feed init 16).2 != (feed { mode := .ss3 } 0x41).2

#guard (feed init 14).2 != (feed init 9).2

#guard (feed init 3).2 != (feed init 4).2

#guard (feed init 3).2 != (flush { mode := .escape }).2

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

#guard
  let marker := "\x1b[201~".toUTF8.toList
  (List.range 7).all fun split =>
    let held := (decoded { paste := true } (marker.take split)).1
    decoded (flush held).1 (marker.drop split ++ [13]) == (init, [.enter])

#guard (decoded init [0x1B, 0x5B, 0x4D, 32, 42, 37]).2 == []

#guard (decoded init [0x1B, 0x5B, 0x4D, 32 + 64, 32 + 3, 32 + 2]).2 == []

#guard (decoded init [0x1B, 0x5B, 0x4D, 0x20, 0xC3, 0xA8, 0x25]).2 == []

#guard (decoded init [0x1B, 0x5B, 0x4D, 0x20, 0xC5, 0x25]).1 == init

#guard
  (decoded init ([0x1B, 0x5B, 0x4D, 32, 42, 37] ++ "ab".toUTF8.toList)).2 == [.text 'a', .text 'b']

#guard (decoded init [0x1B, 0x5B, 0x4D, 32, 0x1B, 0x5B, 0x41]).2 == [.up]

#guard (decoded init [0x1B, 0x5B, 0x4D, 0x20, 0xC5, 0x1B, 0x5B, 0x41]).2 == [.up]

#guard decoded init [0x1B, 0x5B, 0x4D, 0x20, 0x20, 0xC5, 0x1B, 0x5B, 0x41] == (init, [.up])

#guard (decoded init ([0x1B, 0x5B, 0x4D, 0x03, 0x0D, 0x09] ++ "a".toUTF8.toList)).2 == [.text 'a']

#guard pending (decoded init [0x1B, 0x5B, 0x4D, 32]).1

#guard flush (decoded init [0x1B, 0x5B, 0x4D, 32]).1 == (init, [])

#guard (decoded { paste := true } [0x1B, 0x5B, 0x4D, 0x61]).2 == [.text 'a']

#guard
  decoded init
      ("\x1b[<0;10;5M\x1b[<0;10;5m\x1b[32;10;5M\x1b[I\x1b[O".toUTF8.toList ++
        "\x1b[?62;22c\x1b[>41;400;0c\x1b[?2004;2$y".toUTF8.toList ++
        "\x1b[?1u\x1b[>4;2m\x1b[?5;7;1R".toUTF8.toList) ==
    (init, [])

#guard
  Event.bytes { bracketedPaste := true } (.paste "a\nb") ==
    Seq.bytes .pasteStart ++ [0x61, 0x0A, 0x62] ++ Seq.bytes .pasteEnd

#guard
  Event.bytes { bracketedPaste := true } (.paste "a\r\nb\rc\td\x01") ==
    Seq.bytes .pasteStart ++ [0x61, 0x0D, 0x0A, 0x62, 0x0D, 0x63, 0x09, 0x64, 0xE2, 0x90, 0x81] ++
      Seq.bytes .pasteEnd

#guard
  Event.bytes {} (.paste "a\nb\r\nc\rd\te\x01") ==
    [0x61, 0x0D, 0x62, 0x0D, 0x63, 0x0D, 0x64, 0x09, 0x65, 0xE2, 0x90, 0x81]

#guard Event.bytes {} (.paste "\n") == Event.bytes {} (.key .enter {})

def allMods : List Mods :=
  [false, true].flatMap fun shift =>
    [false, true].flatMap fun alt => [false, true].map fun ctrl => { shift, alt, ctrl }

def namedKeys : List Named :=
  ((List.range 0xA2).map Char.ofNat ++ ['é', '€', '😀', '�']).map .char ++
    [.enter, .tab, .backspace, .escape, .up, .down, .right, .left, .home, .end_, .pageUp, .pageDown,
      .insert, .delete] ++
    (List.finRange 12).map .f

#guard
  [({} : Modes), { appCursor := true }].all fun m =>
    allMods.all fun mods =>
      namedKeys.all fun k => encode m (.key k mods) == Event.bytes m (.key k mods)

def piece : String := "ab\r\ncd\nef\rg\x01\x1b\th\x7fé\u0085"

def pasteTexts : List String :=
  ["", "a", "\r", "\n", "\r\n", "\n\r", "\r\r\n\n", "x\r", "a\r\nb\nc\rd\te",
    "\x00\x01\x1b\x7f\u0085\u009f", "\x1b[201~after", "é€😀\r\n\t", piece]

#guard
  [({} : Modes), { bracketedPaste := true }].all fun m =>
    pasteTexts.all fun text => encode m (.paste text) == Event.bytes m (.paste text)

def mice : List Mouse :=
  [Action.press, .release, .motion].flatMap fun action =>
    [Button.left, .middle, .right, .none, .wheelUp, .wheelDown].flatMap fun button =>
      [({} : Mods), { shift := true, ctrl := true }, { alt := true }].flatMap fun mods =>
        [(0, 0), (94, 222), (222, 223), (2014, 95), (2015, 0)].flatMap fun (column, row) =>
          [none, some (7 * column, 3 * row)].map fun pixels =>
            { action, button, column, row, mods, pixels }

#guard
  [Coding.x10, .utf8, .sgr, .urxvt, .pixels].all fun coding =>
    [Tracking.normal, .any].all fun tracking =>
      mice.all fun e =>
        encode { tracking, coding } (.mouse e) == Event.bytes { tracking, coding } (.mouse e)

def long : String := String.join (List.replicate 6000 piece)

#guard long.length == 108000

#guard (encode {} (.paste long)).length == 156000

#guard (encode { bracketedPaste := true } (.paste long)).length == 162012

#guard encode {} (.paste long) == (List.replicate 6000 (encode {} (.paste piece))).flatten

end Input.Tests
