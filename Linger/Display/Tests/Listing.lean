module

import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
import all Linger.Display.CoreCode.Status
import Terminal.CoreCode.Vt
meta import Linger.Display.CoreCode.Alert
meta import Linger.Display.CoreCode.Listing
meta import Terminal.CoreCode.Vt

/-! # Listing tests — the human row is safe and forgery-proof

`Linger/Display/Proofs/Listing.lean` proves `humanRow` and `terminalListing .plain` carry no
control byte for *any* `info`. These fixtures pin concrete hostile input — the shape a remote
peer or a crafted checkpoint filename could produce. -/

namespace Linger.Display.Listing.Tests

/-- A reply carrying an ESC (SGR red), a TAB and a newline in its values, plus a
label with an ESC — the injection a hostile porcelain or a crafted checkpoint
name could attempt. -/
def hostile : List (String × String) :=
  [("name", "x"), ("status", "idle"), ("pid", "1"), ("cmd", "vi\x1b[31m\tm\ny"),
    ("fg", "vi\x1b[31m\tm\ny"), ("description", "b\x1bc"), ("clients", "2")]

-- C1 metadata is text too; selectors and listings must not emit a CSI codepoint.
example :
    !(String.fromUTF8!
            (ByteArray.mk (humanRow {} [("name", "x"), ("cmd", "vi\u009b31m")]).toArray)).contains
        '\u009b' := by
  native_decide

/-- The scrub is a *replacement*, not a deletion: the control bytes became
U+FFFD (0xEF 0xBF 0xBD), so the row still shows something happened. -/
example : (humanRow (layoutOf [hostile]) hostile).contains 0xEF = true := by native_decide

/-- One line per row: a `cmd`/label/name with an embedded newline cannot forge a
listing row. Two hostile rows → exactly two line terminators. -/
example : (terminalListing .plain none [hostile, hostile]).count 0x0A = 2 := by native_decide

/-- The empty state is its own single line. -/
example : (terminalListing .plain none []).count 0x0A = 1 := by native_decide

example :
    terminalListing .colors none [[("name", "work"), ("status", "working"), ("cmd", "vim")]] =
      "  \x1b[36m⣷\x1b[0m work vim\n".toUTF8.toList := by
  native_decide

example :
    terminalListing .colors none
        [[("name", "saved"), ("status", "resumable"), ("state", "resumable")]] =
      "  \x1b[2;39m~\x1b[0m saved (resumable)\n".toUTF8.toList := by
  native_decide

-- Under NO_COLOR a badge keeps its attributes and loses its colours: the faint stays, and a
-- colour alone leaves no style.
example :
    terminalListing .attributes none
          [[("name", "saved"), ("status", "resumable"), ("state", "resumable")]] =
        "  \x1b[2m~\x1b[0m saved (resumable)\n".toUTF8.toList ∧
      terminalListing .attributes none [[("name", "work"), ("status", "working"), ("cmd", "vim")]] =
        "  ⣷ work vim\n".toUTF8.toList := by
  native_decide

example :
    (terminalListing .colors none [hostile]).count 0x1B = 2 ∧
      (terminalListing .colors none [hostile]).count 0x0A = 1 := by
  native_decide

example : (rowPieces {} hostile).map (·.style) = [none, none, some [2, 39], none] := by
  native_decide

example : (layoutOf [[("name", "a")], [("name", "work@host")]]).nameCol = 9 := by native_decide

/-- A row alone in its view, laid out by itself. -/
def alone (width : Option Nat) (info : List (String × String)) : List Char :=
  rowText width (layoutOf [info]) info

/-- A shell session as a daemon reports it: its login shell runs `vim` in the foreground. -/
def present : List (String × String) :=
  [("name", "work"), ("pid", "10"), ("cmd", "/bin/zsh"), ("status", "idle"), ("login", "true"),
    ("fg", "vim notes.md"), ("fgpid", "22"), ("fgdir", "/home/u/src"), ("idle", "400"),
    ("clients", "1"), ("label.owner", "me")]

-- The row shows the foreground program, its directory, how long ago it printed and its watcher,
-- and neither the pid, the start command nor another field.
example :
    String.ofList (alone none (atHome "/home/u" present)) =
      "  ⣀ work vim notes.md  ~/src  6m  +1" := by
  native_decide

-- A save that failed, or one that runs late, says so after the session's state and its reach, a
-- failure before lateness; neither moves the glyphs, and a save that landed shows no age.
example :
    String.ofList
          (alone none
            (atHome "/home/u" present ++ [("savefailed", "true"), ("savelate", "true")])) =
        "  ⣀ work (save failed)  vim notes.md  ~/src  6m  +1" ∧
      String.ofList
          (alone none
            (atHome "/home/u" present ++ [("savefailed", "false"), ("savelate", "true")])) =
        "  ⣀ work (save late)  vim notes.md  ~/src  6m  +1" ∧
      String.ofList
          (alone none
            (atHome "/home/u" present ++
              [("savefailed", "false"), ("savelate", "false"), ("lastsave", "1798068073")])) =
        "  ⣀ work vim notes.md  ~/src  6m  +1" ∧
      String.ofList
          (alone none
            [("name", "w"), ("attention", "asked"), ("status", "working"),
              ("savefailed", "true")]) =
        "⚑ ⣷ w (save failed)" ∧
      String.ofList (alone none [("name", "w"), ("state", "resumable"), ("savelate", "true")]) =
        "  ? w (resumable)  (save late)" ∧
      String.ofList
          (alone none [("name", "w"), ("pid", "1"), ("reach", "older"), ("savefailed", "true")]) =
        "  ? w (older linger)  (save failed)" := by
  native_decide

-- The title outranks a description an older linger saved, which shows while the program sets
-- none, and the caption outranks the program it names: `vim` is in the title.
example :
    String.ofList (alone none (present ++ [("title", "notes.md - VIM - vim")])) =
        "  ⣀ work notes.md - VIM - vim  /home/u/src  6m  +1" ∧
      String.ofList (alone none (("description", "fixing the parser") :: present)) =
        "  ⣀ work fixing the parser  vim notes.md  /home/u/src  6m  +1" ∧
      String.ofList
          (alone none (("description", "fixing the parser") :: present ++ [("title", "t")])) =
        "  ⣀ work t  vim notes.md  /home/u/src  6m  +1" := by
  native_decide

-- A login shell at its prompt shows no program, and a title that holds its directory hides it.
example :
    String.ofList
          (alone none
            [("name", "work"), ("pid", "10"), ("status", "idle"), ("login", "true"),
              ("fg", "/bin/zsh"), ("fgpid", "10"), ("fgdir", "/home/u/src"), ("idle", "5")]) =
        "  ⣀ work /home/u/src  5s" ∧
      String.ofList
          (alone none
            [("name", "work"), ("pid", "10"), ("status", "idle"), ("login", "true"),
              ("fg", "/bin/zsh"), ("fgpid", "10"), ("fgdir", "/home/u/src"),
              ("title", "u@host: /home/u/src")]) =
        "  ⣀ work u@host: /home/u/src" := by
  native_decide

-- A program started as the session's command shows, though it is the session's own process.
example :
    String.ofList
        (alone none
          [("name", "work"), ("pid", "10"), ("status", "working"), ("fg", "sleep 100"),
            ("fgpid", "10"), ("fgdir", "/tmp")]) =
      "  ⣷ work sleep 100  /tmp" := by
  native_decide

-- A narrow terminal cuts the fields from the right, and never the glyph or the name.
example :
    String.ofList (alone (some 22) present) = "  ⣀ work vim notes.md…" ∧
      String.ofList (alone (some 3) present) = "  ⣀ work" := by
  native_decide

example : tilde "/home/u" "/home/u" = "~" ∧ tilde "/home/u" "/home/user" = "/home/user" := by
  native_decide

open Linger.Display.Status in
example :
    [.working, .unknown, .exitedOk, .exitedBad, .errored, .idle, .resumable].map style =
      [[36], [33], [32], [31], [31], [2, 39], [2, 39]] := by
  decide

-- A session that rang while it works shows both, each in its column, each styled alone.
example :
    String.ofList (alone none [("name", "w"), ("attention", "asked"), ("status", "working")]) =
        "⚑ ⣷ w" ∧
      String.ofList (alone none [("name", "w"), ("attention", "unread"), ("status", "idle")]) =
        "∙ ⣀ w" ∧
      terminalListing .colors none
          [[("name", "w"), ("attention", "asked"), ("status", "working")]] =
        "\x1b[33m⚑\x1b[0m \x1b[36m⣷\x1b[0m w\n".toUTF8.toList := by
  native_decide

-- Each style's sequence keeps the bytes the listing always wrote.
example :
    [[36], [2, 39], [0]].map sgr = ["\x1b[36m", "\x1b[2;39m", "\x1b[0m"].map (·.toUTF8.toList) := by
  native_decide

-- Without colour a paint keeps each attribute and leaves out each colour as a terminal reads the
-- parameters: a palette or direct one with its arguments, a bright one and a default one, after a
-- 38 followed by 2 alone the 38 and the 2, and after a 38 followed by neither 5 nor 2 every
-- parameter, which the terminal reads as nothing; a style left with no parameter is none, since
-- `CSI m` alone resets every attribute.
example :
    Paint.keep .attributes (some [1, 38, 5, 208, 4]) = some [1, 4] ∧
      Paint.keep .attributes (some [38, 2, 1, 2, 3, 7]) = some [7] ∧
      Paint.keep .attributes (some [91, 1]) = some [1] ∧
      Paint.keep .attributes (some [2, 39]) = some [2] ∧
      Paint.keep .attributes (some [36]) = none ∧
      Paint.keep .attributes (some [38, 2, 1]) = some [1] ∧
      Paint.keep .attributes (some [38, 7, 1]) = none ∧
      Paint.keep .plain (some [1]) = none ∧
      Paint.keep .colors (some [1, 38, 5, 208, 4]) = some [1, 38, 5, 208, 4] := by
  decide

/-- The pen of a character the terminal draws after the sequence of `params`, from its first pen:
how a terminal reads a style. -/
def penOf (params : List Nat) : Terminal.Vt.Pen :=
  ((Terminal.Vt.Vt.init 2 1).feedBytes (ByteArray.mk (sgr params ++ [0x78]).toArray)).getCell 0
      0 |>.pen

-- A terminal draws a style without its colours as it draws the style with its colours put back.
example :
    [[1, 38, 5, 208, 4], [38, 2, 1, 2, 3, 7], [91, 1], [2, 39], [36], [38, 2, 1], [38, 7, 1],
          [48, 5, 3, 31, 9], [0, 103, 22, 1], [38, 5], [7, 48, 2, 9, 9, 9, 3, 100]].all
      fun params =>
      penOf (uncolored params) ==
        { penOf params with
          fg := .default, bg := .default } := by
  native_decide

open Linger.Display.Status in
example : summary [.none, .unread, .asked, .unread, .none] = "1⚑ 2∙" := by native_decide

open Linger.Display.Status in
example : summary [.none, .none] = "" := by native_decide

open Linger.Display.Status in
example : summary (List.replicate 12 .unread) = "12∙" := by native_decide

open Linger.Display.Status in
example : attentionCounts [.unread, .none, .asked, .unread] = [(.asked, 1), (.unread, 2)] := by
  native_decide

-- A daemon older than the field `running` meant by `unseen` any output since the look, so its
-- `unseen` shows no unread mark; a current daemon's `unseen` is unread lines.
example :
    (rowStatus (.live [("pid", "1"), ("cmd", "sh"), ("unseen", "true")])).attention = .none ∧
      (rowStatus
            (.live
              [("pid", "1"), ("cmd", "sh"), ("running", "false"), ("unseen", "true")])).attention =
        .unread := by
  native_decide

-- A sample's rows carry when each one's ask began, as its end record dates it, and nothing for an
-- ask with no start; a client knows the latest ask of each session a sample lists, and lets go of
-- one it does not list.
example :
    (Alert.starts
            [rowFields "a"
                (statusFields ⟨.asked, .idle⟩ ++ Alert.startFields (some 98765432101234)),
              rowFields "b" (statusFields ⟨.asked, .idle⟩ ++ Alert.startFields none)] ==
          [("a", some 98765432101234), ("b", none)] &&
        Alert.known [("a", 5), ("gone", 9)] [("a", some 3), ("b", none), ("c", some 7)] ==
          [("a", 5), ("c", 7)]) =
      true := by
  native_decide

-- A sample tells of each ask, other than one's own, that began after the attach and after every
-- ask known of its session, and of none with no start.
example :
    Alert.announce 4 [("a", 5), ("c", 2)]
        [("a", some 6), ("b", some 3), ("c", some 5), ("d", some 5), ("own", some 9), ("e", none),
          ("f", some 5)]
        "own" =
      ["a", "c", "d", "f"] := by
  native_decide

/-- `x`, a heart, VS16 and `y`: three columns summed a character at a time, four as a terminal
draws them. -/
def heart : String := "x❤\uFE0Fy"

-- Cut to three columns, the text keeps `x` and the ellipsis, two columns: the heart would part from
-- its VS16 or overflow the room.
example : String.ofList (cut 3 heart.toList) = "x…" ∧ cols (cut 3 heart.toList) = 2 := by
  native_decide

-- `ls` within nine columns: the row of a session whose caption is the heart draws eight, where
-- measuring a character at a time kept the heart whole and drew ten.
example :
    String.ofList (alone (some 9) [("name", "a"), ("title", heart), ("status", "idle")]) =
        "  ⣀ a x…" ∧
      cols (alone (some 9) [("name", "a"), ("title", heart), ("status", "idle")]) = 8 := by
  native_decide
