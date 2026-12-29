module

import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Listing
import all Linger.Display.CoreCode.Status
import Terminal.CoreCode.Vt
meta import Linger.Display.CoreCode.Alert
meta import Linger.Display.CoreCode.Listing
meta import Terminal.CoreCode.Vt

namespace Linger.Display.Listing.Tests

def hostile : List (String × String) :=
  [("name", "x"), ("status", "idle"), ("pid", "1"), ("cmd", "vi\x1b[31m\tm\ny"),
    ("fg", "vi\x1b[31m\tm\ny"), ("description", "b\x1bc"), ("clients", "2")]

example :
    !(String.fromUTF8!
            (ByteArray.mk (humanRow {} [("name", "x"), ("cmd", "vi\u009b31m")]).toArray)).contains
        '\u009b' := by
  native_decide

example : (humanRow (layoutOf [hostile]) hostile).contains 0xEF = true := by native_decide

example : (terminalListing .plain none [hostile, hostile]).count 0x0A = 2 := by native_decide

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

def alone (width : Option Nat) (info : List (String × String)) : List Char :=
  rowText width (layoutOf [info]) info

def present : List (String × String) :=
  [("name", "work"), ("pid", "10"), ("cmd", "/bin/zsh"), ("status", "idle"), ("login", "true"),
    ("fg", "vim notes.md"), ("fgpid", "22"), ("fgdir", "/home/u/src"), ("idle", "400"),
    ("clients", "1"), ("label.owner", "me")]

example :
    String.ofList (alone none (atHome "/home/u" present)) =
      "  ⣀ work vim notes.md  ~/src  6m  +1" := by
  native_decide

example :
    String.ofList (alone none (atHome "/home/u" present ++ [("savefailed", "true")])) =
        "  ⣀ work (save failed)  vim notes.md  ~/src  6m  +1" ∧
      String.ofList
          (alone none
            (atHome "/home/u" present ++ [("savefailed", "false"), ("lastsave", "1798068073")])) =
        "  ⣀ work vim notes.md  ~/src  6m  +1" ∧
      String.ofList
          (alone none
            [("name", "w"), ("attention", "asked"), ("status", "working"),
              ("savefailed", "true")]) =
        "⚑ ⣷ w (save failed)" ∧
      String.ofList (alone none [("name", "w"), ("state", "resumable"), ("savefailed", "true")]) =
        "  ? w (resumable)  (save failed)" ∧
      String.ofList
          (alone none [("name", "w"), ("pid", "1"), ("reach", "older"), ("savefailed", "true")]) =
        "  ? w (older linger)  (save failed)" := by
  native_decide

def parser : List (String × String) :=
  [("name", "a"), ("status", "idle"), ("description", "fixing the parser")]

def reading : List (String × String) :=
  [("name", "bee"), ("status", "working"), ("description", "reading")]

def older : List (String × String) :=
  [("name", "c"), ("status", "resumable"), ("state", "resumable")]

example :
    terminalListing .plain none [parser, reading] =
        "  ⣀ a   fixing the parser\n  ⣷ bee reading\n".toUTF8.toList ∧
      terminalListing .plain none [parser ++ [("savefailed", "true")], reading, older] =
        ("  ⣀ a   (save failed)  fixing the parser\n" ++ "  ⣷ bee                reading\n" ++
            "  ~ c   (resumable)\n").toUTF8.toList := by
  native_decide

example :
    String.ofList (alone none (present ++ [("title", "notes.md - VIM - vim")])) =
        "  ⣀ work notes.md - VIM - vim  /home/u/src  6m  +1" ∧
      String.ofList (alone none (("description", "fixing the parser") :: present)) =
        "  ⣀ work fixing the parser  vim notes.md  /home/u/src  6m  +1" ∧
      String.ofList
          (alone none (("description", "fixing the parser") :: present ++ [("title", "t")])) =
        "  ⣀ work t  vim notes.md  /home/u/src  6m  +1" := by
  native_decide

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

example :
    String.ofList
        (alone none
          [("name", "work"), ("pid", "10"), ("status", "working"), ("fg", "sleep 100"),
            ("fgpid", "10"), ("fgdir", "/tmp")]) =
      "  ⣷ work sleep 100  /tmp" := by
  native_decide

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

example :
    String.ofList (alone none [("name", "w"), ("attention", "asked"), ("status", "working")]) =
        "⚑ ⣷ w" ∧
      String.ofList (alone none [("name", "w"), ("attention", "unread"), ("status", "idle")]) =
        "∙ ⣀ w" ∧
      terminalListing .colors none
          [[("name", "w"), ("attention", "asked"), ("status", "working")]] =
        "\x1b[33m⚑\x1b[0m \x1b[36m⣷\x1b[0m w\n".toUTF8.toList := by
  native_decide

example :
    [[36], [2, 39], [0]].map sgr = ["\x1b[36m", "\x1b[2;39m", "\x1b[0m"].map (·.toUTF8.toList) := by
  native_decide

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

def penOf (params : List Nat) : Terminal.Vt.Pen :=
  ((Terminal.Vt.Vt.init 2 1).feedBytes (ByteArray.mk (sgr params ++ [0x78]).toArray)).getCell 0
      0 |>.pen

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

example :
    Alert.announce 4 [("a", 5), ("c", 2)]
        [("a", some 6), ("b", some 3), ("c", some 5), ("d", some 5), ("own", some 9), ("e", none),
          ("f", some 5)]
        "own" =
      ["a", "c", "d", "f"] := by
  native_decide

def heart : String := "x❤\uFE0Fy"

example : String.ofList (cut 3 heart.toList) = "x…" ∧ cols (cut 3 heart.toList) = 2 := by
  native_decide

example :
    String.ofList (alone (some 9) [("name", "a"), ("title", heart), ("status", "idle")]) =
        "  ⣀ a x…" ∧
      cols (alone (some 9) [("name", "a"), ("title", heart), ("status", "idle")]) = 8 := by
  native_decide
