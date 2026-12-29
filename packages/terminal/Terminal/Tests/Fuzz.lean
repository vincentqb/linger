module

import all Terminal.Tests.Render
meta import Terminal.Tests.Render

namespace Terminal.Render.Fuzz

open Terminal.Render.Tests

def nextRand (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def frags : Array String :=
  #["A", "b", "\u6f22", "e\u0301", " ", "\r\n", "\u6f22\u0301", "\x1b[31m", "\x1b[41m", "\x1b[1;4m",
    "\x1b[7m", "\x1b[0m", "\x1b[38;5;123m", "\x1b[48;5;200m", "\x1b[38;2;10;20;30m",
    "\x1b[1;2;3;4;5;7;9m", "\x1b[1;1H", "\x1b[2;3H", "\x1b[3;5H", "\x1b[2G", "\x1b[1d",
    "\x1b[?1049h", "\x1b[?1049l", "\x1b[?47h", "\x1b[?47l", "\x1b[?1047h", "\x1b[?1048h",
    "\x1b[?1048l", "\x1b7", "\x1b8", "\x1b[s", "\x1b[u", "\x1b[2;5r", "\x1b[?6h", "\x1b[?6l",
    "\x1b[?7l", "\x1b[?7h", "\x1b[4h", "\x1b[4l", "\x1b[?25l", "\x1b[?2004h", "\x1b[?1000h",
    "\x1b[?1006h", "\x1b[?1004h", "\x1b(0", "\x1b(B", "\x1b)0", "\x0e", "\x0f", "\x1b[3g", "\x1bH",
    "\x1b[0g", "\x1b[2J", "\x1b[K", "\x1b[1J", "\x1b[2X", "\x1b]2;t\x07", "\x1b[T", "\x1b[S",
    "\x1b[L", "\x1b[M", "\x1b[3@", "\x1b[1P", "\x1b[2@", "\x1b[1@"]

def genCase (seed n : Nat) : String :=
  let rec go (s : Nat) (k : Nat) (acc : String) : String :=
    match k with
    | 0 => acc
    | k + 1 =>
      let s := nextRand s
      go s k (acc ++ frags[s % frags.size]!)
  go seed n ""

def dims : Array (Nat × Nat) := #[(1, 1), (2, 2), (4, 2), (6, 3), (10, 4)]

def failing (count : Nat) : List Nat :=
  (List.range count).filter
    (fun i =>
      let seed := nextRand (i * 7919 + 1)
      let (c, r) := dims[seed % dims.size]!
      !roundtrips (screen c r (genCase seed 6)))

example : failing 400 = [] := by native_decide

def failingDeep (count : Nat) : List Nat :=
  (List.range count).filter
    (fun i =>
      let seed := nextRand (i * 104729 + 17)
      let (c, r) := dims[seed % dims.size]!
      !roundtrips (screen c r (genCase seed 14)))

example : failingDeep 150 = [] := by native_decide

def keepsShowing (v : Vt.Vt) (later : String) : Bool :=
  let bytes := later.toUTF8.toList
  let w := (Vt.Vt.init v.colCount v.rowCount).feed (synced v)
  !v.atBoundary ||
    (List.range (v.feed bytes).rowCount).all fun y =>
      (w.feed bytes).getRow y == (v.feed bytes).getRow y

def failingLater (count : Nat) : List Nat :=
  (List.range count).filter
    (fun i =>
      let seed := nextRand (i * 7919 + 3)
      let (c, r) := dims[seed % dims.size]!
      !keepsShowing (screen c r (genCase seed 8)) (genCase (nextRand seed) 6))

example : failingLater 400 = [] := by native_decide

end Terminal.Render.Fuzz
