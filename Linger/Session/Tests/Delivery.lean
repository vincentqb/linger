module

public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Checkpoint
import all Terminal.CoreCode.Vt

public section

namespace Linger.Session.Tests.Delivery

open Terminal

private def largeScreen (marks : Bool := false) : Vt.Vt :=
  let cols := if marks then 1000 else 400
  let grid :=
    (Array.range 100).map fun _ =>
      (Array.range cols).map fun x =>
        ({ base := 'x', marks := if marks then List.replicate 8 '\u1AB0' else [],
           pen :=
             if marks then {}
             else
               { fg := .rgb (if x % 2 == 0 then 255 else 254) 255 255, bg := .rgb 255 255 255,
                 bold := true, dim := true, italic := true, underline := true, blink := true,
                 reverse := true, strike := true } } :
          Vt.Cell)
  { Vt.Vt.init cols 100 with
    grid, altGrid := some (grid, {}), altKept := #[] }

def acceptedScreen (marks : Bool := false) : Option Vt.Vt :=
  (Checkpoint.loadBytes
        (Checkpoint.saveBytes { vt := largeScreen marks, cwd := "", fields := [] })).map
    (·.vt)

end Linger.Session.Tests.Delivery
