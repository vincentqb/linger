module

public import Terminal.CoreCode.Vt
import Linger.Session.CoreCode.Checkpoint
import all Terminal.CoreCode.Vt

public section

namespace Linger.Session.Tests.Delivery

open Terminal

/-- Alternating truecolour and every attribute force a large, valid two-screen
repaint. The alternate screen is shown, the main one stashed and none kept, as a switch to it
leaves them. Only this test friend constructs the cells; the socket suite receives
an ordinary sealed terminal through checkpoint validation. -/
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

/-- `largeScreen marks` as a checkpoint load returns it, or `none` if loading refuses it. -/
def acceptedScreen (marks : Bool := false) : Option Vt.Vt :=
  (Checkpoint.loadBytes
        (Checkpoint.saveBytes { vt := largeScreen marks, cwd := "", fields := [] })).map
    (·.vt)

/-- A small terminal whose title holds five four-byte characters, an escape, a newline and 9,095
two-byte characters, as a checkpoint load returns it: the door drops the escape and cuts the title
at a character to `Vt.Ref.titleCap` bytes, keeping the four-byte characters and the newline, so
the title fits one slice of replay, as a title a session holds does. -/
def acceptedTitle : Option Vt.Vt :=
  let title :=
    String.ofList
      (List.replicate 5 '𝄞' ++ ['\x1b', '\n'] ++ List.replicate 4095 'α' ++ List.replicate 5000 'β')
  let vt := { Vt.Vt.init 20 5 with title }
  (Checkpoint.loadBytes (Checkpoint.saveBytes { vt, cwd := "", fields := [] })).map (·.vt)

/-- Whether `vt`'s title keeps a newline and a four-byte character, which replay must sanitize and
encode as the renderer does: what the title check holds `acceptedTitle` to. -/
def keepsNewlineAndFourByte (vt : Vt.Vt) : Bool :=
  vt.title.toList.contains '\n' && vt.title.toList.any (·.toNat > 0xFFFF)

end Linger.Session.Tests.Delivery
