module

import Verify.Harness
import Terminal.CoreCode.Mediation

public section

namespace Linger.Terminal.Suites.Graphics

open Verify.Harness
open Terminal.Render (escSeq)
open Terminal.Mediation (STFinal)

def stB : List UInt8 := escSeq STFinal

def apcB : List UInt8 := escSeq 0x5F

def dcsB : List UInt8 := escSeq 0x50

private def kittyBytes : List UInt8 :=
  apcB ++ "Gi=31,a=T,f=24,s=1,v=1;GFXPAYLOAD".toUTF8.toList ++ stB

private def sixelBytes : List UInt8 := dcsB ++ "q#0;2;0;0;0#0~~@@vv@@~~$".toUTF8.toList ++ stB

def kittyCmd : String :=
  "printf '\\033_Gi=31,a=T,f=24,s=1,v=1;\\107\\106\\130\\120\\101\\131\\114\\117\\101\\104\\033\\134'"

private def sixelCmd : String := "printf '\\033Pq#0;2;0;0;0#0~~@@vv@@~~$\\033\\134'"

def winchCount (path : System.FilePath) : IO Nat := do
  try
    let s ← IO.FS.readFile path
    return (s.toList.filter (· == 'W')).length
  catch _ =>
    return 0

def turnCount (path : System.FilePath) : IO Nat := do
  try
    let s ← IO.FS.readFile path
    return (s.toList.filter (· == '.')).length
  catch _ =>
    return 0

def run : IO UInt32 :=
  Env.suite "gfx" fun e => do
    let c ← e.spawn #["attach", "gfx"] 80 24
    let _ ← c.awaitFrame "the attach to gfx to draw its first frame"
    c.type (kittyCmd ++ "\r")
    let kitty ← IO.mkRef ByteArray.empty
    expect (← c.awaitText kitty (hasBytes · kittyBytes)) "kitty APC graphics pass through verbatim"
    c.type (sixelCmd ++ "\r")
    let sixel ← IO.mkRef ByteArray.empty
    expect (← c.awaitText sixel (hasBytes · sixelBytes)) "sixel DCS graphics pass through verbatim"
    c.type "echo gfx-alive-$((20+22))\r"
    let alive ← IO.mkRef ByteArray.empty
    expect (← c.awaitText alive (hasText · "gfx-alive-42"))
        "session still live after image payloads"
    expect (!has (← e.out #["capture", "--history", "gfx"]) "GFXPAYLOAD")
        "image payload does not land in the text grid"
    c.bye
    let c2 ← e.spawn #["attach", "gfx"] 80 24
    let screen ← IO.mkRef ByteArray.empty
    let _ ←
      c2.awaitText screen (hasBytes · Terminal.Render.syncEnd) (what :=
          "the restore of gfx to end its synchronized update")
    let restored ← screen.get
    expect (hasText restored "gfx-alive-42") "text screen restores after reattach"
    expect (!hasBytes restored kittyBytes)
        "images are NOT replayed on reattach (documented limitation)"
    c2.type "echo after-reattach-$((21+21))\r"
    let sane ← IO.mkRef ByteArray.empty
    expect (← c2.awaitText sane (hasText · "after-reattach-42")) "parser sane after a restore"
    c2.bye
    e.killAll #["gfx"]
    let wlog := (System.FilePath.mk e.dir) / "winch"
    let armed := s!"{wlog}.armed"
    let reporter :=
      s!"trap 'printf W >> {wlog.toString}' WINCH; : > {armed}; " ++
        s!"while :; do sleep 1 & wait; printf . >> {wlog.toString}; done\r"
    let w1 ← e.spawn #["attach", "winch"] 80 24
    let _ ← w1.awaitFrame "the attach to winch to draw its first frame"
    w1.type reporter
    let _ ← awaitPath armed
    let base ← winchCount wlog
    w1.bye
    let w2 ← e.spawn #["attach", "winch"] 80 24
    let _ ← w2.awaitFrame "the reattach to winch to draw its first frame"
    let turn ← turnCount wlog
    let turned ←
      await "the reporter's loop to turn twice since the reattach drew its first frame" do
          return (← turnCount wlog) ≥ turn + 2
    let same ← winchCount wlog
    expect (turned && same == base)
        s!"same-size reattach delivers no SIGWINCH (no redraw) ({same - base} more)"
    w2.bye
    let w3 ← e.spawn #["attach", "winch"] 100 30
    expect (← await "the reporter to log a SIGWINCH" (return (← winchCount wlog) > same))
        "reattach at a new size nudges the program (SIGWINCH)"
    w3.bye
    e.killAll #["winch"]

end Linger.Terminal.Suites.Graphics
