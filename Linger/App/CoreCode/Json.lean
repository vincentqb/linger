module

public import Linger.App.CoreSpec.Serve
import Linger.App.CoreCode.Codec
import Linger.App.CoreCode.Serve
import ExactJSON.Solution.Read

public section

namespace Linger.App.Serve

private structure Lines where
  pending : List UInt8 := []
  size : Nat := 0
  over : Bool := false

private def Lines.push (l : Lines) (b : UInt8) : Lines × Option Received :=
  if b = 10 then ({}, some (if l.over then .overlong else .text l.pending.reverse))
  else
    if l.over then (l, none)
    else
      if l.size < lineCap then
        ({ l with
            pending := b :: l.pending, size := l.size + 1 },
          none)
      else ({ over := true }, none)

private def Lines.feed (l : Lines) (bytes : List UInt8) : Lines × List Received :=
  let (last, ended) :=
    bytes.foldl
      (fun (acc : Lines × List Received) b =>
        match acc.1.push b with
        | (next, some ended) => (next, ended :: acc.2)
        | (next, none) => (next, acc.2))
      (l, [])
  (last, ended.reverse)

private def readLine (bytes : ByteArray) : Except ExactJSON.ReadError ExactJSON.Value :=
  (ExactJSON.Value.reader Linger.Display.Listing.depth).run bytes

def json : Json where
  reader := Method.reader
  L := Lines
  start := {}
  feed := Lines.feed
  readLine := readLine
  request? := Call.request?
  result := Serve.result
  records := Serve.records

end Linger.App.Serve
