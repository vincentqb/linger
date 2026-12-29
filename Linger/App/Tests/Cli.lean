module

import Linger.App.CoreCode.Api
import Linger.App.CoreCode.Cli
import Linger.App.CoreSpec.Serve
meta import Linger.App.CoreCode.Api
meta import Linger.App.CoreCode.Cli
meta import Linger.App.CoreSpec.Serve

namespace Linger.App.Tests.Cli

open Linger.App.Api

#guard parse ["kill", "--", "x"] == some (.kill "x")

#guard parse ["kill", "--", "-x"] == some (.kill "-x")

#guard parse ["wait", "--", "a", "-b"] == some (.wait ["a", "-b"])

#guard parse ["serve", "--"] == some .serve

#guard parse ["start", "--", "x", "sh"] == some (.start "x" "sh" [])

#guard (parse ["kill", "-x"]).isNone

#guard (parse ["start", "-x", "sh"]).isNone

#guard (parse ["rename", "a", "-b"]).isNone

#guard (parse ["ls", "a", "-b"]).isNone

#guard (parse ["start", "--"]).isNone

#guard (parse ["ls", "x", "--porcelain"]).isNone

#guard parse ["ls", "--porcelain", "x"] == some (.list (.named true ["x"]))

#guard (parse ["ls", "--porcelain", "--porcelain"]).isNone

#guard (parse ["ls", "--porcelain", "-r"]).isNone

#guard (parse ["ls", "-r", "-r"]).isNone

#guard (parse ["ls", "-r", "host"]).isNone

#guard (parse ["ls", "-r", "a,b"]).isNone

#guard (parse ["resize", "x", "080", "24"]).isNone

#guard (parse ["resize", "x", "1_000", "24"]).isNone

#guard (parse ["send", "x", "a", "b"]).isNone

#guard (parse ["send", "x"]).isNone

#guard (Request.kill "-x").argv == ["kill", "--", "-x"]

#guard (Request.wait ["a", "-b"]).argv == ["wait", "--", "a", "-b"]

#guard (Request.list (.named true ["a"])).argv == ["ls", "--porcelain", "a"]

#guard (Request.rename "a" "-b").argv == ["rename", "--", "a", "-b"]

#guard parse (Linger.App.Commands.chooserList true).toList == some (.list (.every true true))

#guard parse (Linger.App.Commands.chooserList false).toList == some (.list (.every true false))

#guard parse (Linger.App.Commands.chooserAttach "-x" true).toList == some (.attach true "-x" [])

#guard
  parse (Linger.App.Commands.chooserAttach "x@far" false).toList == some (.attach false "x@far" [])

#guard Entry.Route.of ["attach", "--"] == .selector false

#guard Entry.Route.of ["attach", "--read-only", "--"] == .selector true

#guard parse (Serve.Call.kill { name := "-x" }).words == some (.kill "-x")

#guard
  parse (Serve.Call.start { args? := none, name := "-x", program := "sh" }).words ==
    some (.start "-x" "sh" [])

#guard parse (Serve.Call.rename { name := "a", new := "-b" }).words == some (.rename "a" "-b")

end Linger.App.Tests.Cli
