module

import Linger.App.CoreCode.Api
import Linger.App.CoreCode.Cli
import Linger.App.CoreSpec.Serve
meta import Linger.App.CoreCode.Api
meta import Linger.App.CoreCode.Cli
meta import Linger.App.CoreSpec.Serve

/-! Fixtures of the command line's spelling, as POSIX's utility syntax guidelines (XBD 12.2) state
it: every command takes `--` before its operands (guideline 10), and a session name that starts
with `-` follows it; options come before operands (guideline 9), each at most once and in its
row's order, and none takes an argument (guideline 7); a size has one spelling, its decimal;
`send` takes one text; a command line `Request.argv` writes reads back as its request, as the
chooser's do; and a `serve` call's command line, which ends its options, keeps a name that starts
with `-` a name. -/

namespace Linger.App.Tests.Cli

open Linger.App.Api

-- `--` ends the options of every command, whatever its operands begin with
#guard parse ["kill", "--", "x"] == some (.kill "x")

#guard parse ["kill", "--", "-x"] == some (.kill "-x")

#guard parse ["wait", "--", "a", "-b"] == some (.wait ["a", "-b"])

#guard parse ["serve", "--"] == some .serve

#guard parse ["start", "--", "x", "sh"] == some (.start "x" "sh" [])

-- a name that starts with `-` reads as an option before `--`, which no command takes
#guard (parse ["kill", "-x"]).isNone

#guard (parse ["start", "-x", "sh"]).isNone

#guard (parse ["rename", "a", "-b"]).isNone

#guard (parse ["ls", "a", "-b"]).isNone

#guard (parse ["start", "--"]).isNone

-- options come before operands, each at most once and in its row's order
#guard (parse ["ls", "x", "--porcelain"]).isNone

#guard parse ["ls", "--porcelain", "x"] == some (.list (.named true ["x"]))

#guard (parse ["ls", "--porcelain", "--porcelain"]).isNone

#guard (parse ["ls", "--porcelain", "-r"]).isNone

#guard (parse ["ls", "-r", "-r"]).isNone

-- `-r` takes no argument: the hosts it lists are the remotes file's
#guard (parse ["ls", "-r", "host"]).isNone

#guard (parse ["ls", "-r", "a,b"]).isNone

-- a size has one spelling, its decimal
#guard (parse ["resize", "x", "080", "24"]).isNone

#guard (parse ["resize", "x", "1_000", "24"]).isNone

-- `send` takes one text, or `-` for standard input
#guard (parse ["send", "x", "a", "b"]).isNone

#guard (parse ["send", "x"]).isNone

-- what `Request.argv` writes: `--` exactly before a name that starts with `-`
#guard (Request.kill "-x").argv == ["kill", "--", "-x"]

#guard (Request.wait ["a", "-b"]).argv == ["wait", "--", "a", "-b"]

#guard (Request.list (.named true ["a"])).argv == ["ls", "--porcelain", "a"]

#guard (Request.rename "a" "-b").argv == ["rename", "--", "a", "-b"]

-- the chooser lists and attaches with the command lines of their requests
#guard parse (Linger.App.Commands.chooserList true).toList == some (.list (.every true true))

#guard parse (Linger.App.Commands.chooserList false).toList == some (.list (.every true false))

#guard parse (Linger.App.Commands.chooserAttach "-x" true).toList == some (.attach true "-x" [])

#guard
  parse (Linger.App.Commands.chooserAttach "x@far" false).toList == some (.attach false "x@far" [])

-- `attach --` chooses a session, as `attach` does
#guard Entry.Route.of ["attach", "--"] == .selector false

#guard Entry.Route.of ["attach", "--read-only", "--"] == .selector true

-- a call of `serve` keeps a name that starts with `-` a name
#guard parse (Serve.Call.kill { name := "-x" }).words == some (.kill "-x")

#guard
  parse (Serve.Call.start { args? := none, name := "-x", program := "sh" }).words ==
    some (.start "-x" "sh" [])

#guard parse (Serve.Call.rename { name := "a", new := "-b" }).words == some (.rename "a" "-b")

end Linger.App.Tests.Cli
