module

public section

/-! # Linger.Session.Build — the build a binary is

A binary's build number is the step of linger's history it was built at, so a later step's binary
has a higher one. `info` reports it as `build`, beside `version`, `serve`'s `initialize` names it in
its `serverInfo`, `linger --version` prints it (`Commands.versionLine`), and an attach by a binary
of a higher build hands the session's daemon over to that binary before it attaches
(`Handover.plan`). `scripts/gates.sh` ties the number to the history: it is the number of the last
`step N:` commit, or of the next one while the tree holds changes to commit. It ties the first build
whose `serve` fences a control, `Serve.Remote.fencedBuild`, likewise: to the number of the step that
first wrote it, or of the next one while the tree writes it first, so that a step renumbered before
it lands carries both; and the first builds whose `send` and whose `serve` tell what a session's
daemon dropped, `Serve.Remote.sendCountBuild` and `Serve.Remote.keyCountBuild`, to the numbers of
the steps that first wrote those counts. -/

namespace Linger.Session.Build

/-- This binary's build, as `linger-build:` and its number in decimal. The number is read from
these bytes when the program runs, so the upgrade suite makes a binary of another build by
rewriting the digits in a copy of this one. -/
@[noinline]
def stamp : String := "linger-build:539"

/-- The number these ASCII decimal digits spell, most significant first: none for no bytes, or
for bytes that are not all digits. Read a byte at a time, so the kernel reads a stamp's number as
the program does. -/
def decimal (bytes : List UInt8) : Option Nat :=
  if bytes.isEmpty || !bytes.all (fun b => 0x30 ≤ b && b ≤ 0x39) then none
  else some (bytes.foldl (fun n b => 10 * n + (b.toNat - 0x30)) 0)

/-- This binary's build number, the digits of `stamp` after `linger-build:`, read from its UTF-8
bytes; 0 for a stamp whose digits are none. -/
def number : Nat := (decimal (stamp.toUTF8.toList.drop "linger-build:".length)).getD 0

end Linger.Session.Build
