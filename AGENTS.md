# Contributing to linger

Terminal session attachment, recovery and selection in Lean 4. The executable,
namespaces and source tree use `linger` / `Linger`; checkpoints use `LNGR` v13, and v1 to v12 still load.

## Build and verify

Always use `./lake`, including on macOS. The toolchain is pinned to v4.37.1.

```sh
./lake build
./lake build Theorems Tests
./lake lint
./lake test
```

Both builds must pass before committing. Run the full verifier for runtime
changes, deletions and changes to verification itself. Run it in the foreground:
a background shell job disables signals required by the tests. Use the default
test state directories; reserve `LINGER_TEST_DIR` for focused single-suite runs.
Compiler upgrades require the full verifier after `./lake clean`.

Install the hooks with `pip install --upgrade pre-commit` and `pre-commit install`.
For a clone previously using `.githooks`, first run
`git config --local --unset-all core.hooksPath`.
The configuration and `./lake lint` share `scripts/lint.sh`: hygiene, source
gates, workflow validation, formatting and semantic lint.
CI requires `actionlint` and `lean-fmt` on Linux.
Pre-commit temporarily shelves unstaged changes while checking the staged content.
Use `pre-commit run --all-files` to check the working tree.
Install `lean-fmt` standalone, never as a Lake dependency.
See [.github/workflows/ci.yml](.github/workflows/ci.yml) for tool installation.

CI runs at 06:17 UTC on the first of each month, on Linux and macOS, when the month
brought commits, and on manual dispatch. Pushes and pull requests do not trigger it.

`./lake test` is the full verifier, `scripts/verify.sh`: among its stages it runs the challenge
library's lint and `lake comparator` on linger and on each package, and every check of their world
claims. `./lake build` runs the library's statement step, which holds `Challenge.lean`'s headlines
to their kills and witnesses and writes `comparator.json`. `./lake script run
software_challenge/lint` is the library's lint: it counts the headlines, kills and witnesses
proved, and refuses a hole computed through `@[extern]`, `@[implemented_by]`, `unsafe` or
`partial` code, or one `main` does not reach. `./lake exe checks` runs linger's checks, and
`../../lake test` in `packages/os` the package's. `./lake exe grade <commit>` judges a commit as
the Lean Software Challenge does: it refuses one that changes an owned file, the Lake
configuration, the toolchain, `Challenge.lean` or a module of the package it imports, then
builds it in a temporary worktree and runs `lake build`, `lake lint`, `lake test` and `lake
comparator` there. Run it in the foreground, as the verifier.

## Layout

A module's role is the first component of its name that is `CoreSpec`, `CoreCode`, `WorldSpec`
or `WorldCode`, as `scripts/gates.sh` reads it, and any other module is tooling.

- `Linger/<Component>/`: `CoreSpec.lean` holds what gives headline theorems their meaning: value
  types, reference models and predicates over the program's operations, never the
  representation of a state or code that runs, and `CoreSpec/Wrong.lean` the wrong parts kills
  name. `WorldSpec.lean` holds the component's world claims. `CoreCode.lean` and `CoreCode/` hold
  its pure code, `WorldCode.lean` and `WorldCode/` its IO, and `WorldCode/Checks.lean` the checks
  of its world claims; then `Proofs/`, `Tests/` (elaboration-time unit tests) and `Suites/`
  (executable suites).
- `Linger/Os/`: the answers every command gives (`CoreSpec.lean`, `CoreCode/Answer.lean`),
  linger's environment policy, what each variable means, the modes of the directories and files
  it keeps and how it judges such a directory before it keeps anything there, one bundle,
  `Linger.Os.env`, of the spec's `Env.Policy` (`CoreCode/Env.lean`),
  and the shim's smoke tests (`Suites/Shim.lean`, `./lake exe lingertest`).
- `Linger/Target/`: session names, remote targets and the transports that reach their hosts, one
  bundle, `Linger.Target.impl`, of the spec's `Targets` (`CoreCode/Remote.lean`), and the world
  claim of transports.
- `Linger/Display/`: session status, one bundle, `Linger.Display.status`, of the spec's
  `Statuses` (`CoreCode/Status.lean`), titles and listings, one bundle, `Linger.Display.listing`,
  of the spec's `Listings` (`CoreCode/Listing.lean`), and a session's record, which
  `ls --porcelain` prints and `sessions/list` returns: its fields by key, each a flag, a count or
  text (`CoreSpec.lean`).
- `Linger/Terminal/Suites/`: live suites of the VT toolkit as linger runs it.
- `Linger/Session/`: the session machine (`CoreCode.lean`), one bundle, `Linger.Session.impl`, of
  the spec's `Machine` (`CoreCode/Machine.lean`), its effect `Driver`, one bundle,
  `Linger.Session.drive`, the `Wire` format, whose codec is one bundle, `Linger.Session.wire`,
  and a connection's `Framer`, whose framing is one bundle, `Linger.Session.framer`, of the spec's
  `Framing`, `Buf` queues, one bundle, `Linger.Session.queue`, what the daemon owes a client, its
  `Outbox`, one bundle, `Linger.Session.outbox`, of the spec's `Outbox`, a session's client, one
  bundle, `Linger.Session.attach`, of `CoreSpec/Attach.lean`'s `Attach.Machine`, `Checkpoint`s and
  end `Record`s, whose store is one bundle, `Linger.Session.store`, the command a save holds and a
  resume offers, one bundle, `Linger.Session.offer`, of `CoreSpec/Offer.lean`'s `Offers`, the
  `Handoff` a session packs into for its next worker, how a session's holder and its worker talk,
  the notes of what a round did,
  the holder's machine and a worker's start (`Hold`), four bundles, `Linger.Session.talk`,
  `Linger.Session.eventNotes`, `Linger.Session.holder` and `Linger.Session.worker`, the `Names` that
  lead to sessions' IDs, the `Claim`s of their locks and the plan that moves an older linger's
  sessions into this one's state (`Migrate`), whose directory is one bundle, `Linger.Session.names`,
  the `Sockets` a daemon listens on, and how a daemon runs its program and itself, its `Start`, its
  ending, its polls, its off-loop writes and its upgrade, one bundle, `Linger.Session.process`
  (`CoreCode/`); `WorldCode/` holds the daemon, its start, its adoption by a new image and its
  worker's start (`WorldCode/Daemon.lean`), the loop of its holder (`Daemon/Hold.lean`), of its
  worker (`Daemon/Loop.lean`) and the threads both hand calls to (`Daemon/Writers.lean`), the one
  loop of a session's client, which does what its machine says for whoever attached, `Client.run`,
  and the attach that runs it on this process's terminal, `Client.attach` (`WorldCode/Client.lean`),
  checkpoint files, state paths, keyed by ID, the names directory and the move of an older linger's
  sessions out of `/tmp` (`WorldCode/Migrate.lean`). `CoreSpec/Attach.lean`, which `CoreSpec.lean`
  imports, holds the ledger of what becomes of an attach and what its client does at each event of
  it, which `attach_goes_on` states. `CoreSpec/Hold.lean`, over `CoreSpec.lean`, holds what a
  session's holder and its worker tell each other and what each does about it, with the other six
  headlines of part 8, and `CoreSpec/Wrong/Hold.lean` their wrong parts. `CoreSpec/Laws.lean`, over
  `CoreSpec/Hold.lean`, holds the four laws a session keeps to from end to end, in the order in
  which linger gives way: its program is untouched, what is typed arrives, what is shown is true
  and nothing waits for anything less important; `Theorems/Laws.lean` proves them.
  `CoreSpec/Migrate.lean`, which `CoreSpec.lean` imports, holds what a move reads of the old place
  and the target and the plan it makes, which `state_moves_whole` states. `CoreSpec/Names.lean`,
  which `CoreSpec.lean` imports, holds how daemons and offline readers claim a session's locks and
  the names that lead to sessions' IDs, with the names directory. `CoreSpec/Values.lean`, which
  `CoreSpec.lean` imports, holds the values a session exchanges, a start's answer, how its processes
  end, the wire and the end record's bytes. `CoreSpec/Formats.lean`, over `CoreSpec.lean`, states
  that every format linger writes reads back, and reads what older lingers wrote.
  `CoreSpec/Frozen.lean` holds what older lingers wrote, byte for byte, which `formats_round_trip`
  and `names_one_to_one` state read as each meant; a new format adds its frozen reference there,
  from the build that writes it, and raises its kind's `version`. A note of what a round did is
  frozen there too, and `CoreSpec/Hold.lean` spells the words a holder and its worker talk in byte
  for byte, as `talk_frozen` states: a holder keeps to its first version while its program runs, so
  a later linger's worker reads and says those words to it.
- `Linger/Selector/`: interactive selection: `Key` bindings of the `input` package's keys and
  the `Picker`, which ranks names with the `fuzzy` package, one bundle, `Linger.Selector.impl`, of
  the spec's `Machine` (`CoreCode/Picker.lean`); `WorldCode.lean` runs the picker on a terminal.
- `Linger/Import/`: the latest tmux-resurrect save, a source linger reads and never writes: the
  `Resurrect` policy, whose import is one bundle, `Linger.Import.impl`, of the spec's `Importer`
  (`CoreCode/Resurrect.lean`), and `WorldCode.lean` reads it for `ls`, an attach and a kill.
- `Linger/App/`: the command line and the Lean API: the `Entry` route, and the typed requests
  `CoreCode/Api.lean` parses and plans, with the command table, a record's fields, each answer's
  code and the build, one bundle, `Linger.App.cli`, of the spec's `Cli` (`CoreCode/Cli.lean`);
  what the commands decide as a daemon answers them and how long they wait for one, the waits the
  spec states (`CoreSpec/Patience.lean`), one bundle, `Linger.App.client`, of the spec's
  `Client.Policy` (`CoreCode/Client.lean`), with what `ls NAME` shows of a local name
  (`CoreCode/Named.lean`); `WorldCode/Api.lean`, the Lean API, performs
  the requests and writes to no standard stream, a remote session's through its host's `serve`
  (`WorldCode/Remote.lean`), as that host's client, one bundle, `Linger.App.Serve.remote`, of the
  spec's `Serve.RemoteClient` (`CoreCode/RemoteClient.lean`), and `WorldCode.lean`, the command
  line, renders their replies; `WorldCode/Main.lean` holds `main`; `CoreCode/Serve.lean` and
  `CoreCode/Codec.lean` hold `linger serve`'s JSON-RPC connection, one bundle,
  `Linger.App.Serve.impl`, of the spec's `Serve.Machine` (`CoreCode/Serve.lean`), and its messages'
  codecs, with how it reads its lines and what it reads and writes as JSON, one bundle,
  `Linger.App.Serve.json`, of the spec's `Serve.Json` (`CoreCode/Json.lean`), what a control is to a
  session of this host and what answers it, one bundle, `Linger.App.Serve.here`, of the spec's
  `Serve.Here` (`CoreCode/Here.lean`), what it shows of a screen, one bundle,
  `Linger.App.Serve.screen`, of the spec's `Serve.Screener` (`CoreCode/Screener.lean`), of the
  screens, serve-table 2's tables and the logs of `CoreSpec/Screen.lean`, which `CoreSpec.lean`
  imports, and serve-table 2's peer, one bundle, `Linger.App.Serve.peer`, of the spec's
  `Serve.Table.Peer.Machine` (`CoreCode/Peer.lean`), and `WorldCode/Serve.lean` its executor;
  `CoreSpec/Commands.lean`, which `CoreSpec.lean` imports, states the route, the operations and
  their commands, a record's fields, the requests, and the spec's `Cli` and `Client.Policy`;
  `CoreSpec/Remote.lean`, which `CoreSpec.lean` imports, the base64 `serve` carries bytes in, a
  method's params and their JSON, JSON-RPC's request and notification, and the lines linger
  writes a host's `serve`; `CoreSpec/Serve.lean`, which `CoreSpec.lean` imports, the methods `serve`
  answers and the calls they make, the params each reads and why a call's do not read, the lines
  of its input, the sessions table, what a connection watches, the spec's `Serve.Machine`, its
  events and effects, the turns its writer takes, serve-table 2's frames and its peer, and what
  `serve` shows of a screen, with the predicates of a connection's frames and counts, over which
  `CoreSpec.lean` states `OneRequest`, `SubscriptionsExact` and `UpdatesInTurn`;
  `CoreSpec/JsonRpc.lean`, over `CoreSpec/Serve.lean`, a line's model, what each of its calls
  comes to, the requests it performs and its answers, and that a connection speaks JSON-RPC 2.0,
  `IsJsonRpc`; `CoreSpec/Wrong/Serve.lean`, which `CoreSpec/Wrong.lean` imports, `serve`'s wrong
  parts;
  `CoreSpec/Owners.lean` states where a session's fields come from, `FieldsFromOwners`, over a
  session's parts, and `CoreSpec/Session.lean` the predicates of `CoreSpec.lean` and of
  `CoreSpec/Owners.lean` that read a session of a `Session.Machine`, over its fields.
- `Challenge.lean`: the program parts headline theorems name, declared as holes, and the
  headline theorems and their kills, stated with `sorry`. It imports only `CoreSpec` and
  `WorldSpec` modules and the packages' modules, and the build writes `comparator.json` from it
  for `lake comparator`. Its library, `LingerChallenge`, and each package's, as `FuzzyChallenge`,
  are named for their package, since a workspace that requires linger holds every package's
  libraries and Lake takes two of one name for one; each has one root, the module `Challenge`,
  which the challenge library looks for. A bundle is a hole whose type is a structure, and
  `scripts/gates/fields.sh` fails with each of its fields that no headline projects, in its
  statement or in a declaration the statement reaches; a kill or a witness that projects one
  states nothing of it.
- `Linger.lean`: the session library's umbrella module.
- `Theorems/`: the headline proofs, one module for each part, a run of consecutive headlines of
  `Challenge.lean`, from `Transparency.lean` to `Views.lean`, as `scripts/gates/proofs.sh` checks,
  and the witnesses' (`Witnesses.lean`), which `Solution.lean` imports for the comparator, and
  `Coverage.lean`, which checks the pure code's `@[csimp]` replacements, lists its definitions for
  the emitter check and holds what `Verify/Coverage.lean` checks: the definitions only a gate may
  run (`gated`), and that `main` reaches each part of its bundles but those only statements read
  (`statedOnly`), so that what a headline states is what runs; the
  library names each module of `Theorems/` as a root; `Verify/`: the verifier's harness, runner and
  own suites, and `Checks.lean`, the root of the `checks` executable, which runs the checks of
  linger's world claims.
- `packages/`: Lake packages linger requires by path, each with its own `Challenge.lean`,
  solution and statement step, and laid out by role as a component is: `fuzzy`, the fuzzy
  matcher (namespace `Fuzzy`), `input`, the bounded terminal key decoder and the encoder of
  the bytes a program reads of a client's events (`Input`, `CoreCode/Encode.lean`), `terminal`,
  the VT toolkit (`Terminal`): the emulator `Vt`, `Render`, streaming `Replay`, child-facing
  `Mediation` and safe `Title` updates, and `os`, the operating system (`Os`): `WorldSpec.lean`
  holds the foreign declarations and the world claims the bounded waits, an upgrade's exec, what an
  exec takes and hands on, the pair of sockets a holder and its worker talk over, the names of
  sessions, a session's ending, the signals a daemon hears and a report of what a process listens on
  rest on, `c/shim.c` the C they bind, `WorldCode.lean` the checked surface callers use,
  `CoreCode/Wait.lean` the bounded wait, `CoreCode/Tool.lean` how long a tool it runs may take,
  `CoreCode/Write.lean` what a full write does after each attempt, `CoreCode/Listen.lean` how a
  report reads the system's socket tables, `CoreCode/Lack.lean` what a host without `/proc` keeps
  from a daemon, `CoreCode/Tail.lean` what a talk keeps of a command's standard error, and
  `WorldCode/Command.lean` the commands it runs, each on pipes whose ends it keeps and reaped by it,
  a transport's as a talk; its test driver, `oschecks` (`OsChecks.lean`), runs the checks of its
  world claims, which wait under the hang guard of `WorldCode/Checks/Guard.lean`, as linger's
  checks, suites and smoke tests do, and start a program with an environment of their own as it
  gives one (`Os.Checks.envWith`). The challenge library trusts every module outside linger's
  package, and linger's headlines may name a package's parts, which its own headlines claim. Build
  one alone with `../../lake build` in its directory; it shares linger's `.lake/packages`.
- ExactJSON ([vincentqb/exact-json](https://github.com/vincentqb/exact-json)), which linger requires
  from git, with its JSON-RPC (`ExactJSON.RPC`): every JSON text linger reads, `serve`'s lines, a
  host's replies and `ls --porcelain`, it reads as any JSON text (`Value.reader`, as `readSpec`
  states, at most `Listing.depth` deep), and every one it writes is ExactJSON's canonical text
  (`Value.render`), each of a typed value, through its `ToValue` and `FromValue`: derived for
  `Method`, the calls `serve` answers, which `Method.reader` reads saying why it refuses one as
  `Method.params` states (`Params.callWhy`), and for each method's params and results
  (`App/CoreCode/Codec.lean`), and written over `ExactJSON.Value` for a record's fields; `serve`
  answers each line as `RPC.respond` does (`respondIn`), with JSON-RPC's envelope, ids, batches and
  errors as ExactJSON writes them.
- `first/`: a package linger requires first, which declares nothing and whose build directory is
  linger's: a workspace looks for a module in its dependencies' builds, the first required last,
  before its own, and each package names its challenge `Challenge`, as linger does.
- `scripts/`: build and verification orchestration.

Components depend downward only: `Os` and `Target`; then `Display`; then `Session` and
`Selector`; then `Import`; then `App`. Packages import no component. Another project imports
linger's modules and the packages' libraries as a library, so none of them imports a challenge, a
module named `Challenge`, the headline proofs (`Theorems`) or, but the suites, the verifier
(`Verify`), as `scripts/gates.sh` checks.

Namespaces do not change; module paths gain a role component: `Linger.Session.Buf` lives in
`Linger/Session/CoreCode/Buf.lean` and `Linger.Session.Shell.Daemon` in
`Linger/Session/WorldCode/Daemon.lean`. Use ordinary `import` for implementation
dependencies; reserve `public import` for types in the public interface and
deliberate reexports. Keep proofs separate to control imports and verification, not for binary
size: Lean erases proofs regardless of file placement.

## Implementation rules

- `CoreSpec` and `CoreCode` modules are pure: `scripts/gates.sh` rejects IO, initializers and
  `dbg` there, `partial`, `unsafe` and `@[implemented_by]` everywhere and `@[extern]` outside
  `packages/os/Os/WorldSpec.lean`, and lets `CoreSpec` import only `CoreSpec`,
  `ExactJSON.Value`, ExactJSON's values and classes, `ExactJSON.Rfc8259`, RFC 8259's grammar,
  `ExactJSON.Canonical`, its canonical text, and `ExactJSON.RPC.Spec`, its JSON-RPC, `WorldSpec`
  also `WorldSpec` and `CoreCode` also `CoreCode` and the rest of ExactJSON and its JSON-RPC; the
  challenge library's lint refuses any of them in what a hole computes through. A `WorldSpec`
  module holds `@[extern] opaque` declarations and world claims and is otherwise pure, and
  `WorldCode` does the IO. Model effects as data; execute them in `WorldCode`.
- State invariants in `Challenge.lean` and the `CoreSpec` modules, and design code for
  provability.
- The owned files (`Challenge.lean`, each module of the package it imports, the `CoreSpec` and
  `WorldSpec` ones, the Lake configuration and the toolchain) say what linger claims, and `lake
  exe grade` refuses a candidate that changes one. Change them to change a claim, never to make a
  proof pass, and restate a theorem there no weaker than its source. A challenge holds only its
  imports, holes, headlines, kills and witnesses: no comments, since only statements are checked;
  `scripts/hygiene.sh` rejects any.
- Every headline in `Challenge.lean` needs a kill marked `@[kills headline]`: a theorem there
  stating the headline's negation with a wrong part in place of a hole, proved beside its
  headline in its part's module under `Theorems/`. The statement step matches a kill against its
  headline term by term, ignoring binder names and metadata, so a wrong part is a closed term of
  the hole's type as written: when a hole takes type parameters, or the elaborator would widen a
  lambda's type, name the wrong part in a `CoreSpec` module (`Offloop.eager`, `Render.escape`). A
  headline with a hypothesis about a hole also needs a witness marked `@[witness headline]`,
  `headline_applies`: that some inputs meet its hypotheses, up to the last that mentions a hole,
  stated exactly as the statement step's template prints it and proved in
  `Theorems/Witnesses.lean`, so that no headline holds only because nothing meets its hypotheses.
  Statements bind no `let` and match no pattern, whose auxiliary definitions a challenge may not
  declare.
- State each assumption about the outside world as a world claim in a `WorldSpec` module: an
  `@[expose, reducible]` `Prop` definition over the foreign behaviour it constrains, which each
  headline that rests on it takes as a hypothesis, never an axiom, so the headline holds of every
  behaviour the claim admits. Give it a check in its component's `WorldCode/Checks.lean`: a test
  marked `@[tests claim]` that observes the real behaviour on the host by running it. No program
  module imports a module of checks, the `Checks` library, a default target, builds each one, and
  the library's `SoftwareChallenge.testsMain` runs them, in linger's `checks` executable and each
  package's test driver. A module of checks takes the attribute with a private
  `meta import SoftwareChallenge.Attributes`: a public one would pass Lean's own syntax to every
  importer, where `{ id }` then reads as a singleton set.
- Every public declaration in a library needs a docstring: `lakefile.lean` enables
  `linter.missingDocs` for every library but `Verify` and the challenges, and
  `scripts/verify.sh` checks the modules under `Linger/` outside `Proofs/` and `Tests/` directly.
- State user-visible behavior, not only invariants, and bound every input-controlled
  loop or reply count in the model with a theorem (`repeatAtMost_eq_repeat`,
  `step_msg_one_reply`); `scripts/gates.sh` rejects a CSI loop that bypasses
  `Vt.repeatAtMost`.
- IO behavior is tested, not proved. A source gate stays only where neither a test nor a proof
  would see the break: a rule about the tree, a flush only a power cut would show, a race. It never
  pins the text of code whose behavior a suite or a theorem covers. Start behavioral fixes with a
  failing check and verify that new assertions detect a deliberate break; a check of a failure or
  cleanup path also asserts that the path was reached.
- A command exists only for an `Op` of `Linger/App/CoreSpec/Commands.lean`, with one spelling and
  each option one parameter of its `Api.Request`: adding one changes the owned `Op` and `Request`, a
  claim change (`commands_minimal`, `op_meaning`).
- One signal, one meaning: every signal that crosses linger's boundary means what its standard
  says, and linger gives none a meaning of its own. That covers a sequence a program writes (ECMA-48
  and the conventions Ghostty, kitty, VTE and tmux share, OSC 9, 52, 133 and 777 among them), a key
  a person presses (readline and fzf), a variable (no-color.org's NO_COLOR, `TERM=dumb`) and an exit
  status (128 + N for signal N; 124 to 127 as `timeout` and `env` use them; 130 for a cancelled
  chooser, as fzf uses it). A standard signal that reports something linger tells, such as an ending
  or a request for attention, is told as its standard means it. Where no standard covers what linger
  must say, linger's own word keeps one meaning: a status glyph or a porcelain name never takes a
  second subject.
- One view, one meaning: a view is a function of the records and of what the person did, and it
  changes only on an event that changes its meaning, never on sampling, repetition or refresh. A
  keystroke repaints only the rows it changed, a refresh does not reorder the chooser, printing or
  going quiet does not move a row, a steady redraw keeps one status, and an alert fires once per
  change into asking.
- Read SHELL, the one home (`Paths.home`: HOME where it is an absolute path, else the account's)
  for the state, remote hosts and a resume, and LINGER_NO_DETACH_KEY once,
  NO_COLOR and TERM once for each of `ls` and the chooser, and TERM once for an attach, into the
  pure policies of `Linger/Os/CoreCode/Env.lean`, read every variable that names a path through
  `Paths.readPath`, which refuses one that is not UTF-8, and run every variable the program reads
  unset and empty in a suite.
- Raw OS access belongs in the `os` package: `packages/os/Os/` and `packages/os/c/shim.c`. Every
  `@[extern]` declaration stays private in `packages/os/Os/WorldSpec.lean`, which declares nothing
  else but the world claims the waits, the exec, what an exec takes and hands on, the pair of
  sockets, the names, the ending, the signals and the report of what a process listens on rest on,
  and `packages/os/Os/WorldCode.lean`, the one module that imports all of it, wraps each one in
  `Os.Shell`: it is the surface callers use. Keep the shim to syscalls and errno. Return `-errno`
  and avoid numeric errno values in Lean. A binding that takes a pid also takes the proof
  `Os.Shell.checkPid` returns.
- Validate session names without rewriting them before paths; fuzzy matching
  belongs only in interactive selection. Freeze each poll loop's fd set.
  Compose displays through `Title.compose` and `Status.summary` in the order
  `session · application title · attention`, reserving room for attention.
- Program logic, proofs and automated suites are Lean. Python is used only by
  the external `pre-commit` framework. The C shim, build wrapper, shell verifier
  and native configuration recipes are boundaries.
- Ratchets live only in `scripts/gates.sh` and the parts it sources from `scripts/gates/`;
  exact suite counts only in `scripts/verify.sh`. Tests assert against the implementation's
  definitions. Use `scripts/` for shell orchestration; do not recreate a lowercase `tests/`.
- In `scripts/`, `Verify/` and each `Suites/`, scratch without sockets lives under
  `${TMPDIR:-/tmp}`, in Lean through `Verify.Harness.tempRoot`, `IO.FS.withTempDir` or
  `IO.FS.createTempDir`, and a directory that will hold a Unix socket lives under `/tmp`,
  through `Verify.Harness.socketRoot` or `socket_root` in `scripts/verify.sh`, since macOS's
  `TMPDIR` alone takes about 49 of a socket path's 104 bytes; `scripts/gates.sh` rejects
  any other hard-coded `/tmp` there and in the CI workflow, except in
  `Linger/Session/Suites/Paths.lean` and `Linger/Display/Suites/Overview.lean`, which
  assert product defaults. A check starts a linger, or a program that starts one, only through the
  harness's guarded starts (`Verify.Harness.spawnGuarded`, `outputGuarded`, `spawnPtyGuarded`,
  `Env.at`), which refuse one that would keep its sockets or its state outside the suites' scratch
  or in a directory that holds the developer's sessions. A check takes a lock with
  `Verify.Harness.holdLock`, lets it go, as any descriptor whose being open linger can observe, a
  listener's among them, with `closeEverywhere` and writes a program it or linger runs with
  `writeProgram`, so that linger looks only once what the check closed is closed in every process
  the suite forked meanwhile (`settle`), each of which holds a copy of the suite's descriptors
  until its exec, and asks whether a lock is held with `lockFree`, whose probe unlocks what it
  took, so that no such process keeps it; `scripts/gates.sh` reads every other line there that
  takes a lock or changes a mode.
- No `partial def`, fuel parameter or `set_option` in any Lean file (`scripts/gates.sh`):
  options come from `lakefile.lean`. Proofs add no axioms: `scripts/gates.sh` rejects an axiom
  and native evaluation (`native_decide`, `decide +native`, `bv_decide`) outside the unit tests'
  examples, and the library's lint and `lake comparator` a target that uses an axiom beyond
  `propext`, `Quot.sound` and `Classical.choice`. In comments, quote code in backticks; source
  gates skip backticked spans.

## Scope and maintenance

One daemon per session, two processes: its holder keeps the program and its terminal, gives the
program what attach and send type, on a socket of its own, the keyboard, does next to nothing else
and never changes while the program runs, and its worker does the rest and may end at any instant,
so what a session cannot lose goes to the holder before anyone sees it. No windows, tabs, splits,
shared server, process-tree restoration, retained images or terminfo negotiation. An upgrade
replaces a worker's image in place and restores nothing. Creation in a selector must be an explicit
highlighted choice. Attaching inside a session may nest; never silently switch sessions. Terminal
handback clears the title; do not introduce a title stack. Keep documentation factual and concise.

Use one writer per tree and a separate worktree for another writer. Copy into
a fresh destination. Commit verified changes as `step N: <summary>`, with N in the
build stamp of `Linger/Session/CoreCode/Build.lean`, which `scripts/gates.sh` checks;
never rewrite pushed history.

Git history holds plans, work logs and retired documentation, including paths
cited by older source comments. Do not add progress logs or continuity files.
