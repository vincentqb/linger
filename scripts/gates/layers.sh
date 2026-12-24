# What a session's daemon listens on is spelled in the os package's endpoints alone.
import_closure Linger/Session/CoreCode/Sockets.lean 'public import Os.CoreSpec;'
# The answers every command gives sit in the bottom layer and depend on nothing above it.
import_closure Linger/Os/CoreSpec.lean ''
import_closure Linger/Os/CoreCode/Answer.lean 'public import Linger.Os.CoreSpec;'
import_closure packages/os/Os/WorldSpec.lean 'public import Os.CoreSpec;'
# packages/os/Os/WorldCode.lean is the one module that sees the private bindings: the one module
# that imports all of Os.WorldSpec. Others import it plainly, for the world claim it states.
[ "$(module_imports '*.lean' | awk -F: "$IMPORT_AWK"'
    $3 ~ /import[[:space:]]+all[[:space:]]/ && import_mod($3) == "Os.WorldSpec" && !seen[$1]++ { print $1 }')" \
    = "packages/os/Os/WorldCode.lean" ] \
  || fail "a module other than packages/os/Os/WorldCode.lean imports all of Os.WorldSpec, whose bindings are private"
# `import all` transits (see the Vt friend set below), so `import all Os.WorldCode` would
# grant the private bindings it wraps: every other module imports it plainly.
shell_all="$(module_imports '*.lean' | awk -F: "$IMPORT_AWK"'
  $3 ~ /import[[:space:]]+all[[:space:]]/ && import_mod($3) == "Os.WorldCode" { print "  " $0 }')"
[ -z "$shell_all" ] || {
  printf '%s\n' "$shell_all" >&2
  fail "import all Os.WorldCode grants the private bindings of Os.WorldSpec: import it plainly"; }
import_closure packages/os/Os/WorldCode/Command.lean 'public import Os.WorldCode;import Os.CoreCode.Tail;import Os.CoreCode.Write;public import Std.Sync.Mutex;'
import_closure Linger/Import/WorldCode.lean 'public import Linger.Os.CoreSpec;public import Linger.Session.CoreSpec.Values;import Linger.Import.CoreCode.Resurrect;import Linger.Os.CoreCode.Env;import Linger.Session.CoreCode.Checkpoint;import Os.WorldCode;import Linger.Display.CoreCode.View;import Linger.Display.CoreCode.Listing;import Linger.Session.WorldCode.Paths;import Linger.Session.WorldCode.Names;import Linger.Session.WorldCode.Resume;import Linger.Session.WorldCode.Record;import Linger.Session.WorldCode.Inventory;import Os.WorldCode.Command;'
import_closure Linger/Selector/WorldCode.lean \
  'public import Linger.Selector.CoreSpec;public import Linger.Os.CoreSpec;import Linger.Selector.CoreCode.Picker;import Os.WorldCode;import Terminal.CoreCode.Title;import Os.WorldCode.Command;import Linger.Display.CoreCode.Listing;import Std.Data.HashMap.Basic;import Linger.Display.CoreCode.Status;import Input.CoreCode;import Linger.Os.CoreCode.Env;'
import_closure Linger/App/WorldCode/Main.lean \
  'import Linger.App.WorldCode;import Linger.App.WorldCode.Serve;import Linger.App.CoreCode.Cli;import Linger.Selector.WorldCode;import Linger.Import.WorldCode;import Linger.Session.WorldCode.Migrate;import Linger.Session.WorldCode.Names;import Linger.Session.WorldCode.Paths;import Os.WorldCode;'
# `lean_lib Linger` builds the umbrella's closure, so this list is what `./lake build`
# checks of the session library.
import_closure Linger.lean "$(printf 'public import %s;' Linger.Session.CoreCode.Buf \
  Linger.Session.CoreCode.Wire Terminal.CoreCode.Vt Linger.Target.CoreCode.Name \
  Linger.Session.CoreCode Linger.Session.CoreCode.Driver Linger.Session.CoreCode.Checkpoint \
  Linger.Target.CoreCode.Remote Linger.Display.CoreCode.Listing Linger.Display.CoreCode.Status \
  Linger.Display.CoreCode.Title Linger.Display.CoreCode.View Linger.Os.CoreCode.Env \
  Linger.Session.WorldCode.Paths Linger.Session.WorldCode.Daemon Linger.Session.WorldCode.Client \
  Linger.Session.WorldCode.Inventory Linger.App.CoreCode.Commands Linger.App.WorldCode \
  Linger.Session.WorldCode.Resume)"
module_imports ':(glob)Linger/Session/*.lean' 'Linger/Session/CoreCode/*' 'Linger/Session/WorldCode/*' \
    packages/os/Os/WorldCode/Command.lean Linger/App/WorldCode.lean Linger/App/WorldCode/Api.lean Linger/App/WorldCode/Remote.lean packages/os/Os/WorldSpec.lean packages/os/Os/WorldCode.lean \
    Linger/Os/CoreCode/Env.lean Linger/Target/CoreCode/Name.lean Linger/Target/CoreCode/Remote.lean Linger/Display/CoreCode/Status.lean \
    Linger/Display/CoreCode/Title.lean Linger/Display/CoreCode/Listing.lean packages/terminal/Terminal/CoreCode/Vt.lean \
    packages/terminal/Terminal/CoreCode/Render.lean packages/terminal/Terminal/CoreCode/Mediation.lean packages/terminal/Terminal/CoreCode/Title.lean \
    packages/terminal/Terminal/CoreCode/Replay.lean packages/terminal/Terminal/CoreCode/Parser.lean Linger.lean \
| awk -F: "$IMPORT_AWK"'
  { mod = import_mod($3)
    if (mod !~ /^(Linger[.](Session|Os|Target|Display)[.][[:alnum:]_.]+|Terminal[.][[:alnum:]_.]+|Input[.](CoreSpec|CoreCode[.]Encode)|Os[.][[:alnum:]_.]+|Linger[.]App[.](WorldCode([.](Api|Remote))?|CoreSpec|CoreCode[.](Cli|Client|Commands|Fields|Wait|Kill|Recovery|Capture|Api|Handover|Serve|Codec|RemoteClient))|ExactJSON[.](Codec|Value|Solution[.](Read|Render))|Std[.](Async[.](System|Signal)|Sync[.]Mutex))$/ \
        && mod != "SoftwareChallenge.Attributes") {
      print "  " $0; bad = 1
    }
  }
  END { exit bad }' >&2 || fail "the session library imports outside its declared closure"

# Components depend downward only, as AGENTS.md's layout lists them: a module imports
# modules of its own component or of a lower layer, never a peer's or a higher one's.
# Suites run the composed program and may import any component. A component this table
# does not name fails, so a new one has to be placed before it can import anything.
component_layers='Os:0 Target:0 Display:1 Session:2 Selector:2 Import:3 App:4'
layer_bad="$(module_imports 'Linger/*' ':!Linger/*/Suites/*' \
| awk -F: -v layers="$component_layers" "$IMPORT_AWK"'
  BEGIN { n = split(layers, L, " ")
          for (i = 1; i <= n; i++) { split(L[i], kv, ":"); rank[kv[1]] = kv[2] } }
  { src = $1; sub(/^Linger[/]/, "", src); sub(/[/.].*/, "", src)
    mod = import_mod($3)
    if (mod !~ /^Linger[.][A-Za-z]/) next
    dst = mod; sub(/^Linger[.]/, "", dst); sub(/[.].*/, "", dst)
    if (!(src in rank) || !(dst in rank)) { print "  unplaced component: " $1 ": " $3; next }
    if (dst != src && rank[dst] >= rank[src]) print "  " $1 ": " $3 }')"
[ -z "$layer_bad" ] || {
  printf '%s\n' "$layer_bad" >&2
  fail "a component imports a peer or a higher layer (layers: $component_layers)"; }
