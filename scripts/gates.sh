#!/bin/sh
set -e
cd "$(dirname "$0")/.."
trap 'gates_failed=1; exit 1' TERM
trap '[ -z "${gates_failed-}" ] || exit 1' EXIT
fail() { printf 'GATE FAIL: %s\n' "$1" >&2; kill -s TERM "$$"; exit 1; }
[ "$(git ls-files -- 'scripts/gates/*' | sort)" \
  = "$(sed -n 's/^[.] \(scripts[/]gates[/].*\)$/\1/p' scripts/gates.sh | sort)" ] \
  || fail "scripts/gates.sh must source each part tracked under scripts/gates/ once, and no other"

. scripts/gates/code.sh

. scripts/gates/proofs.sh
. scripts/gates/os.sh
. scripts/gates/lake.sh

. scripts/gates/imports.sh
. scripts/gates/bundles.sh
. scripts/gates/fields.sh
. scripts/gates/layers.sh
. scripts/gates/roles.sh

. scripts/gates/vt.sh
. scripts/gates/shim.sh

. scripts/gates/session.sh
. scripts/gates/daemon.sh
. scripts/gates/program.sh

. scripts/gates/suites.sh
. scripts/gates/tree.sh
. scripts/gates/ci.sh

. scripts/gates/timers.sh
. scripts/gates/deadlines.sh
. scripts/gates/stamp.sh

printf 'gates OK\n'
