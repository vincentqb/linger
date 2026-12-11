#!/bin/sh
# scripts/gates.sh — the SOURCE-TREE gates, and the only place the ratchet numbers live: this
# file and its parts, scripts/gates/*.sh, which it sources in the order below, as one shell.
#
# The `pre-commit` hook and the full verifier both run this file through
# scripts/lint.sh, so a cap can never disagree between the hook and the gate.
#
# Every number here only ever goes DOWN without discussion. Raising one is a
# deliberate, reviewable edit, and that review is the whole point of the ratchet.
#
# Run standalone:  sh scripts/gates.sh
set -e
cd "$(dirname "$0")/.."
# fail() inside $(...) or a pipeline still stops the gates: it signals this shell. The
# EXIT trap keeps status 1 where ksh93 would report the interrupted pipeline's status.
trap 'gates_failed=1; exit 1' TERM
trap '[ -z "${gates_failed-}" ] || exit 1' EXIT
fail() { printf 'GATE FAIL: %s\n' "$1" >&2; kill -s TERM "$$"; exit 1; }
# Every part runs once: the `.` lines below name each part tracked under scripts/gates/, once.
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

. scripts/gates/resurrect.sh

. scripts/gates/selector.sh
. scripts/gates/app.sh
. scripts/gates/client.sh

. scripts/gates/vt.sh

. scripts/gates/shim.sh

. scripts/gates/runtime.sh

. scripts/gates/daemon.sh

. scripts/gates/commands.sh

. scripts/gates/session.sh

. scripts/gates/suites.sh

. scripts/gates/tree.sh

. scripts/gates/ci.sh
. scripts/gates/timers.sh
. scripts/gates/deadlines.sh
. scripts/gates/output.sh
. scripts/gates/stamp.sh

printf 'gates OK — purity, the OS and unsafe surfaces, the Vt friend set, the runtime ties, declaration citations, and the ratchets\n'
