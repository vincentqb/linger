#!/bin/sh
set -eu

WINDOW='32 days ago'

event="${1?usage: ci-runners.sh <event_name> <ref> [<base>]}"
ref="${2?usage: ci-runners.sh <event_name> <ref> [<base>]}"
base="${3-}"

run=yes
macos=no
case "$event" in
  workflow_dispatch)
    macos=yes
    ;;
  schedule)
    commits="$(git log --since="$WINDOW" --format=%H)"
    if [ -n "$commits" ]; then
      macos=yes
    else
      run=no
    fi
    ;;
  push | pull_request)
    case "$ref" in
      refs/tags/*) macos=yes ;;
      *)
        if [ -z "$base" ] || [ "$base" = 0000000000000000000000000000000000000000 ] \
          || ! git cat-file -e "$base^{commit}" 2> /dev/null; then
          macos=yes
        else
          changed="$(git diff --name-only "$base" HEAD -- packages/os/c/shim.c lake)"
          if [ -n "$changed" ]; then
            macos=yes
          fi
        fi
        ;;
    esac
    ;;
esac

if [ "$run" = no ]; then
  printf '[]\n'
elif [ "$macos" = yes ]; then
  printf '["ubuntu-latest", "macos-latest"]\n'
else
  printf '["ubuntu-latest"]\n'
fi
