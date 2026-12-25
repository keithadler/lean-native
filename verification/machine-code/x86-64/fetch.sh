#!/bin/bash
# Fetch the pinned model into ./port and apply the port to Lean 4.37.1.
set -euo pipefail
cd "$(dirname "$0")"
pin=3237c1496bb7566637d2bacf51c67d8c984d4e56
[ -d port ] || git clone -q https://github.com/anthropics/rattle port
git -C port checkout -q --force "$pin"
git -C port apply "$PWD/port.patch"
git -C port diff --stat
