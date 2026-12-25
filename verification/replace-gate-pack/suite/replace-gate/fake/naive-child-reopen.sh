#!/bin/sh
exec /usr/bin/python3 -I -B "${0%/*}/naive_gate.py" child-reopen "$@"
