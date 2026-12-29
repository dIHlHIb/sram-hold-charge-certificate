#!/bin/sh
set -eu
case $0 in
    */*) here=${0%/*} ;;
    *) here=. ;;
esac
exec "${PYTHON:-python3}" -I -B "$here/src/run.py" "$@"
