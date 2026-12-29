#!/bin/sh
set -eu
case $0 in
  */*) here=${0%/*} ;;
  *) here=. ;;
esac
exec nice -n 15 "${PYTHON:-python3}" -I -B "$here/src/run.py" "$@"
