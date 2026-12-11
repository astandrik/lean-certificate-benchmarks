#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
export ELAN_HOME="$root/work/elan" MATHLIB_CACHE_DIR="$root/work/mathlib-cache" XDG_CACHE_HOME="$root/work/lean-xdg"
export PATH="$ELAN_HOME/bin:$PATH"
if [ "${1-}" = --session ]; then
  shift
  export ERDOS1052_SESSION_CWD="$PWD"
  cd "$root/work/formal-conjectures"
  exec lake env python3 "$root/work/1052/lean-session.py" "$@"
fi
case "$1" in
  /*) sourcefile=$1 ;;
  *) sourcefile="$PWD/$1" ;;
esac
shift
cd "$root/work/formal-conjectures"
exec lake env lean "$@" "$sourcefile"
