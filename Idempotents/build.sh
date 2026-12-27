#!/bin/sh
# Build the original Lean HoTT kernel and just the library used in the paper.
set -eu
rev=8072fdf9a0b31abb9d43ab894d7a858639e20ed7
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
root=${1:-"$here/toolchain"}
mkdir -p "$root"
root=$(cd "$root" && pwd)
if [ -d "$root/lean2" ]; then
  echo "Choose a fresh build directory. This one already contains lean2." >&2
  exit 1
fi
cd "$root"
if [ -n "${LEAN2_REPO:-}" ]; then
  git -C "$LEAN2_REPO" archive --format=tar "$rev" > source.tar
else
  git init -q upstream
  git -C upstream fetch --depth 1 https://github.com/leanprover/lean2.git "$rev"
  git -C upstream archive --format=tar "$rev" > source.tar
fi
mkdir lean2
tar -xf source.tar -C lean2
printf '%s\n' "$rev" > REVISION
# New Clang versions diagnose two unused, uninstantiated LP templates.
# Delayed template parsing is confined to that utility directory.
cat > cxx <<'SH'
#!/bin/sh
case "$*" in
  */util/lp/*) exec clang++ -fdelayed-template-parsing "$@" ;;
  *) exec clang++ "$@" ;;
esac
SH
chmod +x cxx
cmake -S lean2/src -B build -DCYGWIN=0 -DCMAKE_POLICY_VERSION_MINIMUM=3.5 \
  -DTCMALLOC=OFF -DUSE_GITHASH=OFF -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_CXX_COMPILER="$root/cxx" -DPYTHON_EXECUTABLE="$(command -v python3)"
cmake --build build --target lean -j "${JOBS:-4}"
unset HLEAN_PATH
cd lean2/hott
python3 "$here/library.py"
LEAN="$root/lean2/bin/lean" sh "$here/verify.sh"
