#!/usr/bin/env bash
# Check Basalt files with con-leche (https://github.com/leanprover/con-leche),
# a checker proved consistent relative to set theory:
#
#   tools/con-leche.sh DIR FILE.lean [-I DIR]...
#
# DIR keeps con-leche's build (about 1 GB) between runs. Needs git, elan and
# a release build of `basalt` and `basalt-leanexport`. con-leche is used at a
# fixed commit, with one change: Basalt's definitions of the accelerated `Nat`
# operations are added to its pins. Its soundness theorem (`model_exists`)
# holds for any list of pins, since it checks their proofs itself.
#
# This builds con-leche's checker, not its proofs.
set -euo pipefail

COMMIT=80cb2127a8f3c8682cf2e6df4715a0b0052b3506

[ $# -ge 2 ] || { echo "usage: tools/con-leche.sh DIR FILE.lean [-I DIR]..." >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$1"
dir=$(cd "$1" && pwd)
file=$2
shift 2
bin=$root/target/release
out=$(mktemp -d)
trap '/bin/rm -rf "$out"' EXIT

if [ ! -d "$dir/con-leche/.git" ]; then
  git init -q "$dir/con-leche"
  git -C "$dir/con-leche" remote add origin https://github.com/leanprover/con-leche
fi
cd "$dir/con-leche"
[ "$(git rev-parse -q --verify HEAD || true)" = "$COMMIT" ] || {
  git fetch -q --depth 1 origin "$COMMIT"
  git checkout -q --force "$COMMIT"
}

"$bin/basalt" "$root/leanexport/Certs.lean" --export "$out/certs.export"
"$bin/basalt-leanexport" --pins "$out/certs.export" "$out/basalt.json" >/dev/null
if ! cmp -s "$out/basalt.json" pins/basalt.json; then
  /bin/cp -f "$out/basalt.json" pins/basalt.json
  git checkout -q -- ConLeche/Kernel/NatOpPins.lean
  sed -i.orig 's|^#load_natop_pins$|&\n  include_str "../../pins/basalt.json",|' ConLeche/Kernel/NatOpPins.lean
fi
grep -q 'pins/basalt.json' ConLeche/Kernel/NatOpPins.lean || { echo "the pins were not added" >&2; exit 1; }
lake build con-leche

cd "$root"
"$bin/basalt" "$@" "$file" --export "$out/file.export"
"$bin/basalt-replay" --strict "$out/file.export" | head -3
"$bin/basalt-leanexport" "$out/file.export" "$out/file.ndjson"
LEAN_STACK_SIZE_KB=1048576 "$dir/con-leche/.lake/build/bin/con-leche" "$out/file.ndjson"
