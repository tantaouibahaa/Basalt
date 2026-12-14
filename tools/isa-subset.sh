#!/bin/sh
# Print the ARM64 instruction and system-register subset an ELF executes:
# mnemonic counts, then system-register accesses. Used to scope arm64/.
# Usage: tools/isa-subset.sh path/to/elf   (needs llvm-objdump on PATH or
# OBJDUMP set; Homebrew: /opt/homebrew/opt/llvm/bin/llvm-objdump).
set -eu
elf=${1:?usage: isa-subset.sh ELF}
od=${OBJDUMP:-$(command -v llvm-objdump || echo /opt/homebrew/opt/llvm/bin/llvm-objdump)}
dis=$(mktemp)
trap 'rm -f "$dis"' EXIT
"$od" -d --no-show-raw-insn "$elf" > "$dis"
echo "# instructions: $(grep -cE '^ *[0-9a-f]+:' "$dis")"
echo "# mnemonics"
awk -F'\t' '/^ *[0-9a-f]+:/{print $2}' "$dis" | sort | uniq -c | sort -rn
echo "# system registers and maintenance operations"
awk -F'\t' '/^ *[0-9a-f]+:/ && ($2 ~ /^(mrs|msr|tlbi|sys|dc|ic|at)$/) {
    n = split($3, a, ","); r = ($2 == "mrs") ? a[2] : a[1]; gsub(/ /, "", r); print $2, r
}' "$dis" | sort | uniq -c | sort -rn
