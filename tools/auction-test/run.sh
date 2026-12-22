#!/bin/bash
# Usage : bash tools/auction-test/run.sh  (WSL ; python3 ; riscv64-unknown-elf-gcc + qemu-system-riscv32, sinon gcc de l'hôte)
# Prérequis : src/auction.gen.c (engendré par proofs/AuctionC.v, redirection auction_c_out).
# Sans QEMU : exécution native du même C (-DHOST), qui ne vérifie pas la sémantique RV32IM ; tools/auction-rtl/run.sh exécute
# alors le binaire RV32IM du compilateur prouvé sur le RTL.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
d=$(mktemp -d)
mkdir -p "$d/tools/auction-test" "$d/src"
cp "$root"/tools/auction-test/{crt0.S,link.ld,harness.c} "$d/tools/auction-test/"; cp "$root"/src/auction.gen.c "$d/src/"
cd "$d/tools/auction-test"
if command -v qemu-system-riscv32 > /dev/null; then
  mkdir -p stub; echo "void *memcpy(void *, const void *, unsigned long);" > stub/string.h; echo "#define static_assert _Static_assert" > stub/assert.h
  riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -Istub -Wl,-T,link.ld crt0.S harness.c -o test.elf 2>&1 | grep -v "warning: " || true
  timeout 600 qemu-system-riscv32 -machine virt -nographic -bios none -kernel test.elf -serial stdio -monitor none > got.txt
  mode="RV32IM sous QEMU"
else
  gcc -O1 -DHOST harness.c -o test.host 2>&1 | grep -v "warning: " || true
  ./test.host > got.txt
  mode="C natif, sans QEMU"
fi
python3 "$root"/tools/auction-test/ref.py > want.txt
if cmp -s got.txt want.txt; then echo "ENCHERE CROISEE : $(wc -l < got.txt) encheres identiques (bedrock2, $mode = specification)"; else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
rm -rf "$d"
