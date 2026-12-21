#!/bin/bash
# Test croisé sous qemu-user : le C engendré (src/auction.gen.c) compilé en RV32IM, exécuté par qemu-riscv32, comparé à ref.py.
# Usage : bash tools/auction-test/run-user.sh        (WSL/Linux ; python3, riscv64-unknown-elf-gcc, qemu-riscv32 : qemu-user)
# Variables : RISCV_PREFIX (défaut riscv64-unknown-elf-), QEMU_USER (défaut qemu-riscv32), TIMEOUT (défaut 600 s).
# Prérequis : src/auction.gen.c (engendré par proofs/AuctionC.v, redirection auction_c_out).
# Différences avec run.sh : pas de machine QEMU ni d'UART, la sortie passe par l'appel système Linux write (harness.c, -DUSER_ECALL) ;
# -mno-relax, car le registre gp n'est pas initialisé sans chargeur Linux ; _start minimal, sans crt0.S ni link.ld.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cc="${RISCV_PREFIX:-riscv64-unknown-elf-}gcc"
qemu="${QEMU_USER:-qemu-riscv32}"
for t in "$cc" "$qemu" python3; do command -v "$t" > /dev/null || { echo "absent : $t" >&2; exit 2; }; done
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
mkdir -p "$d/tools/auction-test" "$d/src" "$d/stub"
cp "$root"/tools/auction-test/{harness.c,ref.py} "$d/tools/auction-test/"; cp "$root"/src/auction.gen.c "$d/src/"
echo "void *memcpy(void *, const void *, unsigned long);" > "$d/stub/string.h"; echo "#define static_assert _Static_assert" > "$d/stub/assert.h"
cd "$d/tools/auction-test"
cat > start.S <<'S'
	.globl _start
_start:
	call main
	li a0, 0
	li a7, 93
	ecall
S
"$cc" -march=rv32im_zicsr -mabi=ilp32 -O1 -mno-relax -DUSER_ECALL -ffreestanding -nostdlib -static -I"$d/stub" -Wl,-Ttext=0x10000 start.S harness.c -o test.elf 2>&1 | grep -v "warning: " || true
timeout "${TIMEOUT:-600}" "$qemu" ./test.elf > got.txt
python3 ref.py > want.txt
if cmp -s got.txt want.txt; then echo "ENCHERE CROISEE : $(wc -l < got.txt) encheres identiques (bedrock2, RV32IM sous qemu-user = specification)"; else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
