#!/bin/bash
# Exécute sur le RTL d'Aizelin (Verilator, système complet) le binaire de l'enchère produit par le compilateur prouvé de bedrock2.
# Usage : bash tools/auction-rtl/run.sh   (WSL ; riscv64-unknown-elf-gcc, verilator, python3)
# Variables : RV = dépôt principal construit (défaut ~/risc-v : system.v, scripts), GEN = Verilog régénéré avec IADDR=12
#   (défaut ~/gen12/generated-iaddr12), CODE = sortie Rocq de proofs/AuctionSize.v (auction-code.out, auction-finfo.out ;
#   défaut ~/au-impl), NEV = nombre d'enchères (défaut 6000), CYCLES = borne de simulation.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
RV=${RV:-$HOME/risc-v}; GEN=${GEN:-$HOME/gen12/generated-iaddr12}; CODE=${CODE:-$HOME/au-impl}; NEV=${NEV:-6000}; CYCLES=${CYCLES:-60000000}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
w=${W:-$HOME/auction-rtl-build}; mkdir -p "$w/obj"; cd "$w"
bs=$(tr -d '\n' < "$CODE/auction-finfo.out" | grep -o '("auc_clear", [0-9]*)' | grep -o '[0-9]*)$' | tr -d ')')
P=riscv64-unknown-elf
cp "$root"/tools/auction-rtl/{crt0.S,link.ld,harness.c} .
$P-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -mno-relax -DNEV=$NEV -DCODE_BASE=0x2000 -DAUC_CLEAR=$bs \
  -Wl,-T,link.ld crt0.S harness.c -o h.elf
$P-objcopy -O binary h.elf h.bin
python3 "$root/tools/auction-rtl/mkimg.py" h.bin "$CODE/auction-code.out" .
sym() { echo $(( 0x$($P-nm h.elf | awk -v s="$1" '$3==s{print $1}') / 4 )); }
lo=$(sym hist); hi=$(( lo + NEV / 100 + 1 )); flag=$(sym done)
if [ ! -x obj/sim ] || [ "${REBUILD:-0}" = 1 ]; then
  cp "$RV/verif/arch-test/tb.v" tb.v
  python3 "$RV/scripts/fix-system-ram.py" "$RV/deps/bedrock2/processor/integration/system.v" system.v > /dev/null
  verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE \
    --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-4}" --top-module tb -Mdir obj -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
fi
start=$(date +%s)
./obj/sim +lo=$lo +hi=$hi +flag=$flag +cycles=$CYCLES > sim.out  # le banc de $RV arrête la simulation après $CYCLES cycles
grep '^S ' sim.out | cut -c3- > got.txt
echo "simulation : $(( $(date +%s) - start )) s, $CYCLES cycles"
python3 "$root/tools/auction-test/ref.py" $NEV | python3 "$root/tools/auction-rtl/refhash.py" > want.txt
if cmp -s got.txt want.txt; then echo "RTL : $NEV encheres, condenses identiques a la specification ($(wc -l < got.txt) points de controle)"
else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
