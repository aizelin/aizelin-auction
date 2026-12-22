#!/bin/bash
# Code bedrock2 (src/) et preuves (proofs/)  ; WSL, switch opam riscv-verified.
# Variables : F fiat-crypto déjà construit (défaut ~/sb4/fiat : fournit bedrock2, compiler, riscv, coqutil construits),
#             ONLY="Module ..." pour ne compiler qu'une partie, WORK dossier de travail (défaut ~/au-impl).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
F=${F:-$HOME/sb4/fiat}; WORK=${WORK:-$HOME/au-impl}
export PATH="$HOME/.opam/riscv-verified/bin:$PATH" TERM=dumb
mkdir -p "$WORK" && rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/" && cd "$WORK" || { echo "ECHEC copie des sources vers $WORK"; exit 1; }
# compilation complète : aucun .vo d'une compilation précédente (avec ONLY, les .vo déjà construits sont réutilisés)
[ -n "${ONLY:-}" ] || find spec src proofs -name '*.vo*' -delete
log="$WORK/build-impl.log"; : > "$log"
B=$F/rupicola/bedrock2
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinAuction -Q src AizelinAuction -Q proofs AizelinAuction"
ALL="spec/Auction spec/AuctionImpl spec/Uniform spec/UniformImpl src/AuctionCode src/UniformCode proofs/Tactics proofs/MemAuc proofs/Loop proofs/AucStep proofs/UniformStep proofs/AuctionAssumptions proofs/AuctionSize proofs/AuctionC proofs/UniformSize proofs/UniformC"
# NOLOCK=1 : pas de verrou (modules légers : code, Tactics, MemAuc, Loop)
if [ -z "${NOLOCK:-}" ]; then exec 9>$HOME/rocq-big.lock; flock -w 3300 9 || { echo "verrou occupe"; exit 1; }; fi
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"
  ( timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-8000000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" ) 2>&1 | tee -a "$log" | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ -f "$m.vo" ] || { echo "ECHEC $m"; exit 1; }
done
python3 "$root/scripts/check-axioms.py" --log "$log" spec src proofs || { echo FAIL; exit 1; }
echo PASS
