#!/bin/bash
# Code bedrock2 (src/) et preuves (proofs/)  ; WSL, switch opam riscv-verified.
# Variables : F fiat-crypto déjà construit (défaut ~/sb4/fiat : fournit bedrock2, compiler, riscv, coqutil construits),
#             ONLY="Module ..." pour ne compiler qu'une partie, WORK dossier de travail (défaut ~/au-impl).
# Échoue si un module ne compile pas, si une source contient un Admitted, un admit ou un axiome, si un fichier .v n'est compilé
# par aucun script, ou si Print Assumptions donne un axiome non prévu (permis : extensionnalité, dans *E2E et *Witness).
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
ALL="spec/Auction spec/AuctionImpl spec/Uniform spec/UniformImpl spec/Limits spec/UniformEco src/AuctionCode src/UniformCode proofs/Tactics proofs/MemAuc proofs/Loop proofs/AucStep proofs/UniformStep proofs/AuctionAssumptions proofs/AuctionSize proofs/AuctionC proofs/UniformSize proofs/UniformC proofs/Machine proofs/Binary proofs/BinaryWitness proofs/AuctionE2E proofs/AuctionWitness proofs/UniformE2E proofs/UniformWitness proofs/UniformEcoE2E"
# NOLOCK=1 : pas de verrou (modules légers : code, Tactics, MemAuc, Loop)
if [ -z "${NOLOCK:-}" ]; then exec 9>$HOME/rocq-big.lock; flock -w 3300 9 || { echo "verrou occupe"; exit 1; }; fi
check="$root/scripts/check-rocq.py"; mkdir -p log
# tout .v, sous-dossiers compris, est dans ALL ou dans la boucle « for » de build.sh (un commentaire ne compte pas)
specs=" $(sed -n 's/^for f in \(spec\/[^;#]*\); do.*/\1/p' "$root/scripts/build.sh") "
while IFS= read -r f; do
  case " $ALL " in *" ${f%.v} "*) continue ;; esac
  case "$specs" in *" $f "*) ;; *) echo "ECHEC $f : compilé par aucun script"; exit 1 ;; esac
done < <(find spec src proofs -name '*.v' | sort)
python3 "$check" sources spec/*.v src/*.v proofs/*.v || { echo "ECHEC sources"; exit 1; }
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"; l="log/${m##*/}"
  timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-8000000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" > "$l.out" 2> "$l.err"
  rc=$?
  cat "$l.out" "$l.err" | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  cat "$l.out" >> "$log"
  [ $rc = 0 ] && [ -f "$m.vo" ] || { rm -f "$m.vo"; echo "ECHEC $m (code $rc)"; exit 1; }
  case $m in *E2E|*Witness) ax="FunctionalExtensionality.functional_extensionality_dep PropExtensionality.propositional_extensionality" ;; *) ax= ;; esac
  python3 "$check" sortie "$m.v" "$l.out" $ax || { rm -f "$m.vo"; echo "ECHEC $m"; exit 1; }
done
# second contrôle, sur les sources et le journal entier (axiomes permis : les deux extensionnalités)
python3 "$root/scripts/check-axioms.py" --permis functional_extensionality_dep --permis propositional_extensionality --log "$log" spec src proofs || { echo FAIL; exit 1; }
echo PASS
