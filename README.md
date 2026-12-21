# aizelin-auction

**Français** · [English](README.en.md)

Projet 5 d'Aizelin : enchère scellée au second prix (Vickrey), un objet, prix de réserve, prouvée en Rocq. Licence [Apache-2.0](LICENSE).

## État
`spec/Auction.v` : spécification déclarative (`valid`), exécutable `clear` et preuves, sans axiome (`spec/TestAuction.v` vérifie `Print Assumptions`) :
- `clear_valid`, `clear_unique` : `clear` satisfait la spécification, qui détermine le résultat.
- `feasible`, `winner_highest` : un seul gagnant, offre de la liste ; offre maximale, la plus ancienne en cas d'égalité.
- `no_sale_iff` : pas de vente exactement quand toutes les offres sont sous la réserve.
- `price_second` : prix = max(réserve, plus haute des autres offres) ; au plus l'offre du gagnant, au moins la réserve.
- `budget` : recette du vendeur = prix ; les perdants ne paient rien ; aucun déficit.
- `truthful`, `truthful_nonneg` : offrir sa vraie valeur est une stratégie dominante, d'utilité jamais négative.

`spec/TestAuction.v` : scénarios calculés par `vm_compute` (égalités, réserve, offre unique, liste vide).

Jalon 2, implantation bedrock2 (RV32IM, sans axiome, détails dans [docs/implantation.md](docs/implantation.md)) : `auc_clear` (`src/AuctionCode.v`) balaie les offres en un passage (`auc_step`, `auc_scan`) ; `auc_clear_ok` (`proofs/AucStep.v`) : la mémoire finale contient le codage de `clear r l` (drapeau, position du gagnant, prix). 140 instructions (560 octets) ; test croisé de 6 000 enchères, RV32IM sous qemu-user ou QEMU système (`tools/auction-test`) et exécution du binaire prouvé sur le RTL (`tools/auction-rtl`).

## Modèle
Offres `(enchérisseur, montant)` en entiers naturels, dans l'ordre d'arrivée ; le gagnant est désigné par sa position dans la liste. Égalité : la première offre maximale gagne. Réserve atteinte : montant ≥ réserve.

## Compilation
Spécification et preuves : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`).

## Limites
Un objet, une offre par position (pas de collusion ni de fausses identités), pas d'engagement cryptographique des offres scellées, implantation limitée aux montants, réserve et nombre d'offres < 2^32 (détails dans [docs/implantation.md](docs/implantation.md)).

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
