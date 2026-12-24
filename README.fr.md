<div align="center">

# aizelin-auction

**Français** · [English](README.md)

**Une enchère sous pli au second prix, prouvée en Rocq.**<br/>
Un seul résultat possible, et miser sa vraie valeur est la meilleure stratégie. Aussi K objets à prix uniforme.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[Comment ça marche](#comment-ça-marche) · [État](#état) · [Modèle](#modèle) · [Compilation](#compilation) · [Limites](#limites)

</div>

---

## Comment ça marche

<p align="center">
  <img alt="aizelin-auction : les offres sous pli vont à une spécification au résultat prouvé unique et sincère ; le code bedrock2 est prouvé la calculer ; le binaire n'est pas couvert par les théorèmes" src="docs/img/how-it-works.fr.svg" width="640">
</p>

## État
`spec/Auction.v` : spécification déclarative (`valid`), exécutable `clear` et preuves, sans axiome (`spec/TestAuction.v` vérifie `Print Assumptions`) :
- `clear_valid`, `clear_unique` : `clear` satisfait la spécification, qui détermine le résultat.
- `feasible`, `winner_highest` : un seul gagnant, offre de la liste ; offre maximale, la plus ancienne en cas d'égalité.
- `no_sale_iff` : pas de vente exactement quand toutes les offres sont sous la réserve.
- `price_second` : prix = max(réserve, plus haute des autres offres) ; au plus l'offre du gagnant, au moins la réserve.
- `budget` : en cas de vente, la réserve ≤ recette du vendeur ≤ offre du gagnant ; sans vente, la recette est nulle. « Recette = prix » et « les perdants ne paient rien » tiennent à la définition des paiements (`payment`) : ce ne sont pas des résultats sur `clear`.
- `truthful`, `truthful_nonneg` : offrir sa vraie valeur est une stratégie dominante, d'utilité jamais négative.

`spec/TestAuction.v` : scénarios calculés par `vm_compute` (égalités, réserve, offre unique, liste vide).

Jalon 2, implantation bedrock2 (RV32IM, sans axiome, détails dans [docs/implantation.md](docs/implantation.md)) : `auc_clear` (`src/AuctionCode.v`) balaie les offres en un passage (`auc_step`, `auc_scan`) ; `auc_clear_ok` (`proofs/AucStep.v`) : la mémoire finale contient le codage de `clear r l` (drapeau, position du gagnant, prix). 140 instructions (560 octets) ; test croisé de 6 000 enchères, RV32IM sous qemu-user ou QEMU système (`tools/auction-test`) et exécution sur le RTL du binaire produit par le compilateur prouvé (`tools/auction-rtl`).

Jalon 4, prix uniforme pour K objets identiques, une unité par offre (`spec/Uniform.v`, sans axiome, `spec/TestUniform.v`) : les K meilleures offres atteignant la réserve gagnent (égalité : la plus ancienne) et paient la (K+1)-ième offre, ou la réserve si elle est plus haute.
- `uprice_clearing`, `clearing_unique`, `uprice_least_equilibrium` : le prix est le plus petit prix d'équilibre du marché à partir de la réserve (les prix d'équilibre forment en général un intervalle).
- `supply`, `no_waste` : au plus K gagnants ; s'il reste une unité, toute offre atteignant la réserve gagne.
- `winner_pays`, `loser_below` : un gagnant ne paie pas plus que son offre ; un perdant (réserve atteinte) n'a pas offert plus que le prix.
- `efficient` : la somme des offres gagnantes est maximale parmi les attributions d'au plus K unités à des offres atteignant la réserve.
- `utruthful`, `utruthful_nonneg` : pour un enchérisseur à une seule offre, la sincérité est une stratégie dominante.
- `uclear_one` : K = 1 redonne `clear`.
- Contre-exemple (`u_reduction`) : un enchérisseur qui demande deux unités gagne à réduire sa demande.

Implantation bedrock2 du prix uniforme (sans axiome) : `uni_clear` (`src/UniformCode.v`) compte le rang de chaque offre par un balayage de la liste (temps quadratique) ; `uni_clear_ok` (`proofs/UniformStep.v`) : la mémoire finale contient le prix `uprice K r l` et, pour chaque offre, le drapeau `wins K r l j`. 230 instructions (920 octets) ; test croisé de 6 000 enchères, RV32IM sous qemu-user (`tools/uniform-test`).

## Modèle
Offres `(enchérisseur, montant)` en entiers naturels, dans l'ordre d'arrivée ; le gagnant est désigné par sa position dans la liste. Égalité : la première offre maximale gagne. Réserve atteinte : montant ≥ réserve.

## Compilation
Spécification : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`). Code bedrock2 et preuves : `F=<fiat-crypto construit> bash scripts/build-impl.sh` (il fournit bedrock2, le compilateur, riscv-coq et coqutil).

## Limites
Offres traitées indépendamment (pas de collusion ni de fausses identités ; la vérité du prix uniforme suppose une seule offre par enchérisseur), pas d'engagement cryptographique des offres scellées, implantation limitée aux montants, réserve, nombres d'offres et d'unités < 2^32, théorème de correction du compilateur non instancié sur ces fonctions (le binaire n'est pas couvert par les théorèmes), binaire du prix uniforme non exécuté sur le RTL (détails dans [docs/implantation.md](docs/implantation.md)).
Les preuves ont été recompilées depuis un clone neuf pour cette version ; les essais sur émulateur (QEMU) et en simulation RTL n'ont pas été rejoués.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
