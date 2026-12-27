> **Ce projet a déménagé** dans [aizelin-modules/auction](https://github.com/aizelin/aizelin-modules/tree/main/auction). Ce dépôt est archivé.

<div align="center">

# aizelin-auction

**Français** · [English](README.md)

**Une enchère sous pli au second prix, prouvée en Rocq.**<br/>
Un seul résultat possible, et miser sa vraie valeur est la meilleure stratégie. Aussi K objets à prix uniforme.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[Comment ça marche](#comment-ça-marche) · [État](#état) · [Code machine](#code-machine-rv32im) · [Modèle](#modèle) · [Compilation](#compilation) · [Limites](#limites)

</div>

---

## Comment ça marche

<p align="center">
  <img alt="aizelin-auction : les offres sous pli vont à une spécification au résultat prouvé unique et sincère ; le code bedrock2 est prouvé la calculer ; le binaire RV32IM issu du compilateur prouvé est prouvé sur la machine modèle de riscv-coq ; le matériel, le chargement et le code appelant ne sont pas couverts" src="docs/img/how-it-works.fr.svg" width="640">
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
- `earlier_wins` : départage par ancienneté ; si une offre gagne, toute offre antérieure au moins égale gagne aussi.
- `efficient` : la somme des offres gagnantes est maximale parmi les attributions d'au plus K unités à des offres atteignant la réserve.
- `utruthful`, `utruthful_nonneg` : pour un enchérisseur à une seule offre, la sincérité est une stratégie dominante.
- `uclear_one` : K = 1 redonne `clear`.
- Contre-exemple (`u_reduction`) : un enchérisseur qui demande deux unités gagne à réduire sa demande.

Implantation bedrock2 du prix uniforme (sans axiome) : `uni_clear` (`src/UniformCode.v`) compte le rang de chaque offre par un balayage de la liste (temps quadratique) ; `uni_clear_ok` (`proofs/UniformStep.v`) : la mémoire finale contient le prix `uprice K r l` et, pour chaque offre, le drapeau `wins K r l j`. 230 instructions (920 octets) ; test croisé de 6 000 enchères, RV32IM sous qemu-user (`tools/uniform-test`).

## Code machine (RV32IM)
Composition du théorème de correction du compilateur prouvé de bedrock2 avec les preuves ci-dessus. Le binaire calculé par le compilateur, appelé à son point d'entrée et exécuté par la sémantique riscv-coq (`Run.run1 RV32IM`), revient à l'appelant après un nombre fini de pas sans échec ; la mémoire hors sortie et pile est inchangée.

| Théorème | Binaire | Résultat en mémoire |
|---|---|---|
| `auc_clear_binary` (`proofs/AuctionE2E.v`) | 560 octets, entrée à 332, pile 27 mots | `st` = codage de `clear rr l`, qui vérifie `valid` |
| `uni_clear_binary` (`proofs/UniformE2E.v`) | 920 octets, entrée à 660, pile 57 mots | `st + 4` = `uprice K rr l` (prix d'équilibre), `out` = un drapeau `wins` par offre |

Hypothèses : binaire, pile, offres, sorties et reste de la mémoire disjoints ; code exécutable à une adresse multiple de 4 ; pile d'au moins la taille indiquée, multiple de 4 octets ; registres selon l'ABI (arguments dans `a0`…, `sp`, adresse de retour dans `ra`, multiple de 4) ; les 31 registres définis ; nombre d'offres, réserve, unités, enchérisseurs et montants < 2^32. Elles sont satisfiables : `proofs/AuctionWitness.v` et `proofs/UniformWitness.v` construisent l'état initial pour toute liste d'au plus 2^20 offres et, sur une liste de trois offres, exécutent le binaire par calcul (`run_to`), sans le théorème. Axiomes (`Print Assumptions`, hérités de bedrock2) : `propositional_extensionality`, `functional_extensionality_dep`.

## Modèle
Offres `(enchérisseur, montant)` en entiers naturels, dans l'ordre d'arrivée ; le gagnant est désigné par sa position dans la liste. Égalité : la première offre maximale gagne. Réserve atteinte : montant ≥ réserve.

## Compilation
Spécification : `bash scripts/build.sh` (Rocq 9.2, switch opam `riscv-verified`, sous `scripts/rocq-guard.py`). Code bedrock2 et preuves : `F=<fiat-crypto construit> bash scripts/build-impl.sh` (il fournit bedrock2, le compilateur, riscv-coq et coqutil).

## Limites
Limites économiques, énoncées et prouvées dans `spec/Limits.v` (sans axiome ; contre-exemples calculés par `vm_compute`) :
- **Plusieurs offres** : au prix uniforme, la sincérité n'est pas dominante pour un enchérisseur à deux offres (`multi_bid_not_truthful`). Deux unités valant 10 chacune, face à une offre de 8 : sincère, il gagne 4 ; en ramenant sa seconde offre à 0, il gagne 10 (`demand_reduction`).
- **Fausses identités** : pour une demande d'une unité, elles ne rapportent jamais plus qu'une offre sincère unique, au prix uniforme (`false_names_useless`) comme au second prix (`false_names_useless_clear`). Pour plusieurs unités, elles équivalent à plusieurs offres sous un seul nom (`names_irrelevant`), donc la réduction de demande reste possible (`false_name_two_units`). Le vendeur peut faire monter le prix par une fausse offre (`seller_shill`).
- **Collusion** : possible. Au second prix, avec un versement entre deux enchérisseurs (`collusion_second_price`) ; au prix uniforme, sans versement, si chacun demande deux unités (`collusion_uniform`). À une offre par membre et sans versement, si la liste garde sa longueur et si les offres des non-membres restent inchangées à leur position, aucune coalition ne fait strictement gagner tous ses membres (`no_strict_collusion`). `no_strict_coalition` (`spec/UniformEco.v`) étend ce résultat au retrait, à l'ajout et au déplacement d'offres et aux fausses identités de la coalition, si chaque membre ne veut qu'une unité ; les non-membres peuvent faire plusieurs offres, dans un ordre quelconque, mais qui restent les mêmes. La situation de référence est celle où chaque membre présent dans la liste y fait une seule offre, sincère. Un gain strict pour un membre, sans perte pour un autre, reste possible (`coalition_weak_gain`).
- **Garanties au prix uniforme** : la recette vaut au moins la réserve par unité vendue et au plus la somme des offres gagnantes (`urevenue_bounds`) ; l'auteur d'une offre sincère ne préfère le sort d'aucune autre offre (`envy_free`).

Autres propriétés du prix uniforme (`spec/UniformEco.v`, sans axiome) :
- `units_sold` : le nombre d'unités vendues est le plus petit de K et du nombre d'offres atteignant la réserve.
- `win_monotone`, `critical_price` : augmenter une offre gagnante la laisse gagnante ; une offre gagne au-dessus d'un seuil fixé par les seules autres offres, perd au-dessous (à égalité, l'ancienneté décide), et ce seuil est le prix payé (K > 0).
- `winner_bid_irrelevant` : tant qu'une offre gagne, son montant ne change ni le prix ni les autres gagnants (au second prix : `clear_raise_winner`). Un perdant, lui, peut faire monter le prix (`loser_moves_price`).
- `uprice_mono`, `urevenue_mono` : le prix croît avec les offres et la réserve et décroît avec K ; à K et réserve fixés, augmenter ou ajouter une offre ne baisse jamais la recette (`raise_bids`, `extra_bid`). La recette n'est monotone ni en K ni en la réserve (`revenue_not_monotone`).
- `last_winner_price_not_truthful` : au prix de la dernière offre gagnante, au lieu de la première perdante, la sincérité ne serait plus dominante.

Les théorèmes de `spec/Limits.v` et de `spec/UniformEco.v` portent sur la spécification (`uclear`, `clear`), avec des entiers non bornés. Ils valent pour les sorties du code par `uni_clear_ok` et `uni_clear_binary` (prix `uprice`, drapeaux `wins`), et par `auc_clear_ok` et `auc_clear_binary` pour `clear`, sous les hypothèses de ces théorèmes et pour chaque enchère comparée. Deux énoncés composés sont prouvés sur les sorties du binaire du prix uniforme (`proofs/UniformEcoE2E.v`, mêmes axiomes que `uni_clear_binary`) : augmenter une offre gagnante laisse son drapeau à 1 (`uni_binary_win_monotone`) ; à K et réserve fixés, la recette lue dans les sorties (prix fois nombre de drapeaux à 1) ne baisse pas quand on augmente ou ajoute des offres (`uni_binary_revenue_monotone`). Les autres n'ont pas d'énoncé composé.

Autres limites : pas d'engagement cryptographique des offres scellées, implantation limitée aux montants, réserve, nombres d'offres et d'unités < 2^32, théorèmes sur le binaire énoncés pour la machine riscv-coq (mémoire plate, sans privilèges ni interruptions) : ni le RTL, ni le chargement, ni le code appelant ne sont couverts ; binaire du prix uniforme non exécuté sur le RTL (détails dans [docs/implantation.md](docs/implantation.md)). Les scripts ne contrôlent les axiomes des bibliothèques que par les `Print Assumptions` présents : `clear_unique`, `feasible`, `no_sale_iff`, `truthful_nonneg` et `rcnt_rank` n'en ont pas en propre, et un axiome de bibliothèque qu'eux seuls utiliseraient ne serait pas détecté.
Les preuves ont été recompilées depuis un clone neuf pour cette version et les essais sur émulateur (qemu-user) ont été rejoués. La simulation RTL ne l'a pas été : le code, le harnais et le binaire compilé qu'elle utilise sont inchangés depuis la version précédente, où elle avait été rejouée.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
