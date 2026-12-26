# Implantation bedrock2 : état

**Français** · [English](implantation.en.md)

## Fait (sans axiome)
- **Représentation** : les offres forment un tableau de 2 mots 32 bits (enchérisseur, montant), dans l'ordre d'arrivée. L'état du balayage tient en 3 mots (meilleur montant, position de la première offre maximale, deuxième montant), la sortie de `auc_clear` en 3 mots (drapeau de vente, position du gagnant, prix).
- **Modèle d'état** (`spec/AuctionImpl.v`) : `sstep` traite une offre, `scan` en traite `n` ; `decide` applique la réserve ; `decide_clear` : `decide r n (scan n l) = clear r l`. Une offre prend la tête seulement si elle bat strictement le meilleur montant : la première offre maximale gagne.
- **Code** (`src/AuctionCode.v`) : `auc_step` (une offre), `auc_scan` (balayage des `n` offres), `auc_clear` (balayage puis réserve).
- **Preuves** (`proofs/AucStep.v`, sémantique à fuites de bedrock2, logique de séparation) : `auc_step_ok` raffine `sstep` ; `auc_scan_ok` : la mémoire finale contient `scan n l` ; `auc_clear_ok` : elle contient le codage de `clear r l`. Le tableau d'offres n'est pas modifié.
- **Hypothèses des théorèmes** : montants, réserve et nombre d'offres < 2^32 ; l'enchérisseur est un mot libre (non lu).
- **Taille** (compilateur prouvé de bedrock2, RV32IM ; `proofs/AuctionSize.v`) : 140 instructions = 560 octets pour les trois fonctions, pile requise 27 mots.
- `Print Assumptions` (`proofs/AuctionAssumptions.v`) : « Closed under the global context » pour `decide_clear`, `auc_step_ok`, `auc_scan_ok`, `auc_clear_ok`.

## Prix uniforme (sans axiome)
- **Méthode** : le rang d'une offre (nombre d'offres qui passent avant elle) est compté par un balayage de la liste. L'offre gagne si elle atteint la réserve avec un rang < K ; le montant de l'offre de rang K, si elle existe, fixe le prix avec la réserve. Coût : n² comparaisons, aucune mémoire de travail hors sortie.
- **Sortie** : un mot par offre (1 si elle gagne), et le prix dans le second mot de l'état (le premier sert de compteur).
- **Modèle** (`spec/UniformImpl.v`) : `rcnt_rank` (le compteur vaut `rank`), `cand_uprice` (le prix calculé vaut `uprice`), `wins_scan`, `flags_winners` (les positions marquées sont `winners`).
- **Code** (`src/UniformCode.v`) : `uni_count` (une comparaison), `uni_rank` (rang d'une offre), `uni_one` (drapeau et prix candidat), `uni_clear`.
- **Preuves** (`proofs/UniformStep.v`) : `uni_count_ok`, `uni_rank_ok`, `uni_one_ok`, `uni_clear_ok`. Le tableau d'offres n'est pas modifié.
- **Hypothèses** : montants, réserve, nombre d'offres et K < 2^32 ; tableau de sortie d'un mot par offre, disjoint des offres et de l'état.
- **Taille** (`proofs/UniformSize.v`) : 230 instructions = 920 octets, pile requise 57 mots.
- `Print Assumptions` (`proofs/AuctionAssumptions.v`) : « Closed under the global context » pour `cand_uprice`, `flags_winners` et les quatre théorèmes `uni_*_ok`.
- **Test croisé** : `bash tools/uniform-test/run-user.sh` compile `src/uniform.gen.c` (`proofs/UniformC.v`, sortie `uniform_c_out.out`) en RV32IM et l'exécute sous qemu-user ; 6 000 enchères (0 à 12 offres, 0 à 13 unités), prix et drapeaux identiques à `tools/uniform-test/ref.py` (spécification en Python). Même portée que le test croisé ci-dessous ; binaire du compilateur prouvé non exécuté sur le RTL.

## Test croisé en exécution
`bash tools/auction-test/run.sh` (WSL : python3 ; riscv64-unknown-elf-gcc et qemu-system-riscv32, sinon gcc de l'hôte) : le C engendré par le back-end `ToCString` de bedrock2 (`src/auction.gen.c`, `proofs/AuctionC.v`) est exécuté sur 6 000 enchères pseudo-aléatoires (0 à 12 offres, égalités fréquentes, montants proches de 2^32, réserve variée ; 4 874 ventes, 1 126 sans vente) ; les sorties sont identiques à celles de `tools/auction-test/ref.py` (spécification `clear` en Python). 
`bash tools/auction-test/run-user.sh` (WSL ou Linux : python3, riscv64-unknown-elf-gcc, `qemu-riscv32` du paquet qemu-user ; variables `RISCV_PREFIX`, `QEMU_USER`, `TIMEOUT`) fait la même comparaison avec le binaire RV32IM compilé (`-march=rv32im_zicsr -mabi=ilp32 -O1 -mno-relax`) exécuté par qemu-user : la sortie passe par l'appel système Linux `write` (`-DUSER_ECALL` dans `harness.c`) et `_start` est minimal. Résultat : 6 000 enchères identiques à `ref.py`.

**Ce que cela vérifie** : que le C engendré, compilé en RV32IM, calcule les mêmes sorties que la spécification Python sur ces 6 000 enchères ; la sémantique des instructions RV32IM utilisées (multiplication, comparaisons non signées) est celle du simulateur qemu, indépendant de la preuve.
**Ce que cela ne vérifie pas** : ni le binaire produit par le compilateur prouvé de bedrock2 (le binaire testé vient de gcc à partir du C engendré ; celui du compilateur prouvé est exécuté sur le RTL, `tools/auction-rtl`), ni la couverture de tous les cas (échantillon pseudo-aléatoire), ni l'interface mémoire ou l'UART du matériel (qemu-user n'a ni machine ni périphérique), ni la sémantique privilégiée. Sans qemu-user ni QEMU système, `run.sh` se replie sur une exécution native (`-DHOST`), qui ne vérifie pas RV32IM.

## Exécution sur le RTL
`bash tools/auction-rtl/run.sh` (WSL : verilator, riscv64-unknown-elf-gcc) : le binaire encodé par `proofs/AuctionSize.v` (140 instructions, 560 octets, à 0x2000), lié derrière un harnais C (`tools/auction-rtl/`), s'exécute sur le système complet (`system.v` + `mkTop`, IADDR=12) en simulation Verilator (60 millions de cycles, 91 s). 6 000 enchères : condensés de contrôle (FNV-1a, 61 points) identiques à ceux de `tools/auction-test/ref.py` (`refhash.py`).

## Régénérer `src/auction.gen.c`
Sortie de `proofs/AuctionC.v` (`auction_c_out.out`, dans le dossier de travail de `scripts/build-impl.sh`) : retirer le préfixe `     = "`, la fin `"` et `: string`, puis remplacer `""` par `"`.

## Limites
- **Bornes de 32 bits** : montants, réserve et nombre d'offres < 2^32 (hypothèses des théorèmes).
- **Sortie** : le gagnant est désigné par sa position ; l'identité de l'enchérisseur n'est pas lue par le code.
- **Base de confiance** : les théorèmes portent sur la sémantique bedrock2. Sur le binaire RV32IM, les théorèmes (`proofs/AuctionE2E.v`, `proofs/UniformE2E.v`, voir le README) ajoutent le compilateur prouvé et la sémantique riscv-coq : ils ne couvrent ni le RTL, ni le chargement, ni le code appelant. L'exécution sur le RTL et le test croisé sont des tests (6 000 enchères), non une preuve de l'exécution matérielle du binaire.
- **Modèle** : entiers naturels, offres dans l'ordre d'arrivée, pas d'engagement cryptographique.
