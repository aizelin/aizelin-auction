# Implantation bedrock2 (jalon 2) : état

**Français** · [English](implantation.en.md)

## Fait (sans axiome)
- **Représentation** : les offres forment un tableau de 2 mots 32 bits (enchérisseur, montant), dans l'ordre d'arrivée. L'état du balayage tient en 3 mots (meilleur montant, position de la première offre maximale, deuxième montant), la sortie de `auc_clear` en 3 mots (drapeau de vente, position du gagnant, prix).
- **Modèle d'état** (`spec/AuctionImpl.v`) : `sstep` traite une offre, `scan` en traite `n` ; `decide` applique la réserve ; `decide_clear` : `decide r n (scan n l) = clear r l`. Une offre prend la tête seulement si elle bat strictement le meilleur montant : la première offre maximale gagne.
- **Code** (`src/AuctionCode.v`) : `auc_step` (une offre), `auc_scan` (balayage des `n` offres), `auc_clear` (balayage puis réserve).
- **Preuves** (`proofs/AucStep.v`, sémantique à fuites de bedrock2, logique de séparation) : `auc_step_ok` raffine `sstep` ; `auc_scan_ok` : la mémoire finale contient `scan n l` ; `auc_clear_ok` : elle contient le codage de `clear r l`. Le tableau d'offres n'est pas modifié.
- **Hypothèses des théorèmes** : montants, réserve et nombre d'offres < 2^32 ; l'enchérisseur est un mot libre (non lu).
- **Taille** (compilateur prouvé de bedrock2, RV32IM ; `proofs/AuctionSize.v`) : 140 instructions = 560 octets pour les trois fonctions, pile requise 27 mots.
- `Print Assumptions` (`proofs/AuctionAssumptions.v`) : « Closed under the global context » pour `decide_clear`, `auc_step_ok`, `auc_scan_ok`, `auc_clear_ok`.

## Test croisé en exécution
`bash tools/auction-test/run.sh` (WSL : python3 ; riscv64-unknown-elf-gcc et qemu-system-riscv32, sinon gcc de l'hôte) : le C engendré par le back-end `ToCString` de bedrock2 (`src/auction.gen.c`, `proofs/AuctionC.v`) est exécuté sur 6 000 enchères pseudo-aléatoires (0 à 12 offres, égalités fréquentes, montants proches de 2^32, réserve variée ; 4 874 ventes, 1 126 sans vente) ; les sorties sont identiques à celles de `tools/auction-test/ref.py` (spécification `clear` en Python). Dans l'environnement du dépôt QEMU était absent : l'exécution a été faite nativement (`-DHOST`), ce qui ne vérifie pas la sémantique RV32IM ; celle-ci est couverte par l'exécution sur le RTL.

## Exécution sur le RTL
`bash tools/auction-rtl/run.sh` (WSL : verilator, riscv64-unknown-elf-gcc) : le binaire encodé par `proofs/AuctionSize.v` (140 instructions, 560 octets, à 0x2000), lié derrière un harnais C (`tools/auction-rtl/`), s'exécute sur le système complet (`system.v` + `mkTop`, IADDR=12) en simulation Verilator (60 millions de cycles, 91 s). 6 000 enchères : condensés de contrôle (FNV-1a, 61 points) identiques à ceux de `tools/auction-test/ref.py` (`refhash.py`).

## Régénérer `src/auction.gen.c`
Sortie de `proofs/AuctionC.v` (`auction_c_out.out`, dans le dossier de travail de `scripts/build-impl.sh`) : retirer le préfixe `     = "`, la fin `"` et `: string`, puis remplacer `""` par `"`.

## Limites
- **Bornes de 32 bits** : montants, réserve et nombre d'offres < 2^32 (hypothèses des théorèmes).
- **Sortie** : le gagnant est désigné par sa position ; l'identité de l'enchérisseur n'est pas lue par le code.
- **Base de confiance** : le raffinement porte sur la sémantique bedrock2 puis sur le compilateur prouvé ; l'exécution sur le RTL et le test croisé sont des tests (6 000 enchères), non une preuve de l'exécution matérielle du binaire.
- **Modèle** : entiers naturels, un objet, offres dans l'ordre d'arrivée, pas d'engagement cryptographique.
