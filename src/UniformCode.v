(** Enchère à prix uniforme en bedrock2 (RV32IM) : le rang de chaque offre est compté par un balayage de la liste
    (temps quadratique, aucune mémoire de travail hors sortie), modèle de spec/UniformImpl.v.
    Offres : tableau de 2 mots (enchérisseur, montant), dans l'ordre d'arrivée.
    État [st] : 2 mots (compteur de rang, prix).  Sortie : [out] = un mot par offre (1 si elle gagne),
    second mot de [st] = prix unique. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Une offre de position [t] comparée à l'offre de position [j] et de montant [x] : compteur + 1 si elle passe avant. *)
Definition uni_count := func! (a, st, t, j, x) {
  y = load4(a + t * $8 + $4);
  d = ((t < j) & ((y < x) == $0)) | ((j < t) & (x < y));
  c = load4(st);
  store4(st, c + d)
}.

(** Rang de l'offre de position [j] et de montant [x] parmi les [n] offres, dans le premier mot de [st]. *)
Definition uni_rank := func! (a, n, st, j, x) {
  store4(st, $0);
  t = $0;
  while t < n {
    uni_count(a, st, t, j, x);
    t = t + $1
  }
}.

(** Offre de position [j] : drapeau de victoire, et montant retenu pour le prix si son rang est [k]. *)
Definition uni_one := func! (a, n, st, j, k, r, out) {
  x = load4(a + j * $8 + $4);
  uni_rank(a, n, st, j, x);
  c = load4(st);
  store4(out + j * $4, ((x < r) == $0) & (c < k));
  if (c == k) {
    store4(st + $4, x)
  }
}.

(** Enchère complète : [k] unités, réserve [r]. *)
Definition uni_clear := func! (a, n, k, r, st, out) {
  store4(st + $4, $0);
  t = $0;
  while t < n {
    uni_one(a, n, st, t, k, r, out);
    t = t + $1
  };
  p = load4(st + $4);
  if (p < r) {
    store4(st + $4, r)
  }
}.
