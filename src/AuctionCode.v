(** Enchère au second prix en bedrock2 (RV32IM) : balayage en un passage de la liste d'offres.
    Offres : tableau de 2 mots (enchérisseur, montant), dans l'ordre d'arrivée.
    État [st] : 3 mots (meilleur montant, position du meilleur, deuxième montant), modèle [sstep] de spec/AuctionImpl.v.
    Sortie de [auc_clear] dans [st] : 3 mots (drapeau de vente, position du gagnant, prix) = résultat de [clear]. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Une offre de position [t] : elle prend la tête si elle bat strictement le meilleur montant, sinon elle relève au plus le deuxième. *)
Definition auc_step := func! (a, st, t) {
  x = load4(a + t * $8 + $4);
  b = load4(st);
  if (b < x) {
    store4(st + $8, b);
    store4(st, x);
    store4(st + $4, t)
  } else {
    s = load4(st + $8);
    if (s < x) {
      store4(st + $8, x)
    }
  }
}.

(** Balayage des [n] offres. *)
Definition auc_scan := func! (a, n, st) {
  store4(st, $0);
  store4(st + $4, $0);
  store4(st + $8, $0);
  t = $0;
  while t < n {
    auc_step(a, st, t);
    t = t + $1
  }
}.

(** Enchère complète : réserve [r]. *)
Definition auc_clear := func! (a, n, r, st) {
  auc_scan(a, n, st);
  b = load4(st);
  if ((n == $0) | (b < r)) {
    store4(st, $0);
    store4(st + $4, $0);
    store4(st + $8, $0)
  } else {
    s = load4(st + $8);
    if (s < r) { s = r };
    store4(st, $1);
    store4(st + $8, s)
  }
}.
