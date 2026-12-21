(* Scénarios calculés (vm_compute) et contrôle d'axiomes. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From AizelinAuction Require Import Auction.

Definition B (id a : nat) := mkbid id a.

(* Égalité en tête : la première offre maximale gagne ; le prix est l'autre offre maximale. *)
Example t_tie : clear 0 [B 1 5; B 2 9; B 3 7; B 4 9] = Sale 1 9.
Proof. vm_compute. reflexivity. Qed.

(* Cas général : le gagnant paie la deuxième offre. *)
Example t_second : clear 0 [B 1 5; B 2 9; B 3 7] = Sale 1 7.
Proof. vm_compute. reflexivity. Qed.

(* Réserve sous la deuxième offre, entre les deux, au-dessus de tout. *)
Example t_res_low  : clear 6 [B 1 5; B 2 9; B 3 7] = Sale 1 7.
Proof. vm_compute. reflexivity. Qed.
Example t_res_mid  : clear 8 [B 1 5; B 2 9; B 3 7] = Sale 1 8.
Proof. vm_compute. reflexivity. Qed.
Example t_res_high : clear 10 [B 1 5; B 2 9; B 3 7] = NoSale.
Proof. vm_compute. reflexivity. Qed.

(* Réserve atteinte exactement : vente au prix de réserve. *)
Example t_res_eq : clear 9 [B 1 5; B 2 9; B 3 7] = Sale 1 9.
Proof. vm_compute. reflexivity. Qed.

(* Une seule offre : elle paie la réserve. *)
Example t_single : clear 3 [B 7 4] = Sale 0 3.
Proof. vm_compute. reflexivity. Qed.

(* Aucune offre. *)
Example t_empty : clear 0 [] = NoSale.
Proof. vm_compute. reflexivity. Qed.

(* Deux offres du même enchérisseur : le gagnant est désigné par sa position. *)
Example t_dup : clear 0 [B 1 4; B 1 8] = Sale 1 4.
Proof. vm_compute. reflexivity. Qed.

(* Recette et paiements. *)
Example t_revenue : revenue [B 1 5; B 2 9; B 3 7] (clear 0 [B 1 5; B 2 9; B 3 7]) = 7.
Proof. vm_compute. reflexivity. Qed.

(* Vérité : l'offre sincère 9 (position 1) donne l'utilité 2 ; sous-enchérir à 6 la fait perdre. *)
Example t_truth_win  : util 9 (clear 0 [B 1 5; B 2 9; B 3 7]) 1 = 2%Z.
Proof. vm_compute. reflexivity. Qed.
Example t_truth_lose : util 9 (clear 0 [B 1 5; B 2 6; B 3 7]) 1 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions clear_valid.
Print Assumptions valid_unique.
Print Assumptions winner_highest.
Print Assumptions price_second.
Print Assumptions budget.
Print Assumptions truthful.
