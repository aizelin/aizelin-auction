(* Scénarios du prix uniforme (vm_compute), contre-exemple à la vérité quand un enchérisseur
   demande plusieurs unités, et contrôle d'axiomes. *)
From Stdlib Require Import List Arith ZArith.
Import ListNotations.
From AizelinAuction Require Import Auction Uniform.

Definition B (id a : nat) := mkbid id a.

(* Deux unités, quatre offres : les deux meilleures paient la troisième. *)
Example u_two : uclear 2 0 [B 1 5; B 2 9; B 3 7; B 4 3] = ([1; 2], 5).
Proof. vm_compute. reflexivity. Qed.

(* Égalité à la marge : la plus ancienne gagne, le prix est ce montant. *)
Example u_tie : uclear 2 0 [B 1 7; B 2 9; B 3 7] = ([0; 1], 7).
Proof. vm_compute. reflexivity. Qed.

(* Réserve : unité invendue, prix de réserve. *)
Example u_res : uclear 3 6 [B 1 5; B 2 9; B 3 7] = ([1; 2], 6).
Proof. vm_compute. reflexivity. Qed.

(* Plus d'unités que d'offres ; aucune unité. *)
Example u_all : uclear 5 0 [B 1 5; B 2 9] = ([0; 1], 0).
Proof. vm_compute. reflexivity. Qed.
Example u_none : uclear 0 0 [B 1 5; B 2 9] = ([], 9).
Proof. vm_compute. reflexivity. Qed.

(* Demande multiple : la vérité tombe.  L'enchérisseur 1 vaut chacune des deux unités à 10. *)
Definition gain (id v : nat) (l : list bid) : nat :=
  let o := uclear 2 0 l in
  list_sum (map (fun j => if Nat.eqb (bidder (nth j l (B 0 0))) id then v - snd o else 0) (fst o)).

Example u_sincere : gain 1 10 [B 1 10; B 1 10; B 2 8] = 4.
Proof. vm_compute. reflexivity. Qed.
(* En retirant sa seconde demande, il gagne une seule unité mais gratuitement. *)
Example u_reduction : gain 1 10 [B 1 10; B 1 0; B 2 8] = 10.
Proof. vm_compute. reflexivity. Qed.

(* Les prix d'équilibre ne sont pas uniques : une unité, offres 5 et 9, tout prix de 5 à 9 équilibre le marché. *)
Example u_interval : equilibrium 1 0 [B 1 5; B 2 9] 5 /\ equilibrium 1 0 [B 1 5; B 2 9] 7
  /\ equilibrium 1 0 [B 1 5; B 2 9] 9 /\ uprice 1 0 [B 1 5; B 2 9] = 5.
Proof. unfold equilibrium. vm_compute. repeat split; auto using le_n, le_S, le_0_n. Qed.

Print Assumptions uprice_clearing.
Print Assumptions uprice_least_equilibrium.
Print Assumptions clearing_unique.
Print Assumptions supply.
Print Assumptions no_waste.
Print Assumptions winner_pays.
Print Assumptions loser_below.
Print Assumptions earlier_wins.
Print Assumptions efficient.
Print Assumptions uclear_one.
Print Assumptions utruthful.
Print Assumptions utruthful_nonneg.
