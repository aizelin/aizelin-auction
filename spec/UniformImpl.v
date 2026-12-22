(* Modèle d'état de l'implantation du prix uniforme : pour chaque offre [j], son rang est compté par un
   balayage de la liste ([rcnt]) ; l'offre gagne si elle atteint la réserve avec un rang < [K], et l'offre de
   rang [K], si elle existe, fixe le prix ([cand]).  Correction par rapport à [spec/Uniform.v].
   Bibliothèque standard seule, aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool Permutation.
Import ListNotations.
From AizelinAuction Require Import Auction AuctionImpl Uniform.

(* L'offre de position [t] et de montant [y] passe avant l'offre de position [j] et de montant [x]. *)
Definition hit (j x t y : nat) : bool := (Nat.ltb t j && negb (Nat.ltb y x)) || (Nat.ltb j t && Nat.ltb x y).

(* Compteur après les [m] premières offres. *)
Fixpoint rcnt (l : list bid) (j x m : nat) : nat :=
  match m with
  | 0 => 0
  | S m' => rcnt l j x m' + Nat.b2n (hit j x m' (val l m'))
  end.

(* Montant de l'offre de rang [K] parmi les [m] premières positions (0 si aucune). *)
Fixpoint cand (K : nat) (l : list bid) (m : nat) : nat :=
  match m with
  | 0 => 0
  | S m' => if Nat.eqb (rk l m') K then val l m' else cand K l m'
  end.

(* Drapeaux des gagnants pour les [m] premières positions. *)
Definition flags (K r : nat) (l : list bid) (m : nat) : list nat :=
  map (fun j => Nat.b2n (wins K r l j)) (seq 0 m).

Lemma val_nth : forall l m, val l m = amt (nth m l (mkbid 0 0)).
Proof.
  intros l m. unfold val. destruct (nth_error l m) as [b|] eqn:E.
  - rewrite (nth_error_nth l m (mkbid 0 0) E). reflexivity.
  - apply nth_error_None in E. rewrite nth_overflow by exact E. reflexivity.
Qed.

Lemma rcnt_le : forall l j x m, rcnt l j x m <= m.
Proof. induction m as [|m IH]; simpl; [lia|]. destruct (hit j x m (val l m)); simpl; lia. Qed.

Lemma rcnt_prefix : forall l j x m, m <= length l ->
  rcnt l j x m = atleast x (firstn (Nat.min m j) l) + above x (firstn (m - S j) (skipn (S j) l)).
Proof.
  intros l j x.
  assert (N : forall f, cnt f [] = 0) by reflexivity.
  induction m as [|m IH]; intros Hm; [reflexivity|].
  cbn [rcnt]. rewrite IH by lia. unfold hit. rewrite val_nth.
  destruct (Nat.lt_trichotomy m j) as [H|[H|H]].
  - rewrite !Nat.min_l by lia.
    replace (m - S j) with 0 by lia. replace (S m - S j) with 0 by lia.
    rewrite (firstn_S_nth l m) by lia. unfold atleast, above. rewrite cnt_app, cnt_cons, !N.
    replace (Nat.ltb m j) with true by (symmetry; apply Nat.ltb_lt; lia).
    replace (Nat.ltb j m) with false by (symmetry; apply Nat.ltb_ge; lia).
    destruct (Nat.leb_spec x (amt (nth m l (mkbid 0 0)))), (Nat.ltb_spec (amt (nth m l (mkbid 0 0))) x); simpl; lia.
  - subst m. rewrite Nat.min_id, (Nat.min_r (S j) j) by lia.
    replace (j - S j) with 0 by lia. replace (S j - S j) with 0 by lia.
    rewrite Nat.ltb_irrefl. unfold atleast, above. rewrite ?N. simpl. rewrite ?N. lia.
  - rewrite !Nat.min_r by lia.
    replace (S m - S j) with (S (m - S j)) by lia.
    rewrite (firstn_S_nth (skipn (S j) l) (m - S j)) by (rewrite length_skipn; lia).
    rewrite nth_skipn. replace (S j + (m - S j)) with m by lia.
    unfold atleast, above. rewrite cnt_app, cnt_cons, !N.
    replace (Nat.ltb m j) with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (Nat.ltb j m) with true by (symmetry; apply Nat.ltb_lt; lia).
    destruct (Nat.ltb x (amt (nth m l (mkbid 0 0)))); simpl; lia.
Qed.

(* Le balayage compte le rang de la spécification. *)
Theorem rcnt_rank : forall l j x, rcnt l j x (length l) = rank l j x.
Proof.
  intros l j x. rewrite rcnt_prefix by lia. unfold rank. f_equal.
  - f_equal. destruct (Nat.le_gt_cases (length l) j).
    + rewrite Nat.min_l by lia. rewrite !firstn_all2 by lia. reflexivity.
    + rewrite Nat.min_r by lia. reflexivity.
  - f_equal. apply firstn_all2. rewrite length_skipn. lia.
Qed.

(* Un montant [v] avec au plus [K] offres strictement au-dessus et plus de [K] au moins égales est unique. *)
Lemma kth_unique : forall K l v w,
  above v l <= K -> K < atleast v l -> above w l <= K -> K < atleast w l -> v = w.
Proof.
  intros K l v w Av Gv Aw Gw.
  assert (H : forall a b, a < b -> atleast b l <= above a l).
  { intros a b Hab. apply cnt_mono. intros c E. apply Nat.leb_le in E. apply Nat.ltb_lt. lia. }
  destruct (Nat.lt_trichotomy v w) as [E|[E|E]]; [|exact E|].
  - pose proof (H _ _ E). lia.
  - pose proof (H _ _ E). lia.
Qed.

Lemma rk_is_kth : forall K l i, i < length l -> rk l i = K ->
  above (val l i) l <= K /\ K < atleast (val l i) l.
Proof.
  intros K l i Hi HK. destruct (split_at l i Hi) as [pre [b [post [-> <-]]]].
  unfold rk in HK. rewrite val_split in *. rewrite rank_split in HK.
  unfold atleast, above in *. rewrite !cnt_app, !cnt_cons, Nat.ltb_irrefl, Nat.leb_refl.
  assert (cnt (Nat.ltb (amt b)) pre <= cnt (Nat.leb (amt b)) pre).
  { apply cnt_mono. intros c E. apply Nat.ltb_lt in E. apply Nat.leb_le. lia. }
  assert (cnt (Nat.ltb (amt b)) post <= cnt (Nat.leb (amt b)) post).
  { apply cnt_mono. intros c E. apply Nat.ltb_lt in E. apply Nat.leb_le. lia. }
  lia.
Qed.

Lemma sorted_is_kth : forall K l, K < length l ->
  above (nth K (sortd (map amt l)) 0) l <= K /\ K < atleast (nth K (sortd (map amt l)) 0) l.
Proof.
  intros K l HK. unfold above, atleast, cnt. rewrite !(num_perm _ _ _ (sortd_perm (map amt l))). split.
  - apply sorted_above, sortd_sorted.
  - apply sorted_atleast; [apply sortd_sorted|].
    rewrite <- (Permutation_length (sortd_perm _)), length_map. exact HK.
Qed.

(* [cand] reste à 0 ou vaut le montant d'une offre de rang [K] déjà vue ; s'il y en a une, il la vaut. *)
Lemma cand_spec : forall K l m, (forall i, i < m -> rk l i <> K) /\ cand K l m = 0
  \/ exists i, i < m /\ rk l i = K /\ cand K l m = val l i.
Proof.
  intros K l. induction m as [|m IH]; [left; split; [lia|reflexivity]|].
  cbn [cand]. destruct (Nat.eqb_spec (rk l m) K) as [E|E].
  - right. exists m. auto.
  - destruct IH as [[H Hc]|[i [Hi [Hr Hc]]]].
    + left. split; [|exact Hc]. intros i Hi.
      destruct (Nat.eq_dec i m) as [->|]; [exact E|apply H; lia].
    + right. exists i. auto.
Qed.

Theorem cand_kth : forall K l, cand K l (length l) = nth K (sortd (map amt l)) 0.
Proof.
  intros K l. destruct (cand_spec K l (length l)) as [[H Hc]|[i [Hi [Hr Hc]]]]; rewrite Hc.
  - destruct (Nat.lt_ge_cases K (length l)) as [HK|HK].
    + destruct (rk_surj l K HK) as [i [Hi E]]. destruct (H i Hi E).
    + symmetry. apply nth_overflow. rewrite <- (Permutation_length (sortd_perm _)), length_map. exact HK.
  - assert (HK : K < length l) by (rewrite <- Hr; apply rk_bound, Hi).
    destruct (rk_is_kth K l i Hi Hr), (sorted_is_kth K l HK).
    eapply kth_unique; eassumption.
Qed.

(* Le prix calculé est celui de la spécification. *)
Theorem cand_uprice : forall K r l, Nat.max r (cand K l (length l)) = uprice K r l.
Proof. intros. unfold uprice. rewrite cand_kth. reflexivity. Qed.

Lemma wins_scan : forall K r l j, j < length l ->
  wins K r l j = negb (Nat.ltb (val l j) r) && Nat.ltb (rcnt l j (val l j) (length l)) K.
Proof.
  intros K r l j Hj. rewrite rcnt_rank. unfold wins, val.
  destruct (nth_error l j) as [b|] eqn:E.
  - f_equal. destruct (Nat.leb_spec r (amt b)), (Nat.ltb_spec (amt b) r); simpl; try lia; reflexivity.
  - apply nth_error_None in E. lia.
Qed.

Lemma flags_snoc : forall K r l m, flags K r l (S m) = flags K r l m ++ [Nat.b2n (wins K r l m)].
Proof. intros. unfold flags. rewrite seq_S, map_app. reflexivity. Qed.

Lemma flags_length : forall K r l m, length (flags K r l m) = m.
Proof. intros. unfold flags. rewrite length_map, length_seq. reflexivity. Qed.

(* Les positions marquées sont exactement les gagnants de la spécification. *)
Theorem flags_winners : forall K r l,
  filter (fun j => Nat.eqb (nth j (flags K r l (length l)) 0) 1) (seq 0 (length l)) = winners K r l.
Proof.
  intros. unfold winners. apply filter_ext_in. intros j Hj. apply in_seq in Hj.
  unfold flags. rewrite (nth_indep _ 0 (Nat.b2n (wins K r l 0))) by (rewrite length_map, length_seq; lia).
  rewrite (map_nth (fun j => Nat.b2n (wins K r l j))), seq_nth by lia. simpl.
  destruct (wins K r l j); reflexivity.
Qed.

Print Assumptions cand_uprice.
Print Assumptions wins_scan.
Print Assumptions flags_winners.
