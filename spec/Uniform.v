(* Enchère à prix uniforme (jalon 4) : [K] objets identiques, une unité demandée par offre,
   prix de réserve.  Les [K] meilleures offres atteignant la réserve gagnent (égalité : la plus
   ancienne d'abord) et paient toutes le même prix : la (K+1)-ième offre, ou la réserve si elle
   est plus haute.  [K = 1] redonne [clear].  Bibliothèque standard seule, aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool ZArith Permutation Sorted.
Import ListNotations.
From AizelinAuction Require Import Auction.

(* ---------- Comptage des offres ---------- *)
Definition num (f : nat -> bool) (s : list nat) : nat := length (filter f s).
Definition cnt (f : nat -> bool) (l : list bid) : nat := num f (map amt l).
(* Offres strictement au-dessus de [p] ; offres d'au moins [p]. *)
Definition above (p : nat) (l : list bid) : nat := cnt (Nat.ltb p) l.
Definition atleast (p : nat) (l : list bid) : nat := cnt (Nat.leb p) l.

Lemma num_cons : forall f a s, num f (a :: s) = (if f a then 1 else 0) + num f s.
Proof. intros. unfold num. simpl. destruct (f a); reflexivity. Qed.

Lemma num_mono : forall (f g : nat -> bool), (forall a, f a = true -> g a = true) ->
  forall s, num f s <= num g s.
Proof.
  intros f g H. induction s as [|a s IH]; [reflexivity|]. rewrite !num_cons.
  destruct (f a) eqn:E; [rewrite (H a E); lia | destruct (g a); lia].
Qed.

Lemma cnt_cons : forall f b l, cnt f (b :: l) = (if f (amt b) then 1 else 0) + cnt f l.
Proof. intros. unfold cnt. simpl map. apply num_cons. Qed.

Lemma cnt_app : forall f l1 l2, cnt f (l1 ++ l2) = cnt f l1 + cnt f l2.
Proof. intros. unfold cnt, num. rewrite map_app, filter_app, length_app. reflexivity. Qed.

Lemma cnt_mono : forall (f g : nat -> bool), (forall a, f a = true -> g a = true) ->
  forall l, cnt f l <= cnt g l.
Proof. intros. apply num_mono. assumption. Qed.

Lemma cnt_le_length : forall f l, cnt f l <= length l.
Proof.
  induction l as [|b l IH]; [reflexivity|]. rewrite cnt_cons. simpl. destruct (f (amt b)); lia.
Qed.

Lemma cnt_zero : forall f l, (forall c, In c l -> f (amt c) = false) -> cnt f l = 0.
Proof.
  induction l as [|b l IH]; intros H; [reflexivity|]. rewrite cnt_cons, (H b) by (left; reflexivity).
  apply IH. intros c Hc. apply H. right. exact Hc.
Qed.

Lemma cnt_pos : forall f l c, In c l -> f (amt c) = true -> 1 <= cnt f l.
Proof.
  intros f l c Hc Hf. apply in_split in Hc as [l1 [l2 ->]]. rewrite cnt_app, cnt_cons, Hf. lia.
Qed.

Ltac bools := rewrite ?Nat.ltb_lt, ?Nat.leb_le, ?Nat.ltb_ge, ?Nat.leb_gt in *.

(* ---------- Prix d'équilibre ---------- *)
(* [p] équilibre le marché : au moins la réserve, pas plus de [K] offres strictement au-dessus,
   et, s'il dépasse la réserve, plus de [K] offres d'au moins [p] (il ne peut pas baisser). *)
Definition clearing (K r : nat) (l : list bid) (p : nat) : Prop :=
  r <= p /\ above p l <= K /\ (p = r \/ K < atleast p l).

Lemma clearing_le : forall K r l p q, clearing K r l p -> clearing K r l q -> q <= p.
Proof.
  intros K r l p q [Hr [Ha _]] [_ [_ Hq]].
  destruct (Nat.le_gt_cases q p) as [|Hlt]; [assumption|]. destruct Hq as [Hq|Hq]; [lia|].
  assert (atleast q l <= above p l) by (apply cnt_mono; intros a E; bools; lia). lia.
Qed.

Theorem clearing_unique : forall K r l p q, clearing K r l p -> clearing K r l q -> p = q.
Proof.
  intros K r l p q Hp Hq.
  pose proof (clearing_le _ _ _ _ _ Hp Hq). pose proof (clearing_le _ _ _ _ _ Hq Hp). lia.
Qed.

(* ---------- Exécutable ---------- *)
(* Tri des montants par ordre décroissant (insertion). *)
Fixpoint insd (a : nat) (s : list nat) : list nat :=
  match s with
  | [] => [a]
  | b :: t => if Nat.leb b a then a :: s else b :: insd a t
  end.
Definition sortd (s : list nat) : list nat := fold_right insd [] s.

Definition uprice (K r : nat) (l : list bid) : nat := Nat.max r (nth K (sortd (map amt l)) 0).

(* Rang d'une offre de montant [x] en position [j] : les précédentes au moins égales et les
   suivantes strictement plus hautes passent avant elle. *)
Definition rank (l : list bid) (j x : nat) : nat :=
  atleast x (firstn j l) + above x (skipn (S j) l).

Definition wins (K r : nat) (l : list bid) (j : nat) : bool :=
  match nth_error l j with
  | Some b => Nat.leb r (amt b) && Nat.ltb (rank l j (amt b)) K
  | None => false
  end.

(* Positions gagnantes (dans l'ordre d'arrivée) et prix unique. *)
Definition winners (K r : nat) (l : list bid) : list nat := filter (wins K r l) (seq 0 (length l)).
Definition uclear (K r : nat) (l : list bid) : list nat * nat := (winners K r l, uprice K r l).

(* ---------- Le tri ---------- *)
Lemma insd_perm : forall a s, Permutation (a :: s) (insd a s).
Proof.
  induction s as [|b t IH]; simpl; [apply Permutation_refl|].
  destruct (Nat.leb b a); [apply Permutation_refl|].
  eapply Permutation_trans; [apply perm_swap|]. apply perm_skip, IH.
Qed.

Lemma sortd_perm : forall s, Permutation s (sortd s).
Proof.
  induction s as [|a s IH]; simpl; [apply Permutation_refl|].
  eapply Permutation_trans; [apply perm_skip, IH|]. apply insd_perm.
Qed.

Lemma insd_sorted : forall a s, StronglySorted ge s -> StronglySorted ge (insd a s).
Proof.
  intros a s H. induction H as [|b t Ht IH Hb]; simpl.
  - constructor; constructor.
  - destruct (Nat.leb_spec b a) as [Hle|Hgt].
    + constructor; [constructor; assumption|]. constructor; [exact Hle|].
      eapply Forall_impl; [|exact Hb]. intros c Hc. unfold ge in *. lia.
    + constructor; [exact IH|]. eapply Permutation_Forall; [apply insd_perm|].
      constructor; [unfold ge; lia|exact Hb].
Qed.

Lemma sortd_sorted : forall s, StronglySorted ge (sortd s).
Proof. induction s as [|a s IH]; simpl; [constructor|apply insd_sorted, IH]. Qed.

Lemma num_perm : forall f s t, Permutation s t -> num f s = num f t.
Proof. intros f s t H. induction H; rewrite ?num_cons in *; lia. Qed.

Lemma sorted_above : forall s, StronglySorted ge s -> forall K, num (Nat.ltb (nth K s 0)) s <= K.
Proof.
  intros s H. induction H as [|b t Ht IH Hb]; intros K; [unfold num; simpl; lia|].
  destruct K as [|K]; simpl nth; rewrite num_cons.
  - rewrite Nat.ltb_irrefl. clear -Hb. induction Hb as [|c t Hc _ IHt]; [reflexivity|].
    rewrite num_cons. destruct (Nat.ltb_spec b c); [unfold ge in Hc; lia|]. exact IHt.
  - specialize (IH K). destruct (nth K t 0 <? b); lia.
Qed.

Lemma sorted_atleast : forall s, StronglySorted ge s ->
  forall K, K < length s -> K < num (Nat.leb (nth K s 0)) s.
Proof.
  intros s H. induction H as [|b t Ht IH Hb]; intros K HK; simpl in HK; [lia|].
  destruct K as [|K]; simpl nth; rewrite num_cons.
  - rewrite Nat.leb_refl. lia.
  - assert (Hin : In (nth K t 0) t) by (apply nth_In; lia).
    rewrite Forall_forall in Hb. specialize (Hb _ Hin). unfold ge in Hb.
    apply Nat.leb_le in Hb. rewrite Hb. specialize (IH K ltac:(lia)). lia.
Qed.

Theorem uprice_clearing : forall K r l, clearing K r l (uprice K r l).
Proof.
  intros K r l. unfold clearing, uprice, above, atleast, cnt.
  set (s := map amt l). set (t := nth K (sortd s) 0).
  rewrite !(num_perm _ _ _ (sortd_perm s)).
  split; [lia|]. split.
  - transitivity (num (Nat.ltb t) (sortd s)); [|apply sorted_above, sortd_sorted].
    apply num_mono. intros a E. bools. lia.
  - destruct (Nat.le_gt_cases t r) as [Hle|Hgt]; [left; lia|right].
    replace (Nat.max r t) with t by lia. apply sorted_atleast; [apply sortd_sorted|].
    destruct (Nat.lt_ge_cases K (length (sortd s))) as [|Hov]; [assumption|].
    unfold t in Hgt. rewrite nth_overflow in Hgt by exact Hov. lia.
Qed.

(* ---------- Plus petit prix d'équilibre ---------- *)
(* Équilibre au sens usuel : au plus [K] offres strictement au-dessus de [p] ; au-dessus de la réserve, les [K] unités
   trouvent preneur à [p].  Ces prix forment en général un intervalle : [clearing] en retient le minimum. *)
Definition equilibrium (K r : nat) (l : list bid) (p : nat) : Prop :=
  r <= p /\ above p l <= K /\ (p = r \/ K <= atleast p l).

Theorem uprice_least_equilibrium : forall K r l,
  equilibrium K r l (uprice K r l) /\ (forall p, equilibrium K r l p -> uprice K r l <= p).
Proof.
  intros K r l. destruct (uprice_clearing K r l) as (Hr & Ha & Hc). split.
  - split; [exact Hr|]. split; [exact Ha|]. destruct Hc; [left; assumption|right; lia].
  - intros p (Pr & Pa & _). destruct Hc as [Hc|Hc]; [rewrite Hc; exact Pr|].
    destruct (Nat.le_gt_cases (uprice K r l) p) as [|Hlt]; [assumption|]. exfalso.
    assert (atleast (uprice K r l) l <= above p l).
    { apply cnt_mono. intros a E. apply Nat.leb_le in E. apply Nat.ltb_lt. lia. }
    lia.
Qed.

(* ---------- Rangs ---------- *)
Definition val (l : list bid) (j : nat) : nat :=
  match nth_error l j with Some b => amt b | None => 0 end.
Definition rk (l : list bid) (j : nat) : nat := rank l j (val l j).

Lemma rank_split : forall pre b post x,
  rank (pre ++ b :: post) (length pre) x = atleast x pre + above x post.
Proof.
  intros. unfold rank.
  assert (H1 : firstn (length pre) (pre ++ b :: post) = pre).
  { induction pre; simpl; [reflexivity|]. rewrite IHpre. reflexivity. }
  assert (H2 : skipn (S (length pre)) (pre ++ b :: post) = post).
  { induction pre; simpl; [reflexivity|]. apply IHpre. simpl in H1. injection H1 as H1. exact H1. }
  rewrite H1, H2. reflexivity.
Qed.

Lemma val_split : forall pre b post, val (pre ++ b :: post) (length pre) = amt b.
Proof.
  intros. unfold val. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma split_at : forall (l : list bid) j, j < length l ->
  exists pre b post, l = pre ++ b :: post /\ length pre = j.
Proof.
  intros l j H. destruct (nth_error l j) as [b|] eqn:E.
  - apply nth_error_split in E as [pre [post [E1 E2]]]. exists pre, b, post. auto.
  - apply nth_error_None in E. lia.
Qed.

Lemma rk_bound : forall l j, j < length l -> rk l j < length l.
Proof.
  intros l j H. destruct (split_at l j H) as [pre [b [post [-> <-]]]].
  unfold rk. rewrite rank_split, val_split, length_app. simpl.
  pose proof (cnt_le_length (Nat.leb (amt b)) pre). pose proof (cnt_le_length (Nat.ltb (amt b)) post).
  unfold atleast, above. lia.
Qed.

(* Le rang respecte l'ordre (montant, ancienneté). *)
Lemma rk_order : forall l i j, i < j -> j < length l ->
  if Nat.leb (val l j) (val l i) then rk l i < rk l j else rk l j < rk l i.
Proof.
  intros l i j Hij Hj. destruct (split_at l j Hj) as [l1 [b [post [-> Hl1]]]].
  destruct (split_at l1 i ltac:(lia)) as [pre [a [mid [-> Hi]]]].
  assert (Vj : val ((pre ++ a :: mid) ++ b :: post) j = amt b) by (rewrite <- Hl1; apply val_split).
  assert (Vi : val ((pre ++ a :: mid) ++ b :: post) i = amt a).
  { rewrite <- app_assoc, <- Hi. apply val_split. }
  assert (Rj : rk ((pre ++ a :: mid) ++ b :: post) j
               = atleast (amt b) (pre ++ a :: mid) + above (amt b) post).
  { unfold rk. rewrite Vj, <- Hl1. apply rank_split. }
  assert (Ri : rk ((pre ++ a :: mid) ++ b :: post) i
               = atleast (amt a) pre + above (amt a) (mid ++ b :: post)).
  { unfold rk. rewrite Vi, <- app_assoc, <- Hi. apply rank_split. }
  rewrite Vi, Vj, Ri, Rj. unfold atleast, above. rewrite !cnt_app, !cnt_cons.
  destruct (Nat.leb_spec (amt b) (amt a)) as [Hle|Hgt].
  - destruct (Nat.ltb_spec (amt a) (amt b)); [lia|].
    assert (cnt (Nat.leb (amt a)) pre <= cnt (Nat.leb (amt b)) pre)
      by (apply cnt_mono; intros c E; bools; lia).
    assert (cnt (Nat.ltb (amt a)) mid <= cnt (Nat.leb (amt b)) mid)
      by (apply cnt_mono; intros c E; bools; lia).
    assert (cnt (Nat.ltb (amt a)) post <= cnt (Nat.ltb (amt b)) post)
      by (apply cnt_mono; intros c E; bools; lia).
    lia.
  - destruct (Nat.ltb_spec (amt a) (amt b)); [|lia].
    assert (cnt (Nat.leb (amt b)) pre <= cnt (Nat.leb (amt a)) pre)
      by (apply cnt_mono; intros c E; bools; lia).
    assert (cnt (Nat.leb (amt b)) mid <= cnt (Nat.ltb (amt a)) mid)
      by (apply cnt_mono; intros c E; bools; lia).
    assert (cnt (Nat.ltb (amt b)) post <= cnt (Nat.ltb (amt a)) post)
      by (apply cnt_mono; intros c E; bools; lia).
    lia.
Qed.

Lemma rk_inj : forall l i j, i < length l -> j < length l -> rk l i = rk l j -> i = j.
Proof.
  intros l i j Hi Hj E. destruct (Nat.lt_trichotomy i j) as [H|[H|H]]; [|exact H|].
  - pose proof (rk_order l i j H Hj) as O. destruct (val l j <=? val l i); lia.
  - pose proof (rk_order l j i H Hi) as O. destruct (val l i <=? val l j); lia.
Qed.

Lemma rk_before : forall l i j, i < length l -> j < length l -> rk l i < rk l j -> val l j <= val l i.
Proof.
  intros l i j Hi Hj E. destruct (Nat.lt_trichotomy i j) as [H|[->|H]]; [| lia |].
  - pose proof (rk_order l i j H Hj) as O. destruct (Nat.leb_spec (val l j) (val l i)); lia.
  - pose proof (rk_order l j i H Hi) as O. destruct (Nat.leb_spec (val l i) (val l j)); lia.
Qed.

Lemma NoDup_map_on : forall (f : nat -> nat) s,
  (forall a b, In a s -> In b s -> f a = f b -> a = b) -> NoDup s -> NoDup (map f s).
Proof.
  intros f s H N. induction N as [|a s Ha N IH]; simpl; [constructor|]. constructor.
  - intros Hin. apply in_map_iff in Hin as [b [E Hb]].
    assert (b = a) by (apply H; [right; exact Hb|left; reflexivity|exact E]). subst. contradiction.
  - apply IH. intros x y Hx Hy. apply H; right; assumption.
Qed.

(* ---------- Gagnants ---------- *)
Lemma wins_iff : forall K r l j,
  wins K r l j = true <-> j < length l /\ r <= val l j /\ rk l j < K.
Proof.
  intros. unfold wins, rk, val. destruct (nth_error l j) as [b|] eqn:E.
  - assert (j < length l) by (apply nth_error_Some; congruence).
    rewrite andb_true_iff, Nat.leb_le, Nat.ltb_lt. tauto.
  - apply nth_error_None in E. split; [discriminate|lia].
Qed.

Lemma in_winners : forall K r l j, In j (winners K r l) <-> wins K r l j = true.
Proof.
  intros. unfold winners. rewrite filter_In, in_seq. split; [tauto|].
  intros H. split; [|exact H]. apply wins_iff in H. lia.
Qed.

Lemma winners_nodup : forall K r l, NoDup (winners K r l).
Proof. intros. apply NoDup_filter, seq_NoDup. Qed.

(* Offre réalisable : jamais plus de [K] unités attribuées. *)
Theorem supply : forall K r l, length (winners K r l) <= K.
Proof.
  intros K r l. rewrite <- (length_map (rk l)).
  transitivity (length (seq 0 K)); [|rewrite length_seq; lia].
  apply NoDup_incl_length.
  - apply NoDup_map_on; [|apply winners_nodup].
    intros a b Ha Hb. apply in_winners, wins_iff in Ha. apply in_winners, wins_iff in Hb.
    apply rk_inj; tauto.
  - intros x Hx. apply in_map_iff in Hx as [j [<- Hj]]. apply in_winners, wins_iff in Hj.
    apply in_seq. lia.
Qed.

(* Les rangs sont exactement [0 .. n-1]. *)
Lemma rk_surj : forall l m, m < length l -> exists i, i < length l /\ rk l i = m.
Proof.
  intros l m Hm.
  assert (I : incl (seq 0 (length l)) (map (rk l) (seq 0 (length l)))).
  { apply NoDup_length_incl.
    - apply NoDup_map_on; [|apply seq_NoDup].
      intros a b Ha Hb. apply in_seq in Ha. apply in_seq in Hb. apply rk_inj; lia.
    - rewrite length_map. lia.
    - intros x Hx. apply in_map_iff in Hx as [j [<- Hj]]. apply in_seq in Hj.
      apply in_seq. pose proof (rk_bound l j). lia. }
  destruct (proj1 (in_map_iff _ _ _) (I m ltac:(apply in_seq; lia))) as [i [E Hi]].
  apply in_seq in Hi. exists i. split; [lia|exact E].
Qed.

(* Pas d'unité gâchée : s'il en reste, toute offre atteignant la réserve gagne. *)
Theorem no_waste : forall K r l j b, length (winners K r l) < K ->
  nth_error l j = Some b -> r <= amt b -> wins K r l j = true.
Proof.
  intros K r l j b HW Hj Hr.
  assert (Hjl : j < length l) by (apply nth_error_Some; congruence).
  assert (Vj : val l j = amt b) by (unfold val; rewrite Hj; reflexivity).
  apply wins_iff. split; [exact Hjl|]. split; [lia|].
  destruct (Nat.lt_ge_cases (rk l j) K) as [|Hge]; [assumption|]. exfalso.
  assert (I : incl (seq 0 K) (map (rk l) (winners K r l))).
  { intros m Hm. apply in_seq in Hm. pose proof (rk_bound l j Hjl).
    destruct (rk_surj l m ltac:(lia)) as [i [Hi E]]. apply in_map_iff. exists i.
    split; [exact E|]. apply in_winners, wins_iff. split; [exact Hi|].
    pose proof (rk_before l i j Hi Hjl). lia. }
  apply NoDup_incl_length in I; [|apply seq_NoDup].
  rewrite length_seq, length_map in I. lia.
Qed.

(* Rationalité individuelle : un gagnant ne paie pas plus que son offre. *)
Theorem winner_pays : forall K r l j b, wins K r l j = true -> nth_error l j = Some b ->
  uprice K r l <= amt b.
Proof.
  intros K r l j b W Hj. apply wins_iff in W as [_ [Hr Hrk]].
  unfold rk in Hrk. unfold val in *. rewrite Hj in *.
  destruct (uprice_clearing K r l) as [_ [_ [Hp|Hk]]]; [lia|].
  set (p := uprice K r l) in *.
  destruct (Nat.le_gt_cases p (amt b)) as [|Hlt]; [assumption|]. exfalso.
  apply nth_error_split in Hj as [pre [post [-> <-]]]. rewrite rank_split in Hrk.
  unfold atleast, above in *. rewrite cnt_app, cnt_cons in Hk.
  destruct (Nat.leb_spec p (amt b)); [lia|].
  assert (cnt (Nat.leb p) pre <= cnt (Nat.leb (amt b)) pre)
    by (apply cnt_mono; intros c E; bools; lia).
  assert (cnt (Nat.leb p) post <= cnt (Nat.ltb (amt b)) post)
    by (apply cnt_mono; intros c E; bools; lia).
  lia.
Qed.

(* Sans envie : un perdant atteignant la réserve n'a pas offert plus que le prix. *)
Theorem loser_below : forall K r l j b, wins K r l j = false -> nth_error l j = Some b ->
  r <= amt b -> amt b <= uprice K r l.
Proof.
  intros K r l j b W Hj Hr. unfold wins in W. rewrite Hj in W.
  apply Nat.leb_le in Hr. rewrite Hr in W. simpl in W. apply Nat.ltb_ge in W.
  destruct (uprice_clearing K r l) as [_ [Ha _]]. set (p := uprice K r l) in *.
  destruct (Nat.le_gt_cases (amt b) p) as [|Hlt]; [assumption|]. exfalso.
  apply nth_error_split in Hj as [pre [post [-> <-]]]. rewrite rank_split in W.
  unfold atleast, above in *. rewrite cnt_app, cnt_cons in Ha.
  destruct (Nat.ltb_spec p (amt b)); [|lia].
  assert (cnt (Nat.leb (amt b)) pre <= cnt (Nat.ltb p) pre)
    by (apply cnt_mono; intros c E; bools; lia).
  assert (cnt (Nat.ltb (amt b)) post <= cnt (Nat.ltb p) post)
    by (apply cnt_mono; intros c E; bools; lia).
  lia.
Qed.

(* Départage : la plus ancienne d'abord.  Si une offre gagne, toute offre antérieure au moins égale gagne aussi
   (elle atteint donc la réserve). *)
Theorem earlier_wins : forall K r l i j, wins K r l j = true -> i < j -> val l j <= val l i ->
  wins K r l i = true.
Proof.
  intros K r l i j W Hij Hv. apply wins_iff in W as (Hj & Hr & Hk). apply wins_iff.
  split; [lia|]. split; [lia|].
  pose proof (rk_order l i j Hij Hj) as O. apply Nat.leb_le in Hv. rewrite Hv in O. lia.
Qed.

(* ---------- Efficacité ---------- *)
Lemma sum_incl : forall (f : nat -> nat) s t, NoDup s -> incl s t ->
  list_sum (map f s) <= list_sum (map f t).
Proof.
  intros f s t N. revert t. induction N as [|a s Ha N IH]; intros t I; [simpl; lia|].
  destruct (in_split a t (I a (or_introl eq_refl))) as [t1 [t2 ->]].
  assert (J : incl s (t1 ++ t2)).
  { intros x Hx. assert (In x (t1 ++ a :: t2)) as H by (apply I; right; exact Hx).
    apply in_app_iff in H. apply in_app_iff. destruct H as [H|[->|H]]; auto. contradiction. }
  specialize (IH _ J). rewrite map_app, list_sum_app in *. simpl. lia.
Qed.

Lemma sum_filter : forall (f : nat -> nat) (g : nat -> bool) s,
  (forall j, In j s -> g j = false -> f j = 0) ->
  list_sum (map f (filter g s)) = list_sum (map f s).
Proof.
  induction s as [|a s IH]; intros H; [reflexivity|]. simpl.
  destruct (g a) eqn:E; simpl; rewrite IH by (intros; apply H; simpl; auto).
  - reflexivity.
  - rewrite (H a) by (simpl; auto). reflexivity.
Qed.

(* Les gagnants maximisent la somme des offres parmi les attributions d'au plus [K] unités à des
   offres atteignant la réserve. *)
Theorem efficient : forall K r l s,
  NoDup s -> incl s (seq 0 (length l)) -> length s <= K -> (forall j, In j s -> r <= val l j) ->
  list_sum (map (val l) s) <= list_sum (map (val l) (winners K r l)).
Proof.
  intros K r l s N I Hlen Hr. pose proof (supply K r l) as Hsup.
  assert (V : forall j, j < length l -> nth_error l j = Some (mkbid (bidder (nth j l (mkbid 0 0))) (val l j))).
  { intros j Hj. unfold val. rewrite (nth_error_nth' l (mkbid 0 0) Hj).
    destruct (nth j l (mkbid 0 0)); reflexivity. }
  destruct (Nat.lt_ge_cases (length (winners K r l)) K) as [Hlt|Hge].
  - apply sum_incl; [exact N|]. intros j Hj. apply in_winners.
    pose proof (I j Hj) as Hs. apply in_seq in Hs.
    eapply no_waste; [exact Hlt|apply V; lia|apply Hr; exact Hj].
  - set (p := uprice K r l).
    assert (A : forall t, list_sum (map (val l) t)
                          <= list_sum (map (fun j => val l j - p) t) + p * length t).
    { induction t as [|a t IH]; simpl; [lia|]. lia. }
    assert (B : forall t, (forall j, In j t -> p <= val l j) ->
              list_sum (map (val l) t) = list_sum (map (fun j => val l j - p) t) + p * length t).
    { induction t as [|a t IH]; intros H; simpl; [lia|].
      rewrite IH by (intros; apply H; simpl; auto). specialize (H a (or_introl eq_refl)). lia. }
    assert (C : list_sum (map (fun j => val l j - p) (winners K r l))
                = list_sum (map (fun j => val l j - p) (seq 0 (length l)))).
    { apply sum_filter. intros j Hj W. apply in_seq in Hj.
      destruct (Nat.lt_ge_cases (val l j) r) as [Hb|Hb].
      - destruct (uprice_clearing K r l) as [Hp _]. unfold p. lia.
      - pose proof (loser_below K r l j _ W (V j ltac:(lia)) Hb) as H. simpl in H. unfold p. lia. }
    rewrite (B (winners K r l)).
    + rewrite C. pose proof (A s). pose proof (sum_incl (fun j => val l j - p) s _ N I).
      assert (p * length s <= p * length (winners K r l)) by (apply Nat.mul_le_mono_l; lia). lia.
    + intros j Hj. apply in_winners in Hj. pose proof (Hj) as W. apply wins_iff in W as [Hl _].
      pose proof (winner_pays K r l j _ Hj (V j Hl)) as H. exact H.
Qed.

(* ---------- [K = 1] : l'enchère au second prix ---------- *)
Theorem uclear_one : forall r l,
  uclear 1 r l = match clear r l with NoSale => ([], r) | Sale k p => ([k], p) end.
Proof.
  intros r l. unfold uclear. destruct (clear r l) as [|k p] eqn:E.
  - pose proof (proj1 (no_sale_iff r l) E) as H. f_equal.
    + destruct (winners 1 r l) as [|j w] eqn:W; [reflexivity|]. exfalso.
      assert (In j (winners 1 r l)) as Hj by (rewrite W; left; reflexivity).
      apply in_winners, wins_iff in Hj as [Hl [Hr _]]. unfold val in Hr.
      destruct (nth_error l j) as [b|] eqn:Eb.
      * pose proof (H b (nth_error_In _ _ Eb)). lia.
      * apply nth_error_None in Eb. lia.
    + apply (clearing_unique 1 r l); [apply uprice_clearing|]. split; [lia|]. split; [|auto].
      unfold above. rewrite cnt_zero; [lia|]. intros c Hc. pose proof (H c Hc). bools. lia.
  - destruct (price_second r l k p E) as [b [Hb [Hr [Hp [Ho Hex]]]]].
    destruct (winner_highest r l k p E) as [b' [Hb' [Hmax Hbefore]]].
    rewrite Hb in Hb'. injection Hb' as <-.
    destruct (nth_error_split _ _ Hb) as [pre [post [Hl Hk]]].
    assert (Ho' : others l k = pre ++ post) by (rewrite Hl, <- Hk; apply others_at).
    rewrite Ho' in Ho, Hex.
    assert (Hpre : forall c, In c pre -> amt c < amt b).
    { intros c Hc. apply In_nth_error in Hc as [j Hj].
      assert (j < length pre) by (apply nth_error_Some; congruence).
      apply (Hbefore j c); [lia|]. rewrite Hl, nth_error_app1; assumption. }
    assert (W : wins 1 r l k = true).
    { unfold wins. rewrite Hb. rewrite Hl, <- Hk, rank_split. unfold atleast, above.
      rewrite !cnt_zero.
      - apply andb_true_iff. split; [apply Nat.leb_le; lia|reflexivity].
      - intros c Hc. apply Nat.ltb_ge. apply Hmax. rewrite Hl. apply in_or_app. right. right. exact Hc.
      - intros c Hc. apply Nat.leb_gt. apply Hpre, Hc. }
    f_equal.
    + apply in_winners in W. pose proof (supply 1 r l) as S1.
      destruct (winners 1 r l) as [|j [|j' w]]; [contradiction| |simpl in S1; lia].
      destruct W as [->|[]]. reflexivity.
    + apply (clearing_unique 1 r l); [apply uprice_clearing|]. split; [exact Hr|]. split.
      * unfold above. rewrite Hl, cnt_app, cnt_cons.
        rewrite !(cnt_zero (Nat.ltb p)).
        -- destruct (p <? amt b); lia.
        -- intros c Hc. apply Nat.ltb_ge, Ho, in_or_app. right. exact Hc.
        -- intros c Hc. apply Nat.ltb_ge, Ho, in_or_app. left. exact Hc.
      * destruct Hex as [->|[c [Hc Hcp]]]; [left; reflexivity|right].
        unfold atleast. rewrite Hl, cnt_app, cnt_cons.
        assert (Hcb : Nat.leb p (amt b) = true) by (apply Nat.leb_le; lia). rewrite Hcb.
        assert (Hcc : Nat.leb p (amt c) = true) by (apply Nat.leb_le; lia).
        apply in_app_iff in Hc as [Hc|Hc]; pose proof (cnt_pos (Nat.leb p) _ c Hc Hcc); lia.
Qed.

(* ---------- Vérité (une unité par enchérisseur) ---------- *)
(* Utilité de l'offre en position [j] de valeur [v] : gain moins prix si elle gagne. *)
Definition uutil (v : nat) (o : list nat * nat) (j : nat) : Z :=
  if existsb (Nat.eqb j) (fst o) then (Z.of_nat v - Z.of_nat (snd o))%Z else 0%Z.

Section UTruthful.
  Variables (K r : nat) (pre post : list bid) (i : nat).
  Let k := length pre.
  Let l (x : nat) := lx pre post i x.
  (* Prix de seuil : ne dépend que des autres offres. *)
  Definition thr : nat := uprice (pred K) r (pre ++ post).

  Lemma wins_x : forall x,
    wins K r (l x) k = Nat.leb r x && Nat.ltb (atleast x pre + above x post) K.
  Proof.
    intros x. unfold wins, l, lx, k. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag.
    simpl. rewrite rank_split. reflexivity.
  Qed.

  Lemma thr_win : forall x, wins K r (l x) k = true -> thr <= x /\ uprice K r (l x) = thr.
  Proof.
    intros x W. rewrite wins_x in W. apply andb_true_iff in W as [Hr Hrk]. bools.
    destruct (uprice_clearing (pred K) r (pre ++ post)) as [Ht [Ha Hk]]. fold thr in Ht, Ha, Hk.
    assert (Hx : thr <= x).
    { destruct Hk as [Hk|Hk]; [lia|].
      destruct (Nat.le_gt_cases thr x) as [|Hlt]; [assumption|]. exfalso.
      unfold atleast, above in *. rewrite cnt_app in Hk.
      assert (cnt (Nat.leb thr) pre <= cnt (Nat.leb x) pre)
        by (apply cnt_mono; intros c E; bools; lia).
      assert (cnt (Nat.leb thr) post <= cnt (Nat.ltb x) post)
        by (apply cnt_mono; intros c E; bools; lia).
      lia. }
    split; [exact Hx|].
    apply (clearing_unique K r (l x)); [apply uprice_clearing|]. split; [exact Ht|].
    unfold atleast, above, l, lx in *. rewrite cnt_app in Ha. split.
    - rewrite cnt_app, cnt_cons. simpl amt. destruct (thr <? x); lia.
    - destruct Hk as [Hk|Hk]; [left; exact Hk|right]. rewrite cnt_app in Hk.
      rewrite cnt_app, cnt_cons. simpl amt. apply Nat.leb_le in Hx. rewrite Hx. lia.
  Qed.

  Lemma thr_lose : forall x, 0 < K -> wins K r (l x) k = false -> x <= thr.
  Proof.
    intros x HK W. rewrite wins_x in W.
    destruct (uprice_clearing (pred K) r (pre ++ post)) as [Ht [Ha _]]. fold thr in Ht, Ha.
    destruct (Nat.leb_spec r x) as [Hr|Hr]; [simpl in W|lia]. apply Nat.ltb_ge in W.
    destruct (Nat.le_gt_cases x thr) as [|Hlt]; [assumption|]. exfalso.
    unfold atleast, above in *. rewrite cnt_app in Ha.
    assert (cnt (Nat.leb x) pre <= cnt (Nat.ltb thr) pre)
      by (apply cnt_mono; intros c E; bools; lia).
    assert (cnt (Nat.ltb x) post <= cnt (Nat.ltb thr) post)
      by (apply cnt_mono; intros c E; bools; lia).
    lia.
  Qed.

  Lemma uutil_x : forall v x,
    uutil v (uclear K r (l x)) k
    = if wins K r (l x) k then (Z.of_nat v - Z.of_nat thr)%Z else 0%Z.
  Proof.
    intros v x. unfold uutil, uclear. simpl.
    assert (E : existsb (Nat.eqb k) (winners K r (l x)) = wins K r (l x) k).
    { apply eq_true_iff_eq. rewrite existsb_exists. split.
      - intros [j [Hj E]]. apply Nat.eqb_eq in E. subst j. apply in_winners, Hj.
      - intros W. exists k. split; [apply in_winners, W|apply Nat.eqb_refl]. }
    rewrite E. destruct (wins K r (l x) k) eqn:W; [|reflexivity].
    destruct (thr_win x W) as [_ ->]. reflexivity.
  Qed.

  (* Offrir sa vraie valeur [v] est une stratégie dominante. *)
  Theorem utruthful : forall v x,
    (uutil v (uclear K r (l v)) k >= uutil v (uclear K r (l x)) k)%Z.
  Proof.
    intros v x. rewrite !uutil_x.
    destruct (Nat.eq_dec K 0) as [HK|HK].
    { rewrite !wins_x, HK. simpl Nat.ltb.
      assert (F : forall a, Nat.ltb a 0 = false) by (intros; apply Nat.ltb_ge; lia).
      rewrite !F, !andb_false_r. lia. }
    destruct (wins K r (l v) k) eqn:Ev, (wins K r (l x) k) eqn:Ex.
    - lia.
    - destruct (thr_win v Ev). lia.
    - pose proof (thr_lose v ltac:(lia) Ev). lia.
    - lia.
  Qed.

  Corollary utruthful_nonneg : forall v, (uutil v (uclear K r (l v)) k >= 0)%Z.
  Proof.
    intros v. rewrite uutil_x. destruct (wins K r (l v) k) eqn:Ev; [|lia].
    destruct (thr_win v Ev). lia.
  Qed.
End UTruthful.
