(* Enchère scellée au second prix (Vickrey), un objet, prix de réserve.
   Spécification fonctionnelle, exécutable [clear] et preuves (jalon 1).
   Bibliothèque standard seule, aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool ZArith.
Import ListNotations.

(* ---------- Données ---------- *)
(* Une offre : l'enchérisseur et le montant.  La liste d'offres est dans l'ordre d'arrivée ;
   un gagnant est désigné par sa POSITION dans la liste (pas besoin d'identifiants distincts). *)
Record bid := mkbid { bidder : nat; amt : nat }.

(* Résultat : pas de vente, ou vente à l'offre de position [k] au prix [p]. *)
Inductive outcome := NoSale | Sale (k p : nat).

(* Plus haute offre (0 pour une liste vide). *)
Fixpoint smax (l : list bid) : nat :=
  match l with [] => 0 | b :: t => Nat.max (amt b) (smax t) end.

(* Les autres offres : la liste privée de la position [k]. *)
Definition others (l : list bid) (k : nat) : list bid := firstn k l ++ skipn (S k) l.

(* ---------- Spécification déclarative ---------- *)
(* [first_max l k b] : [b] est en position [k] et c'est la première offre maximale
   (les précédentes sont strictement plus basses, les suivantes plus basses ou égales). *)
Definition first_max (l : list bid) (k : nat) (b : bid) : Prop :=
  nth_error l k = Some b
  /\ (forall j c, j < k -> nth_error l j = Some c -> amt c < amt b)
  /\ (forall j c, k < j -> nth_error l j = Some c -> amt c <= amt b).

(* [valid r l o] : [o] est le résultat de l'enchère de réserve [r] sur [l].
   Pas de vente ssi toutes les offres sont sous la réserve ; sinon l'offre maximale la plus ancienne
   gagne et paie le plus grand des deux : la réserve, la plus haute des autres offres. *)
Definition valid (r : nat) (l : list bid) (o : outcome) : Prop :=
  match o with
  | NoSale => forall j c, nth_error l j = Some c -> amt c < r
  | Sale k p => exists b, first_max l k b /\ r <= amt b /\ p = Nat.max r (smax (others l k))
  end.

(* ---------- Exécutable ---------- *)
(* Position de la première offre de montant [m]. *)
Fixpoint idx_of (m : nat) (l : list bid) : option nat :=
  match l with
  | [] => None
  | b :: t => if Nat.eqb (amt b) m then Some 0 else option_map S (idx_of m t)
  end.

Definition clear (r : nat) (l : list bid) : outcome :=
  let m := smax l in
  if Nat.ltb m r then NoSale
  else match idx_of m l with
       | None => NoSale
       | Some k => Sale k (Nat.max r (smax (others l k)))
       end.

(* ---------- Lemmes sur smax ---------- *)
Lemma smax_ge : forall l c, In c l -> amt c <= smax l.
Proof.
  induction l as [|a t IH]; intros c H; simpl in *; [contradiction|].
  destruct H as [<-|H]; [lia | specialize (IH c H); lia].
Qed.

Lemma smax_le_iff : forall l x, smax l <= x <-> forall c, In c l -> amt c <= x.
Proof.
  induction l as [|a t IH]; intros x; simpl; split; intros H.
  - intros c [].
  - lia.
  - intros c [<-|Hc]; [lia|]. apply (proj1 (IH x)); [lia|exact Hc].
  - assert (amt a <= x) by (apply H; auto).
    assert (smax t <= x) by (apply IH; intros c Hc; apply H; auto). lia.
Qed.

Lemma smax_in : forall l, l <> [] -> exists c, In c l /\ amt c = smax l.
Proof.
  induction l as [|a t IH]; intros H; [congruence|]. simpl.
  destruct t as [|a' t'].
  - exists a. simpl. split; [auto|lia].
  - destruct (IH ltac:(discriminate)) as [c [Hc He]].
    destruct (Nat.le_ge_cases (amt a) (smax (a' :: t'))).
    + exists c. split; [right; exact Hc|lia].
    + exists a. split; [left; reflexivity|lia].
Qed.

Lemma smax_app : forall l1 l2, smax (l1 ++ l2) = Nat.max (smax l1) (smax l2).
Proof.
  induction l1 as [|a t IH]; intros l2; simpl; [lia|]. rewrite IH. lia.
Qed.

Lemma others_at : forall pre c post, others (pre ++ c :: post) (length pre) = pre ++ post.
Proof.
  intros. unfold others.
  assert (H1 : forall pre (post : list bid), firstn (length pre) (pre ++ post) = pre).
  { induction pre0; simpl; intros; [reflexivity|]. rewrite IHpre0; reflexivity. }
  assert (H2 : forall pre (post : list bid), skipn (S (length pre)) (pre ++ c :: post) = post).
  { induction pre0; simpl; intros; [reflexivity|]. apply IHpre0. }
  rewrite H1, H2. reflexivity.
Qed.

Lemma In_others : forall l k c, In c (others l k) -> In c l.
Proof.
  intros l k c H. unfold others in H. apply in_app_iff in H.
  destruct H as [H|H].
  - rewrite <- (firstn_skipn k l). apply in_or_app. left. exact H.
  - rewrite <- (firstn_skipn (S k) l). apply in_or_app. right. exact H.
Qed.

(* ---------- idx_of ---------- *)
Lemma idx_of_spec : forall m l k, idx_of m l = Some k ->
  exists b, nth_error l k = Some b /\ amt b = m
  /\ forall j c, j < k -> nth_error l j = Some c -> amt c <> m.
Proof.
  induction l as [|a t IH]; intros k H; simpl in H; [discriminate|].
  destruct (Nat.eqb (amt a) m) eqn:E.
  - injection H as <-. apply Nat.eqb_eq in E. exists a. simpl.
    split; [reflexivity|]. split; [exact E|]. intros j c Hj; lia.
  - destruct (idx_of m t) as [k'|] eqn:E'; simpl in H; [|discriminate].
    injection H as <-. destruct (IH k' eq_refl) as [b [Hb [Hm Hj]]].
    exists b. simpl. split; [exact Hb|]. split; [exact Hm|].
    intros j c Hjk Hc. destruct j as [|j].
    + simpl in Hc. injection Hc as <-. apply Nat.eqb_neq in E. exact E.
    + simpl in Hc. apply (Hj j c); [lia|exact Hc].
Qed.

Lemma idx_of_some : forall m l, (exists c, In c l /\ amt c = m) -> exists k, idx_of m l = Some k.
Proof.
  induction l as [|a t IH]; intros [c [Hc Hm]]; [contradiction|]. simpl.
  destruct (Nat.eqb (amt a) m) eqn:E; [exists 0; reflexivity|].
  destruct Hc as [<-|Hc]; [apply Nat.eqb_neq in E; congruence|].
  destruct (IH (ex_intro _ c (conj Hc Hm))) as [k Hk]. rewrite Hk. exists (S k). reflexivity.
Qed.

(* ---------- Correction de [clear] ---------- *)
Theorem clear_valid : forall r l, valid r l (clear r l).
Proof.
  intros r l. unfold clear.
  destruct (Nat.ltb (smax l) r) eqn:E.
  - apply Nat.ltb_lt in E. simpl. intros j c Hc.
    pose proof (smax_ge l c (nth_error_In _ _ Hc)). lia.
  - apply Nat.ltb_ge in E.
    destruct (idx_of (smax l) l) as [k|] eqn:Ek.
    + destruct (idx_of_spec _ _ _ Ek) as [b [Hb [Hm Hj]]]. simpl.
      exists b. split; [|split; [lia|reflexivity]].
      unfold first_max. split; [exact Hb|]. split.
      * intros j c Hjk Hc. pose proof (smax_ge l c (nth_error_In _ _ Hc)).
        pose proof (Hj j c Hjk Hc). lia.
      * intros j c Hjk Hc. pose proof (smax_ge l c (nth_error_In _ _ Hc)). lia.
    + simpl. intros j c Hc.
      exfalso. destruct (idx_of_some (smax l) l) as [k Hk].
      * destruct (smax_in l) as [c' Hc']; [|exists c'; exact Hc'].
        intro Hnil. subst. destruct j; discriminate.
      * congruence.
Qed.

(* Le résultat est déterminé par la spécification. *)
Theorem valid_unique : forall r l o1 o2, valid r l o1 -> valid r l o2 -> o1 = o2.
Proof.
  intros r l [|k p] [|k' p'] H1 H2; simpl in *; try reflexivity.
  - destruct H2 as [b [[Hb _] [Hr _]]]. pose proof (H1 k' b Hb). lia.
  - destruct H1 as [b [[Hb _] [Hr _]]]. pose proof (H2 k b Hb). lia.
  - destruct H1 as [b [[Hb [Hlt Hgt]] [Hr ->]]].
    destruct H2 as [b' [[Hb' [Hlt' Hgt']] [Hr' ->]]].
    assert (k = k') as <-.
    { destruct (Nat.lt_trichotomy k k') as [Hk|[Hk|Hk]]; [|exact Hk|].
      - pose proof (Hlt' k b Hk Hb). pose proof (Hgt k' b' Hk Hb'). lia.
      - pose proof (Hlt k' b' Hk Hb'). pose proof (Hgt' k b Hk Hb). lia. }
    reflexivity.
Qed.

Corollary clear_unique : forall r l o, valid r l o -> clear r l = o.
Proof. intros. exact (valid_unique r l _ _ (clear_valid r l) H). Qed.

(* ---------- Propriétés du résultat ---------- *)
(* Allocation réalisable : un seul gagnant, qui est une offre de la liste. *)
Theorem feasible : forall r l k p, clear r l = Sale k p ->
  exists b, nth_error l k = Some b /\ k < length l.
Proof.
  intros r l k p H. pose proof (clear_valid r l) as V. rewrite H in V. simpl in V.
  destruct V as [b [[Hb _] _]]. exists b. split; [exact Hb|]. apply nth_error_Some. congruence.
Qed.

(* Le gagnant a une offre maximale, et c'est la plus ancienne des offres maximales. *)
Theorem winner_highest : forall r l k p, clear r l = Sale k p ->
  exists b, nth_error l k = Some b /\ (forall c, In c l -> amt c <= amt b)
  /\ (forall j c, j < k -> nth_error l j = Some c -> amt c < amt b).
Proof.
  intros r l k p H. pose proof (clear_valid r l) as V. rewrite H in V. simpl in V.
  destruct V as [b [[Hb [Hlt Hgt]] _]]. exists b. split; [exact Hb|]. split.
  - intros c Hc. apply In_nth_error in Hc as [j Hj].
    destruct (Nat.lt_trichotomy j k) as [Hk|[->|Hk]].
    + pose proof (Hlt j c Hk Hj). lia.
    + rewrite Hb in Hj. injection Hj as <-. lia.
    + exact (Hgt j c Hk Hj).
  - exact Hlt.
Qed.

(* Aucune vente en dessous de la réserve ; sans vente, aucune offre n'atteint la réserve. *)
Theorem no_sale_iff : forall r l, clear r l = NoSale <-> forall c, In c l -> amt c < r.
Proof.
  intros r l. split.
  - intros H c Hc. pose proof (clear_valid r l) as V. rewrite H in V. simpl in V.
    apply In_nth_error in Hc as [j Hj]. exact (V j c Hj).
  - intros H. apply clear_unique. simpl. intros j c Hc. apply H. exact (nth_error_In _ _ Hc).
Qed.

(* Vérité du second prix : le prix est la plus haute des autres offres, ou la réserve si elle est plus haute ;
   il ne dépasse pas l'offre du gagnant (rationalité individuelle) et atteint la réserve. *)
Theorem price_second : forall r l k p, clear r l = Sale k p ->
  exists b, nth_error l k = Some b
  /\ r <= p /\ p <= amt b
  /\ (forall c, In c (others l k) -> amt c <= p)
  /\ (p = r \/ exists c, In c (others l k) /\ amt c = p).
Proof.
  intros r l k p H. pose proof (clear_valid r l) as V. rewrite H in V. simpl in V.
  destruct V as [b [[Hb [Hlt Hgt]] [Hr Hp]]]. exists b. split; [exact Hb|].
  assert (Hall : forall c, In c l -> amt c <= amt b).
  { intros c Hc. apply In_nth_error in Hc as [j Hj].
    destruct (Nat.lt_trichotomy j k) as [Hk|[->|Hk]].
    - pose proof (Hlt j c Hk Hj). lia.
    - rewrite Hb in Hj. injection Hj as <-. lia.
    - exact (Hgt j c Hk Hj). }
  assert (Hsm : smax (others l k) <= amt b).
  { apply smax_le_iff. intros c Hc. apply Hall, In_others with k. exact Hc. }
  repeat split.
  - lia.
  - lia.
  - intros c Hc. pose proof (smax_ge _ c Hc). lia.
  - destruct (Nat.le_ge_cases r (smax (others l k))) as [Hle|Hle].
    + assert (Hn : others l k = [] \/ others l k <> [])
        by (destruct (others l k); [left; reflexivity|right; discriminate]).
      destruct Hn as [Hn|Hn].
      * left. rewrite Hn in Hp. simpl in Hp. lia.
      * right. destruct (smax_in (others l k) Hn) as [c [Hc He]].
        exists c. split; [exact Hc|]. lia.
    + left. lia.
Qed.

(* Paiements : seul le gagnant paie, et le prix ; la somme des paiements est la recette du vendeur. *)
Definition payment (o : outcome) (j : nat) : nat :=
  match o with Sale k p => if Nat.eqb k j then p else 0 | NoSale => 0 end.

Definition revenue (l : list bid) (o : outcome) : nat :=
  list_sum (map (payment o) (seq 0 (length l))).

Lemma revenue_aux : forall o n,
  list_sum (map (payment o) (seq 0 n)) = match o with Sale k p => if Nat.ltb k n then p else 0 | NoSale => 0 end.
Proof.
  intros [|k p] n; [|induction n as [|n IH]].
  - induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app, list_sum_app, IH. simpl. lia.
  - reflexivity.
  - rewrite seq_S, map_app, list_sum_app, IH. simpl. unfold payment.
    destruct (Nat.ltb k n) eqn:E1; destruct (Nat.ltb k (S n)) eqn:E2; destruct (Nat.eqb k n) eqn:E3;
      try rewrite Nat.ltb_lt in *; try rewrite Nat.ltb_ge in *;
      try rewrite Nat.eqb_eq in *; try rewrite Nat.eqb_neq in *; lia.
Qed.

(* Équilibre budgétaire : la recette du vendeur est le prix (atteignant la réserve) en cas de vente, 0 sinon ;
   les perdants ne paient rien, et le gagnant ne paie jamais plus que son offre. *)
Theorem budget : forall r l,
  match clear r l with
  | NoSale => revenue l NoSale = 0
  | Sale k p => revenue l (Sale k p) = p /\ r <= p
                /\ (forall j, j <> k -> payment (Sale k p) j = 0)
                /\ (exists b, nth_error l k = Some b /\ payment (Sale k p) k <= amt b)
  end.
Proof.
  intros r l. destruct (clear r l) as [|k p] eqn:E; [unfold revenue; rewrite revenue_aux; reflexivity|].
  destruct (price_second r l k p E) as [b [Hb [Hr [Hp _]]]].
  pose proof (feasible r l k p E) as [b' [Hb' Hlen]].
  repeat split.
  - unfold revenue. rewrite revenue_aux. apply Nat.ltb_lt in Hlen. rewrite Hlen. reflexivity.
  - exact Hr.
  - intros j Hj. simpl. destruct (Nat.eqb k j) eqn:Ee; [apply Nat.eqb_eq in Ee; congruence|reflexivity].
  - exists b. split; [exact Hb|]. simpl. rewrite Nat.eqb_refl. exact Hp.
Qed.

(* ---------- Compatibilité des incitations ---------- *)
(* Utilité de l'enchérisseur en position [k] de valeur [v] : gain moins paiement. *)
Definition util (v : nat) (o : outcome) (k : nat) : Z :=
  match o with
  | Sale k' p => if Nat.eqb k' k then (Z.of_nat v - Z.of_nat p)%Z else 0%Z
  | NoSale => 0%Z
  end.

Section Truthful.
  Variables (r : nat) (pre post : list bid) (i : nat).

  Definition lx (x : nat) : list bid := pre ++ mkbid i x :: post.
  Let k := length pre.
  Definition p0 : nat := Nat.max r (smax (pre ++ post)).

  (* Condition de victoire de l'offre [x] en position [k] : atteint la réserve, bat strictement les
     précédentes, égale ou bat les suivantes.  Elle ne dépend pas du prix. *)
  Definition condb (x : nat) : bool :=
    Nat.leb r x
    && forallb (fun c => Nat.ltb (amt c) x) pre
    && forallb (fun c => Nat.leb (amt c) x) post.

  Lemma condb_iff : forall x, condb x = true <->
    r <= x /\ (forall c, In c pre -> amt c < x) /\ (forall c, In c post -> amt c <= x).
  Proof.
    intros x. unfold condb. rewrite !andb_true_iff, !forallb_forall, Nat.leb_le.
    split.
    - intros [[H1 H2] H3]. split; [exact H1|]. split.
      + intros c Hc. apply Nat.ltb_lt. apply H2, Hc.
      + intros c Hc. apply Nat.leb_le. apply H3, Hc.
    - intros [H1 [H2 H3]]. split; [split; [exact H1|]|].
      + intros c Hc. apply Nat.ltb_lt. apply H2, Hc.
      + intros c Hc. apply Nat.leb_le. apply H3, Hc.
  Qed.

  Lemma nth_pre : forall x j c, j < k -> nth_error (lx x) j = Some c -> In c pre.
  Proof.
    intros x j c Hj H. unfold lx in H. rewrite nth_error_app1 in H by exact Hj.
    exact (nth_error_In _ _ H).
  Qed.

  Lemma nth_post : forall x j c, k < j -> nth_error (lx x) j = Some c -> In c post.
  Proof.
    intros x j c Hj H. unfold lx in H. rewrite nth_error_app2 in H by (unfold k in Hj; lia).
    destruct (j - length pre) as [|m] eqn:E; [unfold k in Hj; lia|].
    simpl in H. exact (nth_error_In _ _ H).
  Qed.

  Lemma nth_at : forall x, nth_error (lx x) k = Some (mkbid i x).
  Proof.
    intros x. unfold lx, k. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  Qed.

  Lemma win_cond : forall x, condb x = true -> clear r (lx x) = Sale k p0.
  Proof.
    intros x H. apply clear_unique. simpl.
    apply condb_iff in H as [Hr [Hpre Hpost]].
    exists (mkbid i x). split; [|split; [exact Hr|]].
    - unfold first_max. split; [apply nth_at|]. split.
      + intros j c Hj Hc. exact (Hpre c (nth_pre x j c Hj Hc)).
      + intros j c Hj Hc. exact (Hpost c (nth_post x j c Hj Hc)).
    - unfold p0, lx, k. rewrite others_at. reflexivity.
  Qed.

  Lemma lose_cond : forall x, condb x = false -> forall p, clear r (lx x) <> Sale k p.
  Proof.
    intros x H p Hc. pose proof (clear_valid r (lx x)) as V. rewrite Hc in V. simpl in V.
    destruct V as [b [[Hb [Hlt Hgt]] [Hr _]]].
    pose proof (nth_at x) as Hat. fold k in Hb. rewrite Hat in Hb. injection Hb as <-.
    assert (condb x = true) as Ht.
    { apply condb_iff. simpl in Hr. split; [exact Hr|]. split.
      - intros c Hcp. apply In_nth_error in Hcp as [j Hj].
        assert (Hjl : j < k) by (unfold k; apply nth_error_Some; congruence).
        apply (Hlt j c Hjl). unfold lx. rewrite nth_error_app1 by exact Hjl. exact Hj.
      - intros c Hcp. apply In_nth_error in Hcp as [j Hj].
        apply (Hgt (S (k + j)) c); [lia|]. unfold lx.
        rewrite nth_error_app2 by (unfold k; lia).
        replace (S (k + j) - length pre) with (S j) by (unfold k; lia). exact Hj. }
    congruence.
  Qed.

  Lemma util_x : forall v x,
    util v (clear r (lx x)) k = if condb x then (Z.of_nat v - Z.of_nat p0)%Z else 0%Z.
  Proof.
    intros v x. destruct (condb x) eqn:E.
    - rewrite (win_cond x E). simpl. rewrite Nat.eqb_refl. reflexivity.
    - destruct (clear r (lx x)) as [|k' p] eqn:Ec; [reflexivity|]. simpl.
      destruct (Nat.eqb k' k) eqn:Ee; [|reflexivity].
      apply Nat.eqb_eq in Ee. subst. exfalso. exact (lose_cond x E p Ec).
  Qed.

  Lemma cond_le : forall v, condb v = true -> p0 <= v.
  Proof.
    intros v H. apply condb_iff in H as [Hr [Hpre Hpost]]. unfold p0.
    assert (smax (pre ++ post) <= v).
    { rewrite smax_app. apply Nat.max_lub; apply smax_le_iff.
      - intros c Hc. pose proof (Hpre c Hc). lia.
      - exact Hpost. }
    lia.
  Qed.

  Lemma not_cond_ge : forall v, condb v = false -> v <= p0.
  Proof.
    intros v H. destruct (Nat.le_gt_cases v p0) as [|Hgt]; [assumption|]. exfalso.
    assert (Ht : condb v = true).
    { apply condb_iff. unfold p0 in Hgt. split; [lia|]. split.
      - intros c Hc. pose proof (smax_ge (pre ++ post) c (in_or_app _ _ _ (or_introl Hc))). lia.
      - intros c Hc. pose proof (smax_ge (pre ++ post) c (in_or_app _ _ _ (or_intror Hc))). lia. }
    congruence.
  Qed.

  (* Dire sa vraie valeur [v] est une stratégie dominante : aucune autre offre [x], quelles que soient
     les offres des autres, ne donne une meilleure utilité. *)
  Theorem truthful : forall v x,
    (util v (clear r (lx v)) k >= util v (clear r (lx x)) k)%Z.
  Proof.
    intros v x. rewrite !util_x.
    destruct (condb v) eqn:Ev, (condb x) eqn:Ex.
    - lia.
    - pose proof (cond_le v Ev). lia.
    - pose proof (not_cond_ge v Ev). lia.
    - lia.
  Qed.

  (* Conséquence : un enchérisseur sincère n'a jamais d'utilité négative. *)
  Corollary truthful_nonneg : forall v, (util v (clear r (lx v)) k >= 0)%Z.
  Proof.
    intros v. rewrite util_x. destruct (condb v) eqn:Ev; [|lia].
    pose proof (cond_le v Ev). lia.
  Qed.
End Truthful.
