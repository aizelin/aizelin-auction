(* Propriétés économiques de l'enchère à prix uniforme : unités vendues, monotonie, prix critique,
   effet de la concurrence sur le prix et la recette, coalitions munies de fausses identités.
   Énoncés sur la spécification ([uclear], [clear]) ; contre-exemples calculés.  Bibliothèque standard,
   aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool ZArith Permutation.
Import ListNotations.
From AizelinAuction Require Import Auction Uniform Limits.

(* ---------- Unités vendues ---------- *)
Lemma count_seq : forall (g : bid -> bool) l,
  length (filter (fun j => match nth_error l j with Some b => g b | None => false end) (seq 0 (length l)))
  = length (filter g l).
Proof.
  intros g. induction l as [|b l IH]; [reflexivity|].
  set (F := fun j => match nth_error (b :: l) j with Some b => g b | None => false end).
  assert (F0 : F 0 = g b) by reflexivity.
  assert (H : length (filter F (map S (seq 0 (length l)))) = length (filter g l)).
  { rewrite <- IH. generalize (seq 0 (length l)) as s.
    induction s as [|a s IHs]; [reflexivity|]. cbn [map filter].
    assert (FS : F (S a) = match nth_error l a with Some b => g b | None => false end) by reflexivity.
    rewrite FS. destruct (nth_error l a) as [c|]; [destruct (g c)|]; cbn [length]; rewrite IHs; reflexivity. }
  change (seq 0 (length (b :: l))) with (0 :: seq 1 (length l)). rewrite <- seq_shift.
  cbn [filter]. rewrite F0. destruct (g b); cbn [length]; rewrite H; reflexivity.
Qed.

Lemma cnt_filter_length : forall f l, cnt f l = length (filter (fun b => f (amt b)) l).
Proof.
  intros f l. induction l as [|b l IH]; [reflexivity|]. rewrite cnt_cons, IH. simpl.
  destruct (f (amt b)); reflexivity.
Qed.

(* Le nombre d'unités vendues : [K], ou le nombre d'offres atteignant la réserve s'il est plus petit. *)
Theorem units_sold : forall K r l, length (winners K r l) = Nat.min K (atleast r l).
Proof.
  intros K r l. pose proof (supply K r l) as Sup.
  set (g := fun j => match nth_error l j with Some b => Nat.leb r (amt b) | None => false end).
  assert (A : atleast r l = length (filter g (seq 0 (length l)))).
  { unfold atleast. rewrite cnt_filter_length. symmetry. exact (count_seq (fun b => Nat.leb r (amt b)) l). }
  assert (U : length (winners K r l) <= atleast r l).
  { rewrite A. apply NoDup_incl_length; [apply winners_nodup|]. intros j Hj. apply in_winners in Hj.
    pose proof (proj1 (wins_iff K r l j) Hj) as (Hl & _ & _).
    apply filter_In. split; [apply in_seq; lia|]. unfold g. unfold wins in Hj.
    destruct (nth_error l j); [|discriminate]. apply andb_true_iff in Hj. tauto. }
  destruct (Nat.lt_ge_cases (length (winners K r l)) K) as [L|L]; [|lia].
  assert (E : atleast r l <= length (winners K r l)).
  { rewrite A. apply NoDup_incl_length; [apply NoDup_filter, seq_NoDup|]. intros j Hj.
    apply filter_In in Hj as [_ Hj]. unfold g in Hj.
    destruct (nth_error l j) as [b|] eqn:Eb; [|discriminate]. apply Nat.leb_le in Hj.
    apply in_winners. exact (no_waste K r l j b L Eb Hj). }
  lia.
Qed.

(* ---------- Comparaison de listes d'offres ---------- *)
(* [l'] domine [l] : à tout seuil, au moins autant d'offres l'atteignent. *)
Definition dominates (l' l : list bid) : Prop := forall t, atleast t l <= atleast t l'.

Lemma above_atleast : forall p l, above p l = atleast (S p) l.
Proof. reflexivity. Qed.

Lemma dominates_raise : forall l l', Forall2 (fun b b' => amt b <= amt b') l l' -> dominates l' l.
Proof.
  intros l l' F t. unfold atleast. induction F as [|b b' l l' H F IH]; [reflexivity|].
  rewrite !cnt_cons. destruct (Nat.leb_spec t (amt b)), (Nat.leb_spec t (amt b')); lia.
Qed.

Lemma dominates_add : forall pre post b, dominates (pre ++ b :: post) (pre ++ post).
Proof. intros pre post b t. unfold atleast. rewrite !cnt_app, cnt_cons. lia. Qed.

Lemma raise_firstn_skipn : forall l l', Forall2 (fun b b' => amt b <= amt b') l l' -> forall n,
  Forall2 (fun b b' => amt b <= amt b') (firstn n l) (firstn n l') /\
  Forall2 (fun b b' => amt b <= amt b') (skipn n l) (skipn n l').
Proof.
  intros l l' F. induction F as [|b b' l l' H F IH]; intros [|n]; simpl; repeat constructor; auto; apply IH.
Qed.

(* Augmenter des offres ne fait baisser aucun rang. *)
Lemma rank_raise : forall l l' j z, Forall2 (fun b b' => amt b <= amt b') l l' -> rank l j z <= rank l' j z.
Proof.
  intros l l' j z F. unfold rank. rewrite !above_atleast.
  pose proof (dominates_raise _ _ (proj1 (raise_firstn_skipn l l' F j)) z).
  pose proof (dominates_raise _ _ (proj2 (raise_firstn_skipn l l' F (S j))) (S z)). lia.
Qed.

Lemma raise_one : forall pre post i x y, x <= y ->
  Forall2 (fun b b' => amt b <= amt b') (lx pre post i x) (lx pre post i y).
Proof.
  intros pre post i x y H. unfold lx. induction pre as [|b p IH]; simpl; constructor; auto.
  induction post; constructor; auto.
Qed.

(* ---------- Offre d'un seul enchérisseur : monotonie et prix critique ---------- *)
Section OneBid.
  Variables (K r : nat) (pre post : list bid) (i : nat).
  Let k := length pre.
  Let l (x : nat) := lx pre post i x.

  Lemma wins_lx : forall x,
    wins K r (lx pre post i x) (length pre) = Nat.leb r x && Nat.ltb (atleast x pre + above x post) K.
  Proof. intros x. exact (wins_x K r pre post i x). Qed.

  (* Augmenter une offre gagnante la laisse gagnante. *)
  Theorem win_monotone : forall x y, x <= y -> wins K r (l x) k = true -> wins K r (l y) k = true.
  Proof.
    intros x y Hxy W. unfold l, k in *. rewrite wins_lx in *. apply andb_true_iff in W as [Hr Hk].
    apply Nat.leb_le in Hr. apply Nat.ltb_lt in Hk. apply andb_true_iff.
    split; [apply Nat.leb_le; lia|apply Nat.ltb_lt]. unfold atleast, above in *.
    assert (cnt (Nat.leb y) pre <= cnt (Nat.leb x) pre) by (apply cnt_mono; intros c E; bools; lia).
    assert (cnt (Nat.ltb y) post <= cnt (Nat.ltb x) post) by (apply cnt_mono; intros c E; bools; lia).
    lia.
  Qed.

  (* Prix critique [thr], fixé par les seules autres offres : au-dessus on gagne, au-dessous on perd, et
     c'est le prix payé.  À égalité avec [thr], l'ancienneté décide. *)
  Theorem critical_price : 0 < K -> forall x,
    (thr K r pre post < x -> wins K r (l x) k = true) /\
    (x < thr K r pre post -> wins K r (l x) k = false) /\
    (wins K r (l x) k = true -> uprice K r (l x) = thr K r pre post).
  Proof.
    intros HK x. unfold l, k.
    assert (T : wins K r (lx pre post i x) (length pre) = true ->
      thr K r pre post <= x /\ uprice K r (lx pre post i x) = thr K r pre post)
      by exact (thr_win K r pre post i x).
    assert (L : wins K r (lx pre post i x) (length pre) = false -> x <= thr K r pre post)
      by exact (thr_lose K r pre post i x HK).
    destruct (wins K r (lx pre post i x) (length pre)).
    - destruct (T eq_refl) as [T1 T2]. split; [reflexivity|]. split; intros; [lia|exact T2].
    - specialize (L eq_refl). split; [intros; lia|]. split; [reflexivity|discriminate].
  Qed.

  Lemma others_win_le : forall x y j, x <= y -> wins K r (l x) k = true ->
    wins K r (l y) j = true -> wins K r (l x) j = true.
  Proof.
    intros x y j Hxy Wx W. destruct (Nat.eq_dec j k) as [->|Hj]; [exact Wx|].
    assert (V : val (l x) j = val (l y) j).
    { unfold val, l, lx, k in *. destruct (Nat.lt_ge_cases j (length pre)) as [H|H].
      - rewrite !nth_error_app1 by exact H. reflexivity.
      - rewrite !nth_error_app2 by exact H. destruct (j - length pre) eqn:E; [lia|reflexivity]. }
    apply wins_iff in W as (H1 & H2 & H3). apply wins_iff. unfold rk in *. rewrite V.
    pose proof (rank_raise (l x) (l y) j (val (l y) j) (raise_one pre post i x y Hxy)).
    split; [|split; lia]. unfold l, lx in *. rewrite length_app in *. exact H1.
  Qed.

  (* Tant qu'elle gagne, le montant d'une offre ne change rien : ni le prix, ni les autres gagnants. *)
  Theorem winner_bid_irrelevant : forall x y,
    wins K r (l x) k = true -> wins K r (l y) k = true -> uclear K r (l x) = uclear K r (l y).
  Proof.
    assert (Le : forall x y, x <= y -> wins K r (l x) k = true -> uclear K r (l x) = uclear K r (l y)).
    { intros x y Hxy Wx. pose proof (win_monotone x y Hxy Wx) as Wy.
      assert (I : incl (winners K r (l y)) (winners K r (l x))).
      { intros j Hj. apply in_winners in Hj. apply in_winners. exact (others_win_le x y j Hxy Wx Hj). }
      (* Même nombre d'unités vendues : l'inclusion est une égalité. *)
      assert (N : length (winners K r (l x)) <= length (winners K r (l y))).
      { rewrite !units_sold. unfold l, lx, atleast. rewrite !cnt_app, !cnt_cons. cbn [amt].
        unfold l, k in Wx. rewrite wins_lx in Wx. apply andb_true_iff in Wx as [Hr _]. rewrite Hr.
        apply Nat.leb_le in Hr. destruct (Nat.leb_spec r y); lia. }
      pose proof (NoDup_length_incl (winners_nodup K r (l y)) N I) as I'.
      unfold uclear. f_equal.
      - unfold winners at 1 2.
        replace (length (l y)) with (length (l x)) by (unfold l, lx; rewrite !length_app; reflexivity).
        apply filter_ext. intros j. apply eq_true_iff_eq. rewrite <- !in_winners. split; [apply I'|apply I].
      - unfold l, k in *. destruct (thr_win K r pre post i x Wx) as [_ ->].
        destruct (thr_win K r pre post i y Wy) as [_ ->]. reflexivity. }
    intros x y Wx Wy. destruct (Nat.le_ge_cases x y) as [H|H]; [auto|symmetry; auto].
  Qed.
End OneBid.

(* Même énoncé au second prix : augmenter l'offre gagnante ne change ni le gagnant ni le prix. *)
Theorem clear_raise_winner : forall r pre post i x y p, x <= y ->
  clear r (lx pre post i x) = Sale (length pre) p -> clear r (lx pre post i y) = Sale (length pre) p.
Proof.
  intros r pre post i x y p Hxy H.
  assert (C : condb r pre post x = true).
  { destruct (condb r pre post x) eqn:E; [reflexivity|]. exfalso. exact (lose_cond r pre post i x E p H). }
  assert (E : forall z, condb r pre post z = true -> clear r (lx pre post i z) = Sale (length pre) (p0 r pre post))
    by exact (win_cond r pre post i).
  rewrite (E x C) in H. rewrite <- H. apply E.
  apply condb_iff in C as (H1 & H2 & H3). apply condb_iff. split; [lia|]. split; intros c Hc.
  - specialize (H2 c Hc). lia.
  - specialize (H3 c Hc). lia.
Qed.

(* Témoin et limites : 9 porté à 20 ne change rien ; un perdant qui passe de 5 à 7, sans gagner, fait
   monter le prix des autres de 5 à 7 ; un gagnant qui baisse trop son offre perd. *)
Example loser_moves_price :
  uclear 2 0 [B 1 9; B 2 8; B 3 5] = ([0; 1], 5) /\ uclear 2 0 [B 1 20; B 2 8; B 3 5] = ([0; 1], 5) /\
  uclear 2 0 [B 1 9; B 2 8; B 3 7] = ([0; 1], 7) /\ uclear 2 0 [B 1 4; B 2 8; B 3 5] = ([1; 2], 4).
Proof. vm_compute. repeat split. Qed.

(* Le choix du premier perdant est essentiel : au prix de la dernière offre gagnante, un gagnant sincère
   (valeur 8, prix 8, utilité 0) gagne 2 en offrant 6. *)
Definition last_winner_price (K r : nat) (l : list bid) : nat := uprice (pred K) r l.
Example last_winner_price_not_truthful :
  let o x := (winners 2 0 [B 1 9; B 2 x; B 3 5], last_winner_price 2 0 [B 1 9; B 2 x; B 3 5]) in
  o 8 = ([0; 1], 8) /\ o 6 = ([0; 1], 6) /\ uutil 8 (o 8) 1 = 0%Z /\ uutil 8 (o 6) 1 = 2%Z.
Proof. vm_compute. repeat split. Qed.

(* ---------- Concurrence : prix et recette ---------- *)
(* Le prix croît avec la concurrence et avec la réserve, et décroît avec le nombre d'unités. *)
Theorem uprice_mono : forall K K' r r' l l', K' <= K -> r <= r' -> dominates l' l ->
  uprice K r l <= uprice K' r' l'.
Proof.
  intros K K' r r' l l' HK Hr D.
  destruct (uprice_clearing K r l) as (_ & _ & Hq). destruct (uprice_clearing K' r' l') as (Hr' & Ha & _).
  set (q := uprice K r l) in *. set (p := uprice K' r' l') in *.
  destruct (Nat.le_gt_cases q p) as [|Hlt]; [assumption|]. exfalso.
  destruct Hq as [Hq|Hq]; [lia|]. rewrite above_atleast in Ha. pose proof (D q).
  assert (atleast q l' <= atleast (S p) l') by (unfold atleast; apply cnt_mono; intros a E; bools; lia).
  lia.
Qed.

(* À réserve et unités fixées, la recette ne baisse jamais quand la concurrence augmente. *)
Theorem urevenue_mono : forall K r l l', dominates l' l ->
  urevenue (uclear K r l) <= urevenue (uclear K r l').
Proof.
  intros K r l l' D. unfold urevenue, uclear. cbn [fst snd]. rewrite !units_sold. pose proof (D r).
  apply Nat.mul_le_mono; [lia|]. apply uprice_mono; auto.
Qed.

Corollary raise_bids : forall K r l l', Forall2 (fun b b' => amt b <= amt b') l l' ->
  uprice K r l <= uprice K r l' /\ urevenue (uclear K r l) <= urevenue (uclear K r l').
Proof.
  intros K r l l' F. apply dominates_raise in F. split; [apply uprice_mono; auto|apply urevenue_mono; exact F].
Qed.

Corollary extra_bid : forall K r pre post b,
  uprice K r (pre ++ post) <= uprice K r (pre ++ b :: post) /\
  urevenue (uclear K r (pre ++ post)) <= urevenue (uclear K r (pre ++ b :: post)).
Proof.
  intros. pose proof (dominates_add pre post b) as D.
  split; [apply uprice_mono; auto|apply urevenue_mono; exact D].
Qed.

(* La recette, elle, n'est monotone ni en le nombre d'unités (0, puis 8, puis 0) ni en la réserve
   (8, puis 9, puis 0). *)
Example revenue_not_monotone :
  let l := [B 1 10; B 2 8] in
  urevenue (uclear 0 0 l) = 0 /\ urevenue (uclear 1 0 l) = 8 /\ urevenue (uclear 2 0 l) = 0 /\
  urevenue (uclear 1 9 l) = 9 /\ urevenue (uclear 1 11 l) = 0.
Proof. vm_compute. repeat split. Qed.

(* ---------- Coalitions avec fausses identités, retraits et ajouts d'offres ---------- *)
Section Coalition.
  (* [who id] : la personne derrière l'identité [id] ; [C] : les personnes de la coalition. *)
  Variables (who : nat -> nat) (C : nat -> bool).
  Definition person (b : bid) : nat := who (bidder b).
  Definition ids (m : nat) (id : nat) : bool := Nat.eqb (who id) m.
  Definition inside (b : bid) : bool := C (person b).
  Definition outside (b : bid) : bool := negb (C (person b)).

  (* Une offre par membre : l'auteur d'une offre sincère a au moins 0, et au moins valeur moins prix. *)
  Lemma sincere_payoff : forall K r l b, NoDup (map person (filter inside l)) -> inside b = true -> In b l ->
    let u := payoff (ids (person b)) [amt b] l (uclear K r l) in
    (0 <= u)%Z /\ (Z.of_nat (amt b) - Z.of_nat (uprice K r l) <= u)%Z.
  Proof.
    intros K r l b N HC Hb. apply in_split in Hb as [pre [post E]]. destruct b as [i v]. simpl amt.
    change (pre ++ mkbid i v :: post) with (lx pre post i v) in E.
    assert (Ho : forall c, In c (pre ++ post) -> ids (person (mkbid i v)) (bidder c) = false).
    { intros c Hc. unfold ids. apply Nat.eqb_neq. intros H. rewrite E in N. unfold lx in N.
      rewrite filter_app in N. cbn [filter] in N. rewrite HC in N. rewrite map_app in N. cbn [map] in N.
      apply NoDup_remove_2 in N. apply N. rewrite <- map_app, <- filter_app, <- H.
      apply (in_map person _ c). apply filter_In. split; [exact Hc|].
      change (C (who (bidder c)) = true). rewrite H. exact HC. }
    assert (Hi : ids (person (mkbid i v)) i = true) by apply Nat.eqb_refl.
    subst l. cbv zeta. unfold payoff. rewrite (units_single K r _ pre post i v Hi Ho).
    pose proof (wins_or_below K r (lx pre post i v) (length pre)) as D.
    assert (V : val (lx pre post i v) (length pre) = v) by (unfold lx; rewrite val_split; reflexivity).
    rewrite V in D. specialize (D ltac:(unfold lx; rewrite length_app; simpl; lia)).
    unfold uclear, worth. simpl snd.
    destruct (wins K r (lx pre post i v) (length pre)); simpl; lia.
  Qed.

  (* [l] : une offre sincère par membre, et les offres des autres.  [l'] : les offres des autres, dans un ordre quelconque, et
     des offres quelconques (aucune, une ou plusieurs par membre, sous tous noms) de la coalition.
     Sans versement, et si chacun ne veut qu'une unité, au moins un membre n'y gagne pas. *)
  Theorem no_strict_coalition : forall K r l l',
    NoDup (map person (filter inside l)) ->
    Permutation (filter outside l') (filter outside l) ->
    (exists b, In b l /\ C (person b) = true) ->
    exists b, In b l /\ C (person b) = true /\
      (payoff (ids (person b)) [amt b] l' (uclear K r l')
       <= payoff (ids (person b)) [amt b] l (uclear K r l))%Z.
  Proof.
    intros K r l l' N P [b0 [Hb0 HC0]].
    set (stay := fun b => C (person b) && Z.leb (payoff (ids (person b)) [amt b] l' (uclear K r l'))
                                              (payoff (ids (person b)) [amt b] l (uclear K r l))).
    destruct (existsb stay l) eqn:X.
    { apply existsb_exists in X as [b [Hb H]]. unfold stay in H. apply andb_true_iff in H as [H1 H2].
      apply Z.leb_le in H2. exists b. auto. }
    exfalso.
    assert (G : forall b, In b l -> C (person b) = true ->
      uprice K r l' < uprice K r l /\ In (person b) (map (fun j => who (owner l' j)) (winners K r l'))).
    { intros b Hb HC. assert (H : stay b = false).
      { destruct (stay b) eqn:E; [|reflexivity]. rewrite <- X. symmetry. apply existsb_exists.
        exists b. auto. }
      unfold stay in H. rewrite HC in H. cbn [andb] in H. apply Z.leb_gt in H.
      destruct (sincere_payoff K r l b N HC Hb) as [H0 H1]. cbv zeta in H0, H1.
      set (u := payoff _ _ l _) in *. unfold payoff, units, uclear in H. simpl fst in H. simpl snd in H.
      destruct (filter (fun j => ids (person b) (owner l' j)) (winners K r l')) as [|j F] eqn:E.
      { unfold worth in H. simpl in H. lia. }
      split.
      - simpl length in H. unfold worth in H. simpl firstn in H. rewrite firstn_nil in H.
        simpl list_sum in H. nia.
      - assert (Hj : In j (filter (fun j => ids (person b) (owner l' j)) (winners K r l')))
          by (rewrite E; left; reflexivity).
        apply filter_In in Hj as [Hw Hj]. unfold ids in Hj. apply Nat.eqb_eq in Hj. apply in_map_iff. exists j. auto. }
    destruct (G b0 Hb0 HC0) as [Hp _].
    destruct (uprice_clearing K r l) as (_ & _ & [H|H]).
    { destruct (uprice_clearing K r l') as [Hr _]. lia. }
    set (p := uprice K r l) in *. pose proof (supply K r l') as Hs.
    set (cj := fun j => C (who (owner l' j))).
    (* Les membres : au moins un gagnant chacun. *)
    assert (M : length (filter (fun b => C (person b)) l) <= length (filter cj (winners K r l'))).
    { rewrite <- (length_map person (filter _ l)), <- (length_map (fun j => who (owner l' j)) (filter cj _)).
      apply NoDup_incl_length.
      - exact N.
      - intros m Hm. apply in_map_iff in Hm as [b [<- Hb]]. apply filter_In in Hb as [Hb HC].
        destruct (G b Hb HC) as [_ HI]. apply in_map_iff in HI as [j [Hj Hw]]. apply in_map_iff.
        exists j. split; [exact Hj|]. apply filter_In. split; [exact Hw|]. unfold cj. rewrite Hj. exact HC. }
    (* Les autres : toute offre d'au moins [p] gagne encore. *)
    assert (O : cnt (Nat.leb p) (filter outside l) <= length (filter (fun j => negb (cj j)) (winners K r l'))).
    { rewrite <- (cnt_perm _ _ _ P), cnt_filter_length.
      assert (E : forall L, filter (fun b => Nat.leb p (amt b)) (filter outside L)
                          = filter (fun b => outside b && Nat.leb p (amt b)) L).
      { induction L as [|b L IH]; [reflexivity|]. simpl. destruct (outside b); simpl; rewrite IH; reflexivity. }
      rewrite E, <- count_seq. apply NoDup_incl_length; [apply NoDup_filter, seq_NoDup|].
      intros j Hj. apply filter_In in Hj as [Hj Hv]. apply in_seq in Hj.
      destruct (nth_error l' j) as [b|] eqn:Eb; [|discriminate]. cbv beta in Hv. apply andb_true_iff in Hv as [Hv1 Hv2].
      apply Nat.leb_le in Hv2. apply filter_In. split.
      - apply in_winners. pose proof (wins_or_below K r l' j ltac:(lia)) as D.
        assert (V : val l' j = amt b) by (unfold val; rewrite Eb; reflexivity). rewrite V in D.
        destruct (wins K r l' j); [reflexivity|lia].
      - unfold cj, owner. rewrite Eb. exact Hv1. }
    assert (S1 : forall (f : nat -> bool) s,
      length (filter f s) + length (filter (fun j => negb (f j)) s) = length s).
    { intros f. induction s as [|a s IH]; [reflexivity|]. simpl. destruct (f a); simpl; lia. }
    assert (S2 : atleast p l <= length (filter (fun b => C (person b)) l) + cnt (Nat.leb p) (filter outside l)).
    { unfold atleast. clear. clearbody p. induction l as [|b l IH]; [simpl; lia|]. rewrite cnt_cons. cbn [filter].
      change (outside b) with (negb (C (person b))).
      destruct (C (person b)); cbn [negb length]; rewrite ?cnt_cons; destruct (Nat.leb p (amt b)); lia. }
    pose proof (S1 cj (winners K r l')). lia.
  Qed.
End Coalition.

(* Témoin : deux unités, les personnes 1 et 2 (valeurs 10 et 8) contre 3 (valeur 6).  Le retrait de 2 fait
   gagner 1 (de 4 à 10) mais coûte 2 à la personne 2 : pas de gain strict pour tous. *)
Example coalition_withdrawal :
  let l := [B 1 10; B 2 8; B 3 6] in let l' := [B 3 6; B 1 10] in
  payoff (ids (fun i => i) 1) [10] l (uclear 2 0 l) = 4%Z /\
  payoff (ids (fun i => i) 1) [10] l' (uclear 2 0 l') = 10%Z /\
  payoff (ids (fun i => i) 2) [8] l (uclear 2 0 l) = 2%Z /\
  payoff (ids (fun i => i) 2) [8] l' (uclear 2 0 l') = 0%Z.
Proof. vm_compute. repeat split. Qed.

(* Limite : un gain strict pour un membre, sans perte pour l'autre, est possible.  Le perdant 3, en se
   retirant, fait passer la personne 1 de 4 à 10. *)
Example coalition_weak_gain :
  let l := [B 1 10; B 2 8; B 3 6] in let l' := [B 1 10; B 2 8] in
  payoff (ids (fun i => i) 1) [10] l (uclear 2 0 l) = 4%Z /\
  payoff (ids (fun i => i) 1) [10] l' (uclear 2 0 l') = 10%Z /\
  payoff (ids (fun i => i) 3) [6] l (uclear 2 0 l) = 0%Z /\
  payoff (ids (fun i => i) 3) [6] l' (uclear 2 0 l') = 0%Z.
Proof. vm_compute. repeat split. Qed.

(* Fausses identités et offre ajoutée : les personnes 1 et 2 (valeurs 10 et 8) contre 3 ; la personne 2 offre 1 sous son
   nom et 7 sous l'identité 9.  Le théorème s'applique : un membre au moins n'y gagne pas (ici aucun des deux). *)
Definition who_ex (i : nat) : nat := if Nat.eqb i 9 then 2 else i.
Definition C_ex (p : nat) : bool := Nat.eqb p 1 || Nat.eqb p 2.
Example coalition_false_name :
  let l := [B 1 10; B 2 8; B 3 6; B 3 5] in let l' := [B 3 5; B 9 7; B 1 10; B 2 1; B 3 6] in
  (exists b, In b l /\ C_ex (person who_ex b) = true /\
     (payoff (ids who_ex (person who_ex b)) [amt b] l' (uclear 2 0 l')
      <= payoff (ids who_ex (person who_ex b)) [amt b] l (uclear 2 0 l))%Z) /\
  payoff (ids who_ex 1) [10] l (uclear 2 0 l) = 4%Z /\ payoff (ids who_ex 1) [10] l' (uclear 2 0 l') = 4%Z /\
  payoff (ids who_ex 2) [8] l (uclear 2 0 l) = 2%Z /\ payoff (ids who_ex 2) [8] l' (uclear 2 0 l') = 2%Z.
Proof.
  intros l l'. split; [|vm_compute; repeat split].
  apply (no_strict_coalition who_ex C_ex 2 0 l l').
  - vm_compute. repeat constructor; simpl; intuition discriminate.
  - change (Permutation [B 3 5; B 3 6] [B 3 6; B 3 5]). apply perm_swap.
  - exists (B 1 10). split; [left|]; reflexivity.
Qed.

Print Assumptions coalition_false_name.
Print Assumptions units_sold.
Print Assumptions win_monotone.
Print Assumptions critical_price.
Print Assumptions winner_bid_irrelevant.
Print Assumptions clear_raise_winner.
Print Assumptions loser_moves_price.
Print Assumptions last_winner_price_not_truthful.
Print Assumptions uprice_mono.
Print Assumptions urevenue_mono.
Print Assumptions raise_bids.
Print Assumptions extra_bid.
Print Assumptions revenue_not_monotone.
Print Assumptions no_strict_coalition.
Print Assumptions coalition_withdrawal.
Print Assumptions coalition_weak_gain.
