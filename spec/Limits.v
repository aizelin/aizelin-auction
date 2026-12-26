(* Limites économiques des enchères de [Auction] et [Uniform] : demande de plusieurs unités, fausses
   identités, collusion ; recette et absence d'envie au prix uniforme.  Les contre-exemples sont
   calculés sur [clear] et [uclear], avec des valeurs explicites.  Bibliothèque standard, aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool ZArith Permutation.
Import ListNotations.
From AizelinAuction Require Import Auction Uniform.

Definition B (id a : nat) := mkbid id a.

(* ---------- Utilité d'un participant ---------- *)
(* Un participant contrôle les identités [own] et donne à ses unités successives les valeurs [vs]
   (0 au-delà de la liste).  Son utilité : valeur des unités obtenues moins paiements. *)
Definition owner (l : list bid) (j : nat) : nat :=
  match nth_error l j with Some b => bidder b | None => 0 end.
Definition units (own : nat -> bool) (l : list bid) (o : list nat * nat) : nat :=
  length (filter (fun j => own (owner l j)) (fst o)).
Definition worth (vs : list nat) (n : nat) : nat := list_sum (firstn n vs).
Definition payoff (own : nat -> bool) (vs : list nat) (l : list bid) (o : list nat * nat) : Z :=
  (Z.of_nat (worth vs (units own l o)) - Z.of_nat (units own l o * snd o))%Z.

(* Utilité sous [K] unités et réserve [r] de l'enchérisseur [id], sous son seul nom. *)
Definition gain (K r id : nat) (vs : list nat) (l : list bid) : Z :=
  payoff (Nat.eqb id) vs l (uclear K r l).

(* ---------- (a) Plusieurs offres : réduction de demande ---------- *)
(* Deux unités ; l'enchérisseur 1 donne 10 à chacune, l'enchérisseur 2 donne 8 à une seule.
   Sincère : 2 unités au prix 8, utilité 4.  Seconde offre ramenée à 0 : 1 unité au prix 0, utilité 10. *)
Definition sincere2 := [B 1 10; B 1 10; B 2 8].
Definition reduced2 := [B 1 10; B 1 0; B 2 8].

Example demand_reduction :
  uclear 2 0 sincere2 = ([0; 1], 8) /\ gain 2 0 1 [10; 10] sincere2 = 4%Z /\
  uclear 2 0 reduced2 = ([0; 2], 0) /\ gain 2 0 1 [10; 10] reduced2 = 10%Z.
Proof. vm_compute. repeat split. Qed.

(* La sincérité n'est donc pas dominante pour un enchérisseur à deux offres. *)
Theorem multi_bid_not_truthful : exists K r v1 v2 x1 x2 rest,
  v2 <= v1 /\ (forall c, In c rest -> bidder c <> 1) /\
  (gain K r 1 [v1; v2] (B 1 v1 :: B 1 v2 :: rest) < gain K r 1 [v1; v2] (B 1 x1 :: B 1 x2 :: rest))%Z.
Proof.
  exists 2, 0, 10, 10, 10, 0, [B 2 8]. split; [lia|]. split; [|vm_compute; reflexivity].
  intros c [<-|[]]. discriminate.
Qed.

(* ---------- (b) Fausses identités ---------- *)
(* Le résultat ne dépend que des montants : répartir ses offres sur plusieurs noms équivaut à les
   faire toutes sous un seul. *)
Theorem names_irrelevant : forall K r l l', map amt l = map amt l' -> uclear K r l = uclear K r l'.
Proof.
  intros K r l l' E.
  assert (C : forall f a b, map amt a = map amt b -> cnt f a = cnt f b)
    by (intros f a b H; unfold cnt; rewrite H; reflexivity).
  assert (L : length l = length l') by (rewrite <- (length_map amt l), E; apply length_map).
  unfold uclear. f_equal; [|unfold uprice; rewrite E; reflexivity].
  unfold winners. rewrite L. apply filter_ext. intros j. unfold wins.
  assert (N : option_map amt (nth_error l j) = option_map amt (nth_error l' j))
    by (rewrite <- !nth_error_map, E; reflexivity).
  destruct (nth_error l j) as [b|], (nth_error l' j) as [b'|]; try discriminate N; [|reflexivity].
  injection N as N. rewrite N. unfold rank, atleast, above.
  rewrite (C _ (firstn j l) (firstn j l')) by (rewrite <- !firstn_map, E; reflexivity).
  rewrite (C _ (skipn (S j) l) (skipn (S j) l')) by (rewrite <- !skipn_map, E; reflexivity).
  reflexivity.
Qed.

Lemma cnt_filter : forall f g l, cnt f (filter g l) <= cnt f l.
Proof.
  induction l as [|b l IH]; [reflexivity|]. simpl. destruct (g b); rewrite !cnt_cons; lia.
Qed.

Lemma cnt_perm : forall f l l', Permutation l l' -> cnt f l = cnt f l'.
Proof. intros. unfold cnt. apply num_perm, Permutation_map. assumption. Qed.

Lemma uprice_perm : forall K r l l', Permutation l l' -> uprice K r l = uprice K r l'.
Proof.
  intros K r l l' P. apply (clearing_unique K r l'); [|apply uprice_clearing].
  destruct (uprice_clearing K r l) as (H1 & H2 & H3). unfold clearing, above, atleast in *.
  rewrite !(cnt_perm _ _ _ P) in *. auto.
Qed.

(* Retirer des offres ne fait pas monter le prix. *)
Lemma uprice_filter : forall K r g l, uprice K r (filter g l) <= uprice K r l.
Proof.
  intros K r g l. destruct (uprice_clearing K r (filter g l)) as (_ & _ & Hq).
  destruct (uprice_clearing K r l) as (Hr & Ha & _).
  set (q := uprice K r (filter g l)) in *. set (p := uprice K r l) in *.
  destruct (Nat.le_gt_cases q p) as [|Hlt]; [assumption|]. exfalso.
  destruct Hq as [Hq|Hq]; [lia|]. unfold atleast, above in *.
  pose proof (cnt_filter (Nat.leb q) g l).
  assert (cnt (Nat.leb q) l <= cnt (Nat.ltb p) l) by (apply cnt_mono; intros a E; bools; lia).
  lia.
Qed.

(* Une offre unique, la seule du participant : une unité si elle gagne, aucune sinon. *)
Lemma units_single : forall K r own pre post i x, own i = true ->
  (forall c, In c (pre ++ post) -> own (bidder c) = false) ->
  units own (lx pre post i x) (uclear K r (lx pre post i x))
  = if wins K r (lx pre post i x) (length pre) then 1 else 0.
Proof.
  intros K r own pre post i x Hi Ho. unfold units, uclear. simpl fst.
  set (l := lx pre post i x). set (F := filter _ _).
  assert (O : owner l (length pre) = i) by (unfold owner, l; rewrite nth_at; reflexivity).
  assert (I : forall j, In j F -> In j (winners K r l) /\ j = length pre).
  { intros j Hj. apply filter_In in Hj as [Hw Hj]. split; [exact Hw|]. unfold owner in Hj.
    apply in_winners in Hw. unfold wins in Hw.
    destruct (nth_error l j) as [c|] eqn:E; [|discriminate].
    destruct (Nat.lt_trichotomy j (length pre)) as [H|[H|H]]; [|exact H|]; exfalso.
    - rewrite (Ho c) in Hj; [discriminate|]. apply in_or_app. left. exact (nth_pre pre post i x j c H E).
    - rewrite (Ho c) in Hj; [discriminate|]. apply in_or_app. right. exact (nth_post pre post i x j c H E). }
  assert (N : NoDup F) by (apply NoDup_filter, winners_nodup).
  destruct (wins K r l (length pre)) eqn:W.
  - assert (H : In (length pre) F).
    { apply filter_In. split; [apply in_winners, W|]. rewrite O. exact Hi. }
    destruct F as [|a [|b F']]; [destruct H|reflexivity|]. exfalso.
    destruct (I a (or_introl eq_refl)) as [_ Ia].
    destruct (I b (or_intror (or_introl eq_refl))) as [_ Ib].
    inversion N as [|? ? Hn _]. apply Hn. left. congruence.
  - destruct F as [|a F']; [reflexivity|]. exfalso.
    destruct (I a (or_introl eq_refl)) as [Hw E]. apply in_winners in Hw. congruence.
Qed.

(* Pour une demande d'une unité (valeur [v]), aucun jeu de fausses identités ne fait mieux que l'offre
   sincère unique : [l'] contient les offres des autres, dans un ordre quelconque, et autant d'offres
   que l'on veut, de montants et de positions quelconques, sous des noms de [own]. *)
Theorem false_names_useless : forall K r own i v pre post l',
  own i = true -> (forall c, In c (pre ++ post) -> own (bidder c) = false) ->
  Permutation (filter (fun c => negb (own (bidder c))) l') (pre ++ post) ->
  (payoff own [v] l' (uclear K r l')
   <= payoff own [v] (lx pre post i v) (uclear K r (lx pre post i v)))%Z.
Proof.
  intros K r own i v pre post l' Hi Ho P.
  assert (R : (0 <= payoff own [v] (lx pre post i v) (uclear K r (lx pre post i v)))%Z /\
              (0 < K -> (Z.of_nat v - Z.of_nat (thr K r pre post)
                <= payoff own [v] (lx pre post i v) (uclear K r (lx pre post i v)))%Z)).
  { unfold payoff. rewrite units_single by assumption.
    destruct (wins K r (lx pre post i v) (length pre)) eqn:W.
    - destruct (thr_win K r pre post i v W) as [H1 H2]. unfold uclear. simpl snd. rewrite H2.
      unfold worth. simpl. lia.
    - unfold worth. simpl. split; [lia|]. intros HK. pose proof (thr_lose K r pre post i v HK W). lia. }
  destruct R as [R0 R1]. set (G := payoff own [v] (lx pre post i v) _) in *.
  unfold payoff, units, uclear. simpl fst. simpl snd.
  destruct (filter (fun j => own (owner l' j)) (winners K r l')) as [|j F] eqn:E; [unfold worth; simpl; lia|].
  assert (Hj : In j (filter (fun j => own (owner l' j)) (winners K r l'))) by (rewrite E; left; reflexivity).
  apply filter_In in Hj as [Hw Hown]. apply in_winners in Hw.
  assert (HK : 0 < K) by (apply wins_iff in Hw; lia). specialize (R1 HK).
  assert (T : thr K r pre post <= uprice K r l').
  { assert (Hl : j < length l') by (apply wins_iff in Hw; lia).
    destruct (split_at l' j Hl) as [pre' [[i' x'] [post' [-> <-]]]].
    change (pre' ++ mkbid i' x' :: post') with (lx pre' post' i' x') in Hown.
    unfold owner in Hown. rewrite (nth_at pre' post' i' x') in Hown. simpl in Hown.
    destruct (thr_win K r pre' post' i' x' Hw) as [_ Hp]. unfold lx in Hp. rewrite Hp. unfold thr.
    rewrite <- (uprice_perm (pred K) r _ _ P), filter_app. simpl. rewrite Hown. simpl.
    rewrite <- filter_app. apply uprice_filter. }
  simpl length. unfold worth. simpl firstn. rewrite firstn_nil. simpl list_sum. nia.
Qed.

(* Même énoncé pour l'enchère au second prix ([clear], un objet). *)
Definition cpayoff (own : nat -> bool) (v : nat) (l : list bid) (o : outcome) : Z :=
  match o with
  | NoSale => 0%Z
  | Sale k p => if own (owner l k) then (Z.of_nat v - Z.of_nat p)%Z else 0%Z
  end.

Lemma cpayoff_uclear : forall own v r l, cpayoff own v l (clear r l) = payoff own [v] l (uclear 1 r l).
Proof.
  intros. rewrite uclear_one. unfold payoff, units, worth. destruct (clear r l) as [|k p]; [reflexivity|].
  simpl. destruct (own (owner l k)); simpl; lia.
Qed.

Theorem false_names_useless_clear : forall r own i v pre post l',
  own i = true -> (forall c, In c (pre ++ post) -> own (bidder c) = false) ->
  Permutation (filter (fun c => negb (own (bidder c))) l') (pre ++ post) ->
  (cpayoff own v l' (clear r l') <= cpayoff own v (lx pre post i v) (clear r (lx pre post i v)))%Z.
Proof. intros. rewrite !cpayoff_uclear. apply false_names_useless; assumption. Qed.

(* Témoin : valeur 10 contre une offre de 4.  Une seconde offre de 7 sous le nom 9 fait payer 7 au
   lieu de 4. *)
Definition own19 (id : nat) : bool := Nat.eqb id 1 || Nat.eqb id 9.
Example false_name_hurts :
  payoff own19 [10] [B 1 10; B 2 4] (uclear 1 0 [B 1 10; B 2 4]) = 6%Z /\
  payoff own19 [10] [B 1 10; B 9 7; B 2 4] (uclear 1 0 [B 1 10; B 9 7; B 2 4]) = 3%Z.
Proof. vm_compute. split; reflexivity. Qed.

(* La demande d'une unité est nécessaire : à deux unités, la manipulation de (a) réussit aussi sous
   deux noms. *)
Example false_name_two_units :
  payoff own19 [10; 10] [B 1 10; B 9 10; B 2 8] (uclear 2 0 [B 1 10; B 9 10; B 2 8]) = 4%Z /\
  payoff own19 [10; 10] [B 1 10; B 9 0; B 2 8] (uclear 2 0 [B 1 10; B 9 0; B 2 8]) = 10%Z.
Proof. vm_compute. split; reflexivity. Qed.

(* Le vendeur, lui, gagne à placer une fausse offre : 9, face à 10 et 4, fait passer le prix de 4 à 9. *)
Example seller_shill :
  clear 0 [B 1 10; B 2 4] = Sale 0 4 /\ clear 0 [B 1 10; B 2 4; B 9 9] = Sale 0 9.
Proof. vm_compute. split; reflexivity. Qed.

(* ---------- (c) Collusion ---------- *)
(* Second prix, valeurs 10 et 8.  Sincères : utilités 2 et 0.  Le second offre 0 : utilités 10 et 0.
   Si le gagnant lui verse 4, les deux ont strictement plus (6 et 4). *)
Example collusion_second_price :
  let sincere := clear 0 [B 1 10; B 2 8] in
  let cartel := clear 0 [B 1 10; B 2 0] in
  sincere = Sale 0 8 /\ cartel = Sale 0 0 /\
  util 10 sincere 0 = 2%Z /\ util 8 sincere 1 = 0%Z /\
  util 10 cartel 0 = 10%Z /\ util 8 cartel 1 = 0%Z /\
  (util 10 sincere 0 < util 10 cartel 0 - 4)%Z /\ (util 8 sincere 1 < util 8 cartel 1 + 4)%Z.
Proof. vm_compute. repeat split. Qed.

(* Prix uniforme, deux unités, deux enchérisseurs qui donnent 10 à chacune des deux : en se partageant
   les unités, ils passent tous deux de 0 à 10, sans versement entre eux. *)
Example collusion_uniform :
  let sincere := [B 1 10; B 1 10; B 2 10; B 2 10] in
  let cartel := [B 1 10; B 1 0; B 2 10; B 2 0] in
  uclear 2 0 sincere = ([0; 1], 10) /\ uclear 2 0 cartel = ([0; 2], 0) /\
  gain 2 0 1 [10; 10] sincere = 0%Z /\ gain 2 0 2 [10; 10] sincere = 0%Z /\
  gain 2 0 1 [10; 10] cartel = 10%Z /\ gain 2 0 2 [10; 10] cartel = 10%Z.
Proof. vm_compute. repeat split. Qed.

Lemma uutil_wins : forall K r l v j,
  uutil v (uclear K r l) j = if wins K r l j then (Z.of_nat v - Z.of_nat (uprice K r l))%Z else 0%Z.
Proof.
  intros. unfold uutil, uclear. simpl.
  assert (E : existsb (Nat.eqb j) (winners K r l) = wins K r l j).
  { apply eq_true_iff_eq. rewrite existsb_exists. split.
    - intros [i [Hi E]]. apply Nat.eqb_eq in E. subst i. apply in_winners, Hi.
    - intros W. exists j. split; [apply in_winners, W|apply Nat.eqb_refl]. }
  rewrite E. reflexivity.
Qed.

Lemma wins_or_below : forall K r l j, j < length l ->
  if wins K r l j then uprice K r l <= val l j else val l j <= uprice K r l.
Proof.
  intros K r l j Hj. destruct (nth_error l j) as [b|] eqn:E; [|apply nth_error_None in E; lia].
  assert (V : val l j = amt b) by (unfold val; rewrite E; reflexivity). rewrite V.
  destruct (wins K r l j) eqn:W; [exact (winner_pays K r l j b W E)|].
  destruct (Nat.le_gt_cases r (amt b)) as [H|H]; [exact (loser_below K r l j b W E H)|].
  destruct (uprice_clearing K r l) as [Hr _]. lia.
Qed.

Lemma vals_seq : forall l, map (val l) (seq 0 (length l)) = map amt l.
Proof.
  induction l as [|b l IH]; [reflexivity|]. simpl. f_equal.
  rewrite <- seq_shift, map_map. exact IH.
Qed.

Lemma num_map_seq : forall f (g : nat -> nat) s, num f (map g s) = length (filter (fun j => f (g j)) s).
Proof.
  intros f g. induction s as [|a s IH]; [reflexivity|]. simpl map. rewrite num_cons, IH. simpl.
  destruct (f (g a)); reflexivity.
Qed.

(* Sans versement, et à une offre par membre, aucune coalition [C] (non vide) ne fait strictement
   gagner tous ses membres : [l] porte les vraies valeurs de [C], [l'] ne change que ses offres. *)
Theorem no_strict_collusion : forall K r l l' (C : nat -> bool),
  length l' = length l ->
  (forall j, C j = false -> nth_error l' j = nth_error l j) ->
  (exists j, j < length l /\ C j = true) ->
  exists j, j < length l /\ C j = true /\
    (uutil (val l j) (uclear K r l') j <= uutil (val l j) (uclear K r l) j)%Z.
Proof.
  intros K r l l' C HL Hout [j0 [Hj0 HC0]].
  set (stay := fun j => C j && Z.leb (uutil (val l j) (uclear K r l') j) (uutil (val l j) (uclear K r l) j)).
  destruct (existsb stay (seq 0 (length l))) eqn:X.
  { apply existsb_exists in X as [j [Hj H]]. apply in_seq in Hj. unfold stay in H.
    apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H2. exists j. split; [lia|]. auto. }
  exfalso.
  assert (G : forall j, j < length l -> C j = true ->
    wins K r l' j = true /\ uprice K r l' < uprice K r l).
  { intros j Hj HC. assert (H : stay j = false).
    { destruct (stay j) eqn:Eb; [|reflexivity]. rewrite <- X. symmetry. apply existsb_exists.
      exists j. split; [apply in_seq; lia|exact Eb]. }
    unfold stay in H. rewrite HC in H. simpl in H. apply Z.leb_gt in H. rewrite !uutil_wins in H.
    pose proof (wins_or_below K r l j Hj) as D.
    destruct (wins K r l j), (wins K r l' j); split; try reflexivity; lia. }
  destruct (G j0 Hj0 HC0) as [_ Hp].
  destruct (uprice_clearing K r l) as (_ & _ & [H|H]).
  { destruct (uprice_clearing K r l') as [Hr _]. lia. }
  set (p := uprice K r l) in *.
  pose proof (supply K r l') as Hs.
  unfold atleast, cnt in H. rewrite <- vals_seq, num_map_seq in H.
  assert (I : incl (filter (fun j => Nat.leb p (val l j)) (seq 0 (length l))) (winners K r l')).
  { intros j Hj. apply filter_In in Hj as [Hj Hv]. apply in_seq in Hj. apply Nat.leb_le in Hv.
    apply in_winners. destruct (C j) eqn:HC; [apply G; [lia|exact HC]|].
    pose proof (wins_or_below K r l' j ltac:(lia)) as D.
    assert (V : val l' j = val l j) by (unfold val; rewrite (Hout j HC); reflexivity).
    destruct (wins K r l' j); [reflexivity|lia]. }
  apply NoDup_incl_length in I; [lia|]. apply NoDup_filter, seq_NoDup.
Qed.

(* ---------- (d) Recette et absence d'envie au prix uniforme ---------- *)
Definition urevenue (o : list nat * nat) : nat := length (fst o) * snd o.

(* La recette vaut au moins la réserve par unité vendue, au plus la somme des offres gagnantes. *)
Theorem urevenue_bounds : forall K r l,
  length (winners K r l) * r <= urevenue (uclear K r l) <= list_sum (map (val l) (winners K r l)).
Proof.
  intros K r l. unfold urevenue, uclear. simpl. split.
  - apply Nat.mul_le_mono_l. apply uprice_clearing.
  - assert (H : forall j, In j (winners K r l) -> uprice K r l <= val l j).
    { intros j Hj. apply in_winners in Hj. pose proof (wins_or_below K r l j) as D. rewrite Hj in D.
      apply D. apply wins_iff in Hj. lia. }
    induction (winners K r l) as [|j w IH]; [simpl; lia|]. simpl.
    pose proof (H j (or_introl eq_refl)). specialize (IH (fun i Hi => H i (or_intror Hi))). lia.
Qed.

(* Aucune envie : si l'offre [j] est sincère, son auteur ne préfère le sort d'aucune position [i]
   (gagnante ou perdante) au sien. *)
Theorem envy_free : forall K r l i j, j < length l ->
  (uutil (val l j) (uclear K r l) i <= uutil (val l j) (uclear K r l) j)%Z.
Proof.
  intros K r l i j Hj. rewrite !uutil_wins. pose proof (wins_or_below K r l j Hj) as D.
  destruct (wins K r l i), (wins K r l j); lia.
Qed.

(* Témoin : deux unités, réserve 6 ; recette 14.  Le perdant (7, au prix 7) n'envie personne ; avec une
   offre non sincère (valeur 9, offre 5), il envierait un gagnant. *)
Example revenue_envy :
  uclear 2 6 [B 1 9; B 2 8; B 3 7] = ([0; 1], 7) /\ urevenue (uclear 2 6 [B 1 9; B 2 8; B 3 7]) = 14 /\
  uutil 7 (uclear 2 6 [B 1 9; B 2 8; B 3 7]) 0 = 0%Z /\
  uutil 9 (uclear 2 6 [B 1 9; B 2 8; B 3 5]) 0 = 3%Z /\ uutil 9 (uclear 2 6 [B 1 9; B 2 8; B 3 5]) 2 = 0%Z.
Proof. vm_compute. repeat split. Qed.

Print Assumptions demand_reduction.
Print Assumptions multi_bid_not_truthful.
Print Assumptions names_irrelevant.
Print Assumptions false_names_useless.
Print Assumptions false_names_useless_clear.
Print Assumptions false_name_hurts.
Print Assumptions false_name_two_units.
Print Assumptions seller_shill.
Print Assumptions collusion_second_price.
Print Assumptions collusion_uniform.
Print Assumptions no_strict_collusion.
Print Assumptions urevenue_bounds.
Print Assumptions envy_free.
Print Assumptions revenue_envy.
