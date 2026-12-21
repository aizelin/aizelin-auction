(* Modèle d'état du balayage en un passage (jalon 2) : meilleur montant, position, deuxième montant.
   [scan j l] est l'état après les [j] premières offres de [l] ; [decide] en tire le résultat de l'enchère.
   Correction : le résultat est [clear] (théorème [decide_clear]).  Bibliothèque standard seule, aucun axiome. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From AizelinAuction Require Import Auction.

Definition sst := (nat * nat * nat)%type.

(* Une offre de montant [x] en position [t] : elle prend la tête si elle bat strictement le meilleur montant [b]
   (l'ancien meilleur devient le deuxième) ; sinon elle ne peut que relever le deuxième montant [p]. *)
Definition sstep (s : sst) (t x : nat) : sst :=
  let '(b, k, p) := s in if Nat.ltb b x then (x, t, b) else (b, k, Nat.max p x).

Fixpoint scan (j : nat) (l : list bid) : sst :=
  match j with
  | 0 => (0, 0, 0)
  | S j' => sstep (scan j' l) j' (amt (nth j' l (mkbid 0 0)))
  end.

(* Décision finale : pas de vente si la liste est vide ou si le meilleur montant n'atteint pas la réserve ;
   sinon vente à la position [k] au prix max(réserve, deuxième montant). *)
Definition decide (r n : nat) (s : sst) : outcome :=
  let '(b, k, p) := s in if (Nat.eqb n 0 || Nat.ltb b r)%bool then NoSale else Sale k (Nat.max r p).

Lemma others_snoc : forall (P : list bid) y k, (k < length P)%nat -> others (P ++ [y]) k = others P k ++ [y].
Proof.
  intros P y k Hk. unfold others. rewrite firstn_app, skipn_app.
  replace (k - length P)%nat with 0%nat by lia.
  replace (S k - length P)%nat with 0%nat by lia.
  simpl. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.

Lemma firstn_S_nth : forall (l : list bid) j, (j < length l)%nat ->
  firstn (S j) l = firstn j l ++ [nth j l (mkbid 0 0)].
Proof.
  induction l as [|h t IH]; intros j Hj; [simpl in Hj; lia|].
  destruct j as [|j]; [reflexivity|]. simpl. f_equal. apply IH. simpl in Hj. lia.
Qed.

Lemma fm_new : forall (P : list bid) z, smax P < amt z -> first_max (P ++ [z]) (length P) z.
Proof.
  intros P z H. unfold first_max. split; [|split].
  - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - intros i c Hi Hc. rewrite nth_error_app1 in Hc by lia.
    pose proof (smax_ge P c (nth_error_In _ _ Hc)). lia.
  - intros i c Hi Hc. rewrite nth_error_app2 in Hc by lia.
    destruct (i - length P)%nat as [|m] eqn:Em; [lia|]. simpl in Hc. destruct m; discriminate.
Qed.

(* Invariant : après [j] offres. *)
Definition inv (l : list bid) (j : nat) (s : sst) : Prop :=
  let '(b, k, p) := s in
  b = smax (firstn j l) /\ (k <= j)%nat /\ p <= b /\
  ((j = 0)%nat -> k = 0%nat /\ p = 0) /\
  ((0 < j)%nat -> exists c, first_max (firstn j l) k c /\ amt c = b /\ p = smax (others (firstn j l) k)).

Lemma scan_inv : forall l j, (j <= length l)%nat -> inv l j (scan j l).
Proof.
  intros l. induction j as [|j IH]; intros Hj.
  - simpl. unfold inv. simpl. repeat split; try lia.
  - assert (Hjl : (j < length l)%nat) by lia.
    specialize (IH ltac:(lia)). cbn [scan]. set (bj := nth j l (mkbid 0 0)).
    destruct (scan j l) as [[b k] p] eqn:Es. cbn [sstep]. unfold inv in IH |- *.
    destruct IH as (Hb & Hk & Hp & H0 & H1).
    rewrite (firstn_S_nth l j Hjl). fold bj.
    assert (HlenP : length (firstn j l) = j) by (rewrite length_firstn; lia).
    set (P := firstn j l) in *.
    rewrite smax_app. simpl smax. rewrite Nat.max_0_r.
    destruct (Nat.ltb b (amt bj)) eqn:Elt.
    + apply Nat.ltb_lt in Elt. repeat split; try lia.
      * intros _. exists bj. split.
        -- pose proof (fm_new P bj ltac:(lia)) as F. rewrite HlenP in F. exact F.
        -- split; [reflexivity|]. replace j with (length P) at 1 by exact HlenP.
           rewrite (others_at P bj []). rewrite app_nil_r. lia.
    + apply Nat.ltb_ge in Elt. 
      destruct j as [|j'].
      * destruct (H0 eq_refl) as [-> ->]. simpl in *. 
        assert (amt bj = 0) by lia. repeat split; try lia.
        intros _. exists bj. split.
        -- unfold first_max. simpl. split; [reflexivity|]. split; intros i c Hi Hc; [lia|].
           destruct i; [lia|]. simpl in Hc. destruct i; discriminate.
        -- split; [simpl; lia|]. unfold others. simpl. lia.
      * destruct (H1 ltac:(lia)) as (c & Hfm & Hca & Hps).
        repeat split; try lia.
        -- intros _. exists c. destruct Hfm as (Hn & Hlt & Hgt).
           assert (Hkl : (k < length P)%nat).
           { apply nth_error_Some. rewrite Hn. discriminate. }
           split; [|split; [exact Hca|]].
           ++ unfold first_max. split.
              ** rewrite nth_error_app1 by exact Hkl. exact Hn.
              ** split.
                 --- intros i c' Hi Hc'. rewrite nth_error_app1 in Hc' by lia. exact (Hlt i c' Hi Hc').
                 --- intros i c' Hi Hc'. destruct (Nat.lt_ge_cases i (length P)) as [Hil|Hil].
                     +++ rewrite nth_error_app1 in Hc' by exact Hil. exact (Hgt i c' Hi Hc').
                     +++ rewrite nth_error_app2 in Hc' by exact Hil.
                         destruct (i - length P)%nat as [|m] eqn:Em; simpl in Hc'; [|destruct m; discriminate].
                         injection Hc' as <-. lia.
           ++ rewrite others_snoc by exact Hkl. rewrite smax_app. simpl smax. rewrite Nat.max_0_r. lia.
Qed.

Theorem decide_valid : forall r l, valid r l (decide r (length l) (scan (length l) l)).
Proof.
  intros r l. pose proof (scan_inv l (length l) (le_n _)) as I.
  destruct (scan (length l) l) as [[b k] p] eqn:Es. unfold inv in I.
  destruct I as (Hb & Hk & Hp & H0 & H1). rewrite firstn_all in *.
  unfold decide.
  destruct (Nat.eqb (length l) 0) eqn:E0.
  - apply Nat.eqb_eq in E0. destruct l; [|simpl in E0; lia]. simpl. intros j c Hc. destruct j; discriminate.
  - apply Nat.eqb_neq in E0. destruct (Nat.ltb b r) eqn:Elt; simpl.
    + apply Nat.ltb_lt in Elt. intros j c Hc. pose proof (smax_ge l c (nth_error_In _ _ Hc)). lia.
    + apply Nat.ltb_ge in Elt. destruct (H1 ltac:(lia)) as (c & Hfm & Hca & Hps).
      exists c. split; [exact Hfm|]. split; [lia|]. rewrite <- Hps. reflexivity.
Qed.

Theorem decide_clear : forall r l, decide r (length l) (scan (length l) l) = clear r l.
Proof. intros. apply eq_sym, clear_unique, decide_valid. Qed.

Print Assumptions decide_clear.
