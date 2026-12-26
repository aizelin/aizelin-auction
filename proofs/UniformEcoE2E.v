(** Monotonie de [spec/UniformEco.v] portée sur les sorties du binaire de l'enchère à prix uniforme : les mots que
    le programme compilé écrit (prix, un drapeau par offre), obtenus par [UniformE2E.uni_clear_binary].
    - [uni_binary_win_monotone] : augmenter une offre dont le drapeau vaut 1 le laisse à 1.
    - [uni_binary_revenue_monotone] : à [K] et réserve fixés, la recette lue dans les sorties (prix fois nombre de
      drapeaux à 1) ne baisse pas quand la concurrence augmente (offres augmentées ou ajoutées).
    Témoins et cas fautifs en fin de fichier. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinAuction Require Import Auction AuctionImpl Uniform UniformImpl Limits UniformEco MemAuc UniformSize
  Machine Binary BinaryWitness UniformE2E UniformWitness.
Local Open Scope list_scope.

Local Notation word := (bits 32).

(** Les hypothèses d'appel de [uni_clear_binary] : [initial] appelle le binaire sur les offres [l]. *)
Definition appel (initial : RM) (p_funcs stack_lo stack_hi ret_addr a st out : word) (l : list bid) (K rr : nat) : Prop :=
  (exists (z0 z1 : word) (ws : list word) (R : mem32 -> Prop),
    (ptsto_bytes p_funcs binary_uni * mem_available stack_lo stack_hi *
       (wa a (flat_b l) * wa st [z0; z1] * wa out ws) * R)%sep (getMem initial) /\
    List.length ws = List.length l) /\
  (forall i, (0 <= i < Z.of_nat (List.length binary_uni))%Z -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) /\
  (Zmod.unsigned p_funcs mod 4 = 0)%Z /\
  (4 * req_stack_uni <= Zmod.unsigned (Zmod.sub stack_hi stack_lo))%Z /\
  (Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0)%Z /\
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_uni) /\
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) /\
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr /\
  (Zmod.unsigned ret_addr mod 4 = 0)%Z /\
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi /\
  map.get (getRegs initial) 10%Z = Some a /\
  map.get (getRegs initial) 11%Z = Some (W (List.length l)) /\
  map.get (getRegs initial) 12%Z = Some (W K) /\
  map.get (getRegs initial) 13%Z = Some (W rr) /\
  map.get (getRegs initial) 14%Z = Some st /\
  map.get (getRegs initial) 15%Z = Some out /\
  (forall r, (0 < r < 32)%Z -> exists w, map.get (getRegs initial) r = Some w) /\
  getTrace initial <> None /\
  (Z.of_nat (List.length l) < 2 ^ 32)%Z /\ (Z.of_nat K < 2 ^ 32)%Z /\ (Z.of_nat rr < 2 ^ 32)%Z /\ Forall bid_ok l.

(** Sorties d'une exécution qui revient à l'appelant : le mot de prix [p] (à [st + 4]) et les drapeaux [fl] (à [out]). *)
Definition sortie (initial : RM) (ret_addr st out : word) (p : word) (fl : list word) : Prop :=
  exists (n : nat) (final : RM) (c : word) (R : mem32 -> Prop),
    steps n initial = Some final /\ getPc final = ret_addr /\
    (wa st [c; p] * wa out fl * R)%sep (getMem final).

(** Recette lue dans les sorties : le prix fois le nombre de drapeaux à 1. *)
Definition recette (p : word) (fl : list word) : Z :=
  (Zmod.unsigned p * Z.of_nat (List.length (List.filter (fun w => Zmod.eqb w (W 1)) fl)))%Z.

Definition prix_mot (K rr : nat) (l : list bid) : word := W (uprice K rr l).
Definition drapeaux (K rr : nat) (l : list bid) : list word := List.map W (flags K rr l (List.length l)).

Lemma appel_sortie initial p_funcs stack_lo stack_hi ret_addr a st out l K rr :
  appel initial p_funcs stack_lo stack_hi ret_addr a st out l K rr ->
  sortie initial ret_addr st out (prix_mot K rr l) (drapeaux K rr l).
Proof.
  intros ((z0 & z1 & ws & R & Hmem & Hws) & HX & Hpf & Hstk & Hstkm & Hpc & Hnpc & Hra & Hrm & Hsp & Ha0 & Ha1 & Ha2
          & Ha3 & Ha4 & Ha5 & Hregs & Htr & Hl & HK & Hr & Hok).
  destruct (uni_clear_binary initial p_funcs stack_lo stack_hi ret_addr a st out l K rr z0 z1 ws R
              Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Ha4 Ha5 Hregs Htr Hws Hl HK Hr Hok)
    as (n & final & c & Hs & Hf & Hm & _).
  exists n, final, c, (ptsto_bytes p_funcs binary_uni * mem_available stack_lo stack_hi * wa a (flat_b l) * R)%sep.
  split; [exact Hs|]. split; [exact Hf|]. unfold prix_mot, drapeaux. ecancel_assumption.
Qed.

(** * Des mots à la spécification *)
Lemma W1_b2n (b : bool) : Zmod.eqb (W (Nat.b2n b)) (W 1) = b.
Proof. destruct b; reflexivity. Qed.

Lemma drapeau_wins K rr l j : (j < List.length l)%nat ->
  (List.nth j (drapeaux K rr l) (W 0) = W 1 <-> wins K rr l j = true).
Proof.
  intros Hj. unfold drapeaux, flags. rewrite map_map.
  rewrite (nth_indep _ (W 0) (W (Nat.b2n (wins K rr l 0)))) by (rewrite length_map, length_seq; exact Hj).
  rewrite (map_nth (fun j => W (Nat.b2n (wins K rr l j)))), seq_nth by exact Hj. cbn [Nat.add].
  destruct (wins K rr l j); split; intros H; try reflexivity; try discriminate.
  all: apply (f_equal Zmod.unsigned) in H; vm_compute in H; discriminate.
Qed.

Lemma compte_drapeaux K rr l :
  List.length (List.filter (fun w => Zmod.eqb w (W 1)) (drapeaux K rr l)) = List.length (winners K rr l).
Proof.
  unfold drapeaux, flags, winners. rewrite map_map. induction (seq 0 (List.length l)) as [|j s IH]; [reflexivity|].
  cbn [List.map List.filter]. rewrite W1_b2n. destruct (wins K rr l j); cbn [List.length]; rewrite IH; reflexivity.
Qed.

Lemma uprice_borne K rr l : (Z.of_nat rr < 2 ^ 32)%Z -> Forall bid_ok l -> (Z.of_nat (uprice K rr l) < 2 ^ 32)%Z.
Proof.
  intros Hr Hok. destruct (uprice_clearing K rr l) as (_ & _ & [E|H]); [rewrite E; exact Hr|].
  set (p := uprice K rr l) in *.
  destruct (Z_lt_le_dec (Z.of_nat p) (2 ^ 32)) as [|Hp]; [assumption|].
  assert (Z : atleast p l = 0%nat).
  { apply cnt_zero. intros c Hc. apply Nat.leb_gt. rewrite Forall_forall in Hok.
    destruct (Hok c Hc) as [_ Ha]. lia. }
  lia.
Qed.

Lemma recette_urevenue K rr l : (Z.of_nat rr < 2 ^ 32)%Z -> Forall bid_ok l ->
  recette (prix_mot K rr l) (drapeaux K rr l) = Z.of_nat (urevenue (uclear K rr l)).
Proof.
  intros Hr Hok. unfold recette, prix_mot, urevenue, uclear. cbn [fst snd].
  rewrite compte_drapeaux, (W_unsigned _ (uprice_borne K rr l Hr Hok)). lia.
Qed.

(** * Les deux théorèmes *)
(** Les sorties sont nommées ([prix_mot], [drapeaux] : [K] drapeaux ne peuvent pas être pris vides). *)

(** Augmenter une offre gagnante la laisse gagnante : deux appels (adresses quelconques, indépendantes) sur des listes
    qui ne diffèrent que par le montant [x <= y] de l'offre de position [length pre]. *)
Theorem uni_binary_win_monotone
  initial p_funcs stack_lo stack_hi ret_addr a st out initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out'
  (pre post : list bid) (i x y K rr : nat) :
  appel initial p_funcs stack_lo stack_hi ret_addr a st out (lx pre post i x) K rr ->
  appel initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out' (lx pre post i y) K rr ->
  (x <= y)%nat ->
  sortie initial ret_addr st out (prix_mot K rr (lx pre post i x)) (drapeaux K rr (lx pre post i x)) /\
  sortie initial' ret_addr' st' out' (prix_mot K rr (lx pre post i y)) (drapeaux K rr (lx pre post i y)) /\
  (List.nth (List.length pre) (drapeaux K rr (lx pre post i x)) (W 0) = W 1 ->
   List.nth (List.length pre) (drapeaux K rr (lx pre post i y)) (W 0) = W 1).
Proof.
  intros H H' Hxy. split; [exact (appel_sortie _ _ _ _ _ _ _ _ _ _ _ H)|].
  split; [exact (appel_sortie _ _ _ _ _ _ _ _ _ _ _ H')|].
  assert (L : forall z, (List.length pre < List.length (lx pre post i z))%nat)
    by (intros z; unfold lx; rewrite length_app; cbn [List.length]; lia).
  rewrite !drapeau_wins by apply L. apply win_monotone. exact Hxy.
Qed.

(** [dominates l' l] : à tout seuil, [l'] a au moins autant d'offres que [l] qui l'atteignent. *)
Theorem uni_binary_revenue_monotone
  initial p_funcs stack_lo stack_hi ret_addr a st out initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out'
  (l l' : list bid) (K rr : nat) :
  appel initial p_funcs stack_lo stack_hi ret_addr a st out l K rr ->
  appel initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out' l' K rr ->
  dominates l' l ->
  sortie initial ret_addr st out (prix_mot K rr l) (drapeaux K rr l) /\
  sortie initial' ret_addr' st' out' (prix_mot K rr l') (drapeaux K rr l') /\
  (recette (prix_mot K rr l) (drapeaux K rr l) <= recette (prix_mot K rr l') (drapeaux K rr l'))%Z.
Proof.
  intros H H' D. split; [exact (appel_sortie _ _ _ _ _ _ _ _ _ _ _ H)|].
  split; [exact (appel_sortie _ _ _ _ _ _ _ _ _ _ _ H')|].
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & Hok).
  destruct H' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hok').
  rewrite !recette_urevenue by assumption. apply Nat2Z.inj_le. apply urevenue_mono. exact D.
Qed.

(** * Témoins : les hypothèses d'appel sont satisfiables *)
Lemma appel_init (l : list bid) (K rr : nat) :
  (Z.of_nat (List.length l) <= 1048576)%Z -> (Z.of_nat K < 2 ^ 32)%Z -> (Z.of_nat rr < 2 ^ 32)%Z -> Forall bid_ok l ->
  appel (init l K rr) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l) (out0 l) l K rr.
Proof.
  intros Hl HK Hr Hok. unfold appel.
  split.
  { exists (W 0), (W 0), (ws0 l), (emp True). split; [apply init_data; exact Hl|apply repeat_length]. }
  split; [apply init_xaddrs|].
  split; [reflexivity|].
  split; [rewrite (proj2 binary_uni_facts); vm_compute; discriminate|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact (regs_of_get (reg0 l K rr) 1 ltac:(lia))|].
  split; [reflexivity|].
  split; [exact (regs_of_get (reg0 l K rr) 2 ltac:(lia))|].
  split; [exact (regs_of_get (reg0 l K rr) 10 ltac:(lia))|].
  split; [exact (regs_of_get (reg0 l K rr) 11 ltac:(lia))|].
  split; [exact (regs_of_get (reg0 l K rr) 12 ltac:(lia))|].
  split; [exact (regs_of_get (reg0 l K rr) 13 ltac:(lia))|].
  split; [exact (regs_of_get (reg0 l K rr) 14 ltac:(lia))|].
  split; [exact (regs_of_get (reg0 l K rr) 15 ltac:(lia))|].
  split; [intros r H; eexists; exact (regs_of_get (reg0 l K rr) r H)|].
  split; [discriminate|].
  split; [lia|]. auto.
Qed.

(** [l0] = montants 5, 9, 7 ; 2 unités, réserve 3.  L'offre 7 (gagnante) passe à 20. *)
Definition l_haut : list bid := [mkbid 1 5; mkbid 2 9; mkbid 3 20].
(** L'offre 5 (perdante) passe à 6 : la recette monte strictement. *)
Definition l_conc : list bid := [mkbid 1 6; mkbid 2 9; mkbid 3 7].
(** Cas fautif : une offre baisse ([x <= y] et [dominates] faux). *)
Definition l_bas : list bid := [mkbid 1 5; mkbid 2 9; mkbid 3 4].

Lemma l_haut_ok : Forall bid_ok l_haut. Proof. repeat constructor; cbn; lia. Qed.
Lemma l_conc_ok : Forall bid_ok l_conc. Proof. repeat constructor; cbn; lia. Qed.
Lemma l_bas_ok : Forall bid_ok l_bas. Proof. repeat constructor; cbn; lia. Qed.

Local Ltac appel0 H := apply appel_init; [cbn; lia|lia|lia|exact H].

Theorem temoin_win_monotone :
  sortie (init l0 2 3) ret0 (st0 l0) (out0 l0) (prix_mot 2 3 l0) (drapeaux 2 3 l0) /\
  sortie (init l_haut 2 3) ret0 (st0 l_haut) (out0 l_haut) (prix_mot 2 3 l_haut) (drapeaux 2 3 l_haut) /\
  List.nth 2 (drapeaux 2 3 l0) (W 0) = W 1 /\ List.nth 2 (drapeaux 2 3 l_haut) (W 0) = W 1.
Proof.
  destruct (uni_binary_win_monotone (init l0 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l0) (out0 l0)
           (init l_haut 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l_haut) (out0 l_haut)
           [mkbid 1 5; mkbid 2 9] [] 3 7 20 2 3) as (S & S' & M).
  - change (lx [mkbid 1 5; mkbid 2 9] [] 3 7) with l0. appel0 l0_ok.
  - change (lx [mkbid 1 5; mkbid 2 9] [] 3 20) with l_haut. appel0 l_haut_ok.
  - lia.
  - change (lx [mkbid 1 5; mkbid 2 9] [] 3 7) with l0 in S, M.
    change (lx [mkbid 1 5; mkbid 2 9] [] 3 20) with l_haut in S', M.
    change (List.length [mkbid 1 5; mkbid 2 9]) with 2%nat in M.
    split; [exact S|]. split; [exact S'|]. split; [reflexivity|]. apply M. reflexivity.
Qed.

Theorem temoin_revenue_monotone :
  sortie (init l0 2 3) ret0 (st0 l0) (out0 l0) (prix_mot 2 3 l0) (drapeaux 2 3 l0) /\
  sortie (init l_conc 2 3) ret0 (st0 l_conc) (out0 l_conc) (prix_mot 2 3 l_conc) (drapeaux 2 3 l_conc) /\
  recette (prix_mot 2 3 l0) (drapeaux 2 3 l0) = 10%Z /\ recette (prix_mot 2 3 l_conc) (drapeaux 2 3 l_conc) = 12%Z.
Proof.
  destruct (uni_binary_revenue_monotone (init l0 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l0) (out0 l0)
           (init l_conc 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l_conc) (out0 l_conc) l0 l_conc 2 3)
    as (S & S' & _).
  - appel0 l0_ok.
  - appel0 l_conc_ok.
  - apply dominates_raise. repeat constructor; cbn; lia.
  - split; [exact S|]. split; [exact S'|]. split; vm_compute; reflexivity.
Qed.

(** Cas fautif : l'offre 7 baissée à 4 perd (drapeau 0) et la recette tombe de 10 à 8. *)
Example fautif_baisse :
  sortie (init l_bas 2 3) ret0 (st0 l_bas) (out0 l_bas) (prix_mot 2 3 l_bas) (drapeaux 2 3 l_bas) /\
  List.nth 2 (drapeaux 2 3 l_bas) (W 0) = W 0 /\ recette (prix_mot 2 3 l_bas) (drapeaux 2 3 l_bas) = 8%Z.
Proof.
  split; [|split; vm_compute; reflexivity].
  apply (appel_sortie _ (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0). appel0 l_bas_ok.
Qed.

(** Sans [x <= y], la conclusion de [uni_binary_win_monotone] est fausse (l'offre 7 passe à 4). *)
Theorem win_faux_sans_croissance :
  ~ (forall initial p_funcs stack_lo stack_hi ret_addr a st out initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out'
       (pre post : list bid) (i x y K rr : nat),
       appel initial p_funcs stack_lo stack_hi ret_addr a st out (lx pre post i x) K rr ->
       appel initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out' (lx pre post i y) K rr ->
       List.nth (List.length pre) (drapeaux K rr (lx pre post i x)) (W 0) = W 1 ->
       List.nth (List.length pre) (drapeaux K rr (lx pre post i y)) (W 0) = W 1).
Proof.
  intros H.
  assert (A : appel (init l0 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l0) (out0 l0)
                (lx [mkbid 1 5; mkbid 2 9] [] 3 7) 2 3)
    by (change (lx [mkbid 1 5; mkbid 2 9] [] 3 7) with l0; appel0 l0_ok).
  assert (B : appel (init l_bas 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l_bas) (out0 l_bas)
                (lx [mkbid 1 5; mkbid 2 9] [] 3 4) 2 3)
    by (change (lx [mkbid 1 5; mkbid 2 9] [] 3 4) with l_bas; appel0 l_bas_ok).
  specialize (H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B eq_refl).
  apply (f_equal Zmod.unsigned) in H. vm_compute in H. discriminate.
Qed.

(** Sans [dominates l' l], la conclusion de [uni_binary_revenue_monotone] est fausse (10 puis 8). *)
Theorem recette_fausse_sans_domination :
  ~ (forall initial p_funcs stack_lo stack_hi ret_addr a st out initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out'
       (l l' : list bid) (K rr : nat),
       appel initial p_funcs stack_lo stack_hi ret_addr a st out l K rr ->
       appel initial' p_funcs' stack_lo' stack_hi' ret_addr' a' st' out' l' K rr ->
       (recette (prix_mot K rr l) (drapeaux K rr l) <= recette (prix_mot K rr l') (drapeaux K rr l'))%Z).
Proof.
  intros H.
  assert (A : appel (init l0 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l0) (out0 l0) l0 2 3)
    by appel0 l0_ok.
  assert (B : appel (init l_bas 2 3) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l_bas) (out0 l_bas)
                l_bas 2 3) by appel0 l_bas_ok.
  specialize (H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A B). vm_compute in H. apply H. reflexivity.
Qed.

(** Contre-épreuve par exécution calculée du binaire (sans les théorèmes) : prix puis les 3 drapeaux. *)
Example run_haut : option_map snd (observe ret0 (Zmod.add (st0 l_haut) (bits.of_Z 32 4)) 4 (init l_haut 2 3))
  = Some [Some 5%Z; Some 0%Z; Some 1%Z; Some 1%Z].
Proof. vm_compute. reflexivity. Qed.
Example run_conc : option_map snd (observe ret0 (Zmod.add (st0 l_conc) (bits.of_Z 32 4)) 4 (init l_conc 2 3))
  = Some [Some 6%Z; Some 0%Z; Some 1%Z; Some 1%Z].
Proof. vm_compute. reflexivity. Qed.
Example run_bas : option_map snd (observe ret0 (Zmod.add (st0 l_bas) (bits.of_Z 32 4)) 4 (init l_bas 2 3))
  = Some [Some 4%Z; Some 1%Z; Some 1%Z; Some 0%Z].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions uni_binary_win_monotone.
Print Assumptions uni_binary_revenue_monotone.
Print Assumptions temoin_win_monotone.
Print Assumptions temoin_revenue_monotone.
Print Assumptions fautif_baisse.
Print Assumptions win_faux_sans_croissance.
Print Assumptions recette_fausse_sans_domination.
