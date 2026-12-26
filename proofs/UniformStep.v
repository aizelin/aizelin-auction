(** Preuves des fonctions de src/UniformCode.v : une comparaison, le rang, une offre, l'enchère complète. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses Bool.
Import ListNotations.
From AizelinAuction Require Import Auction AuctionImpl Uniform UniformImpl UniformCode MemAuc Tactics Loop.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

(** Mots : une comparaison vaut [b2w b] ; drapeaux et additions de compteur. *)
Definition b2w (b : bool) : word := if b then (1%Zmod : word) else (0%Zmod : word).

Lemma W_add a b : Zmod.add (W a) (W b) = W (a + b).
Proof.
  unfold W. apply Zmod.unsigned_inj. rewrite Nat2Z.inj_add, Zmod.unsigned_add, !bits.unsigned_of_Z.
  rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Lemma flag_hit t j x y : Z.of_nat t < 2 ^ 32 -> Z.of_nat j < 2 ^ 32 -> Z.of_nat x < 2 ^ 32 -> Z.of_nat y < 2 ^ 32 ->
  Zmod.or (Zmod.and (b2w (Zmod.unsigned (W t) <? Zmod.unsigned (W j)))
                    (b2w (Zmod.eqb (b2w (Zmod.unsigned (W y) <? Zmod.unsigned (W x))) (Zmod.of_Z (2 ^ 32) 0))))
          (Zmod.and (b2w (Zmod.unsigned (W j) <? Zmod.unsigned (W t))) (b2w (Zmod.unsigned (W x) <? Zmod.unsigned (W y))))
  = W (Nat.b2n (hit j x t y)).
Proof.
  intros Ht Hj Hx Hy. rewrite !W_ltb by assumption. unfold hit.
  destruct (Nat.ltb t j), (Nat.ltb y x), (Nat.ltb j t), (Nat.ltb x y); apply Zmod.unsigned_inj; vm_compute; reflexivity.
Qed.

Lemma flag_win x r c k : Z.of_nat x < 2 ^ 32 -> Z.of_nat r < 2 ^ 32 -> Z.of_nat c < 2 ^ 32 -> Z.of_nat k < 2 ^ 32 ->
  Zmod.and (b2w (Zmod.eqb (b2w (Zmod.unsigned (W x) <? Zmod.unsigned (W r))) (Zmod.of_Z (2 ^ 32) 0)))
           (b2w (Zmod.unsigned (W c) <? Zmod.unsigned (W k)))
  = W (Nat.b2n (negb (Nat.ltb x r) && Nat.ltb c k)).
Proof.
  intros Hx Hr Hc Hk. rewrite !W_ltb by assumption.
  destruct (Nat.ltb x r), (Nat.ltb c k); apply Zmod.unsigned_inj; vm_compute; reflexivity.
Qed.

Lemma eq_cond c k : Z.of_nat c < 2 ^ 32 -> Z.of_nat k < 2 ^ 32 ->
  (Zmod.unsigned (b2w (Zmod.eqb (W c) (W k))) <> 0 -> Nat.eqb c k = true) /\
  (Zmod.unsigned (b2w (Zmod.eqb (W c) (W k))) = 0 -> Nat.eqb c k = false).
Proof.
  intros Hc Hk. rewrite W_eqb by assumption. destruct (Nat.eqb c k); vm_compute; split; intros; congruence.
Qed.

Lemma lt_cond x y : Z.of_nat x < 2 ^ 32 -> Z.of_nat y < 2 ^ 32 ->
  (Zmod.unsigned (b2w (Zmod.unsigned (W x) <? Zmod.unsigned (W y))) <> 0 -> Nat.ltb x y = true) /\
  (Zmod.unsigned (b2w (Zmod.unsigned (W x) <? Zmod.unsigned (W y))) = 0 -> Nat.ltb x y = false).
Proof.
  intros Hx Hy. rewrite W_ltb by assumption. destruct (Nat.ltb x y); vm_compute; split; intros; congruence.
Qed.

Lemma out_addr (a : word) j :
  Zmod.add a (Zmod.mul (W j) (bits.of_Z 32 4)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat j)).
Proof. unfold W. ZnWords. Qed.

Lemma val_bound (l : list bid) j : Forall bid_ok l -> Z.of_nat (val l j) < 2 ^ 32.
Proof.
  intros H. unfold val. destruct (nth_error l j) as [b|] eqn:E; [|lia].
  rewrite Forall_forall in H. apply H. eapply nth_error_In, E.
Qed.

Lemma flat_b_split D y E : flat_b (D ++ y :: E) = (flat_b D ++ (enc_b y ++ flat_b E))%list.
Proof. unfold flat_b. rewrite flat_map_app. reflexivity. Qed.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  (* Le code n'appelle aucun [interact] : les preuves valent pour toute spécification externe. *)
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Lemma wa_cons (a w : word) ws :
    Lift1Prop.iff1 (wa (mem := mem) a (w :: ws)) (sep (scalar32 a w) (wa (Zmod.add a (bits.of_Z 32 4)) ws)).
  Proof. unfold wa. rewrite array_cons. reflexivity. Qed.

  Global Instance spec_of_uni_count : spec_of "uni_count" :=
    fnspec! "uni_count" a st t j x / (D E : list bid) (y : bid) (jj xx cc : nat) R,
    { requires k0 tr m := m =* wa a ((flat_b D ++ (enc_b y ++ flat_b E))%list) * wa st [W cc] * R /\
        t = W (List.length D) /\ j = W jj /\ x = W xx /\ Z.of_nat (List.length D) < 2 ^ 32 /\
        Z.of_nat jj < 2 ^ 32 /\ Z.of_nat xx < 2 ^ 32 /\ bid_ok y;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        M =* wa a ((flat_b D ++ (enc_b y ++ flat_b E))%list) *
             wa st [W (cc + Nat.b2n (hit jj xx (List.length D) (amt y)))] * R }.

  Lemma uni_count_ok : program_logic_goal_for_function! uni_count.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    pose proof Hm as Hm0.
    seprewrite_in wa1 Hm.
    seprewrite_in (wa_app a (flat_b D) (enc_b y ++ flat_b E)) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b y) (flat_b E)) Hm.
    rewrite flat_b_length in Hm. rewrite <- (put_addr a (Datatypes.length D)) in Hm.
    change (enc_b y) with [W (bidder y); W (amt y)] in Hm. seprewrite_in wa2 Hm.
    match goal with Hq : bid_ok y |- _ => destruct Hq as (Hy1 & Hy2) end.
    repeat straightline.
    split; [close_trace|].
    coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_b D) (enc_b y ++ flat_b E)).
    coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b y) (flat_b E)).
    rewrite flat_b_length. rewrite <- (put_addr a (Datatypes.length D)).
    change (enc_b y) with [W (bidder y); W (amt y)]. wa_goal.
    coqutil.Map.SeparationLogic.seprewrite (wa1 (mem := mem) st).
    rewrite <- W_add, <- flag_hit by assumption. unfold b2w.
    repeat (match goal with z := _ |- _ => subst z end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
    ecancel_assumption.
  Qed.

  Global Instance spec_of_uni_rank : spec_of "uni_rank" :=
    fnspec! "uni_rank" a n st j x / (l : list bid) (jj xx : nat) (z0 : word) R,
    { requires k0 tr m := m =* wa a (flat_b l) * wa st [z0] * R /\
        n = W (List.length l) /\ j = W jj /\ x = W xx /\ Z.of_nat (List.length l) < 2 ^ 32 /\
        Z.of_nat jj < 2 ^ 32 /\ Z.of_nat xx < 2 ^ 32 /\ Forall bid_ok l;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        M =* wa a (flat_b l) * wa st [W (rcnt l jj xx (List.length l))] * R }.

  Lemma uni_rank_ok : program_logic_goal_for_function! uni_rank.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa1 Hm.
    repeat straightline.
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length l)
        (fun i m' => (wa a (flat_b l) ⋆ (wa st [W (rcnt l jj xx i)] ⋆ R))%sep m')
        ltac:(assumption) ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { cbn [rcnt]. change (W 0) with (Zmod.of_Z (2 ^ 32) 0).
         coqutil.Map.SeparationLogic.seprewrite (wa1 (mem := mem) st (Zmod.of_Z (2 ^ 32) 0)).
         repeat (match goal with z := _ |- _ => subst z end). ecancel_assumption. }
    3: { intros i mA kA trA Hi Hm2.
         pose proof (split_at l i Hi) as (D & y & E & HA & HD).
         assert (Hy : bid_ok y).
         { match goal with HF2 : Forall bid_ok l |- _ => rewrite Forall_forall in HF2; apply HF2 end.
           rewrite HA. apply in_or_app. right. left. reflexivity. }
         assert (Hv : val l i = amt y) by (rewrite HA, <- HD; apply val_split).
         assert (HF : flat_b l = (flat_b D ++ (enc_b y ++ flat_b E))%list) by (rewrite HA at 1; apply flat_b_split).
         rewrite HF in Hm2.
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
           - ecancel_assumption.
           - rewrite HD. reflexivity.
           - reflexivity.
           - reflexivity.
           - lia.
           - assumption.
           - assumption.
           - exact Hy. }
         intros (-> & -> & (kk & ->) & Hm3).
         repeat straightline.
         split; [close_trace|].
         split; [reflexivity|].
         split.
         { repeat (match goal with z := map.put _ "t" _ |- _ => progress (unfold z) end). rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S i)). }
         rewrite <- HF, HD in Hm3. cbn [rcnt]. rewrite Hv. ecancel_assumption. }
    2: { repeat (match goal with z := map.put _ _ _ |- _ => progress (unfold z) end). repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 mq1 lq1 ((kx1 & ->) & -> & -> & Hm2).
         repeat straightline.
         split; [close_trace|].
         ecancel_assumption. }
  Qed.

  Global Instance spec_of_uni_one : spec_of "uni_one" :=
    fnspec! "uni_one" a n st j k r out / (l : list bid) (K rr : nat) (pre post : list word) (z0 p0 w0 : word) R,
    { requires k0 tr m := m =* wa a (flat_b l) * wa st [z0; p0] * wa out ((pre ++ w0 :: post)%list) * R /\
        n = W (List.length l) /\ j = W (List.length pre) /\ k = W K /\ r = W rr /\
        (List.length pre < List.length l)%nat /\ Z.of_nat (List.length l) < 2 ^ 32 /\
        Z.of_nat K < 2 ^ 32 /\ Z.of_nat rr < 2 ^ 32 /\ Forall bid_ok l;
      ensures K' T M := T = tr /\ (exists k', K' = k' ++ k0) /\
        M =* wa a (flat_b l) *
             wa st [W (rk l (List.length pre));
                    if Nat.eqb (rk l (List.length pre)) K then W (val l (List.length pre)) else p0] *
             wa out ((pre ++ W (Nat.b2n (wins K rr l (List.length pre))) :: post)%list) * R }.

  Lemma uni_one_ok : program_logic_goal_for_function! uni_one.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    assert (Hj : (List.length pre < List.length l)%nat) by assumption.
    pose proof (split_at l _ Hj) as (D & y & E & HA & HD).
    assert (Hv : val l (List.length pre) = amt y) by (rewrite HA, <- HD; apply val_split).
    assert (Hvb : Z.of_nat (val l (List.length pre)) < 2 ^ 32) by (apply val_bound; assumption).
    assert (HF : flat_b l = (flat_b D ++ (enc_b y ++ flat_b E))%list) by (rewrite HA at 1; apply flat_b_split).
    pose proof Hm as Hm0.
    rewrite HF in Hm.
    seprewrite_in (wa_app a (flat_b D) (enc_b y ++ flat_b E)) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b y) (flat_b E)) Hm.
    rewrite flat_b_length, HD in Hm. rewrite <- (put_addr a (Datatypes.length pre)) in Hm.
    change (enc_b y) with [W (bidder y); W (amt y)] in Hm. seprewrite_in wa2 Hm.
    rewrite <- Hv in Hm.
    repeat straightline.
    seprewrite_in wa2 Hm0.
    straightline_call.
    { refine (conj (_ : ((wa a (flat_b l) ⋆ wa st [z0] ⋆
          (scalar32 (Zmod.add st (bits.of_Z 32 4)) p0 ⋆ wa out ((pre ++ w0 :: post)%list) ⋆ R))%sep m))
        (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      - coqutil.Map.SeparationLogic.seprewrite (wa1 (mem := mem) st z0). ecancel_assumption.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - assumption.
      - lia.
      - exact Hvb.
      - assumption. }
    intros (-> & -> & (kk & ->) & Hm3).
    rewrite rcnt_rank in Hm3. fold (rk l (List.length pre)) in Hm3.
    assert (Hrk : Z.of_nat (rk l (List.length pre)) < 2 ^ 32) by (pose proof (rk_bound l _ Hj); lia).
    seprewrite_in wa1 Hm3.
    seprewrite_in (wa_app out pre (w0 :: post)) Hm3.
    seprewrite_in wa_cons Hm3.
    rewrite <- (out_addr out (Datatypes.length pre)) in Hm3.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|].
    assert (Hflag : W (Nat.b2n (wins K rr l (List.length pre)))
                    = W (Nat.b2n (negb (Nat.ltb (val l (List.length pre)) rr) && Nat.ltb (rk l (List.length pre)) K))).
    { rewrite (wins_scan K rr l _ Hj), rcnt_rank. reflexivity. }
    split; intros Hc.
    - repeat (match goal with z := _ |- _ => progress (unfold z in Hc) end).
      apply (proj1 (eq_cond _ K Hrk ltac:(assumption))) in Hc.
      repeat straightline.
      split; [close_trace|].
      rewrite Hc, Hflag. wa_goal.
      coqutil.Map.SeparationLogic.seprewrite (wa_app out pre (W (Nat.b2n (negb (Nat.ltb (val l (List.length pre)) rr) && Nat.ltb (rk l (List.length pre)) K)) :: post)).
      coqutil.Map.SeparationLogic.seprewrite (wa_cons (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (List.length pre))))).
      rewrite <- (out_addr out (Datatypes.length pre)).
      rewrite <- flag_win by assumption. unfold b2w.
      repeat (match goal with z := _ |- _ => subst z end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
    - repeat (match goal with z := _ |- _ => progress (unfold z in Hc) end).
      apply (proj2 (eq_cond _ K Hrk ltac:(assumption))) in Hc.
      repeat straightline.
      split; [close_trace|].
      rewrite Hc, Hflag. wa_goal.
      coqutil.Map.SeparationLogic.seprewrite (wa_app out pre (W (Nat.b2n (negb (Nat.ltb (val l (List.length pre)) rr) && Nat.ltb (rk l (List.length pre)) K)) :: post)).
      coqutil.Map.SeparationLogic.seprewrite (wa_cons (Zmod.add out (bits.of_Z 32 (4 * Z.of_nat (List.length pre))))).
      rewrite <- (out_addr out (Datatypes.length pre)).
      rewrite <- flag_win by assumption. unfold b2w.
      repeat (match goal with z := _ |- _ => subst z end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
  Qed.

  Global Instance spec_of_uni_clear : spec_of "uni_clear" :=
    fnspec! "uni_clear" a n k r st out / (l : list bid) (K rr : nat) (z0 z1 : word) (ws : list word) R,
    { requires k0 tr m := m =* wa a (flat_b l) * wa st [z0; z1] * wa out ws * R /\
        n = W (List.length l) /\ k = W K /\ r = W rr /\ List.length ws = List.length l /\
        Z.of_nat (List.length l) < 2 ^ 32 /\ Z.of_nat K < 2 ^ 32 /\ Z.of_nat rr < 2 ^ 32 /\ Forall bid_ok l;
      ensures K' T M := T = tr /\ (exists k', K' = k' ++ k0) /\
        exists c : word,
        M =* wa a (flat_b l) * wa st [c; W (uprice K rr l)] * wa out (List.map W (flags K rr l (List.length l))) * R }.

  Lemma cand_bound (l : list bid) K i : Forall bid_ok l -> Z.of_nat (cand K l i) < 2 ^ 32.
  Proof.
    intros H. induction i as [|i IH]; [cbn; lia|]. cbn [cand].
    destruct (Nat.eqb (rk l i) K); [apply val_bound, H|exact IH].
  Qed.

  Lemma uni_clear_ok : program_logic_goal_for_function! uni_clear.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa2 Hm.
    repeat straightline.
    assert (Hws : List.length ws = List.length l) by assumption.
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length l)
        (fun i m' => exists c : word,
           (wa a (flat_b l) ⋆ (wa st [c; W (cand K l i)] ⋆
             (wa out ((List.map W (flags K rr l i) ++ skipn i ws)%list) ⋆ R)))%sep m')
        ltac:(assumption) ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { exists z0. cbn [cand]. change (W 0) with (Zmod.of_Z (2 ^ 32) 0).
         change (List.map W (flags K rr l 0) ++ skipn 0 ws)%list with ws.
         coqutil.Map.SeparationLogic.seprewrite (wa2 (mem := mem) st z0 (Zmod.of_Z (2 ^ 32) 0)).
         repeat (match goal with z := _ |- _ => subst z end). ecancel_assumption. }
    3: { intros i mA kA trA Hi (cx & Hm2).
         assert (Hsk : exists w0 post, skipn i ws = w0 :: post /\ skipn (S i) ws = post).
         { destruct (nth_split (n := i) ws (W 0) ltac:(lia)) as (A & B & HA & HL).
           exists (nth i ws (W 0)), B. rewrite HA at 1 3. rewrite <- HL. split.
           - rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
           - rewrite skipn_app, skipn_all2 by lia. replace (S (List.length A) - List.length A)%nat with 1%nat by lia. reflexivity. }
         destruct Hsk as (w0 & post & Hsk & Hsk1).
         rewrite Hsk in Hm2.
         assert (Hlen : List.length (List.map W (flags K rr l i)) = i) by (rewrite length_map, flags_length; reflexivity).
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
           - ecancel_assumption.
           - reflexivity.
           - rewrite Hlen. reflexivity.
           - reflexivity.
           - reflexivity.
           - rewrite Hlen. exact Hi.
           - assumption.
           - assumption.
           - assumption.
           - assumption. }
         intros (-> & -> & (kk & ->) & Hm3).
         rewrite Hlen in Hm3.
         repeat straightline.
         split; [close_trace|].
         split; [reflexivity|].
         split.
         { repeat (match goal with z := map.put _ "t" _ |- _ => progress (unfold z) end). rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S i)). }
         exists (W (rk l i)). cbn [cand].
         rewrite flags_snoc, map_app, <- app_assoc, Hsk1. cbn [List.map app].
         replace (W (if Nat.eqb (rk l i) K then val l i else cand K l i))
           with (if Nat.eqb (rk l i) K then W (val l i) else W (cand K l i)) by (destruct (Nat.eqb (rk l i) K); reflexivity).
         ecancel_assumption. }
    2: { repeat (match goal with z := map.put _ _ _ |- _ => progress (unfold z) end). repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 mq1 lq1 ((kx1 & ->) & -> & -> & (cx & Hm2)).
         rewrite skipn_all2, app_nil_r in Hm2 by lia.
         assert (Hcb : Z.of_nat (cand K l (List.length l)) < 2 ^ 32) by (apply cand_bound; assumption).
         seprewrite_in wa2 Hm2.
         repeat straightline.
         hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
         - repeat (match goal with z := _ |- _ => progress (unfold z in Hv) end).
           apply (proj1 (lt_cond _ rr Hcb ltac:(assumption))) in Hv.
           repeat straightline.
           split; [close_trace|].
           exists cx. rewrite <- (cand_uprice K rr l).
           rewrite (Nat.max_l rr) by (apply Nat.ltb_lt in Hv; lia).
           wa_goal. repeat (match goal with z := _ |- _ => subst z end). ecancel_assumption.
         - repeat (match goal with z := _ |- _ => progress (unfold z in Hv) end).
           apply (proj2 (lt_cond _ rr Hcb ltac:(assumption))) in Hv.
           repeat straightline.
           split; [close_trace|].
           exists cx. rewrite <- (cand_uprice K rr l).
           rewrite (Nat.max_r rr) by (apply Nat.ltb_ge in Hv; lia).
           wa_goal. repeat (match goal with z := _ |- _ => subst z end). ecancel_assumption. }
  Qed.
End WithParameters.
