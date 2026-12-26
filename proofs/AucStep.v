(** Preuves des fonctions de src/AuctionCode.v : un pas, le balayage, l'enchère complète. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses Bool.
Import ListNotations.
From AizelinAuction Require Import Auction AuctionImpl AuctionCode MemAuc Tactics Loop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.


(** Bornes de l'état du balayage. *)
Lemma scan_bounds (l : list bid) j : (j <= List.length l)%nat -> Z.of_nat (List.length l) < 2 ^ 32 -> Forall bid_ok l ->
  let '(b, k, p) := scan j l in Z.of_nat b < 2 ^ 32 /\ Z.of_nat k < 2 ^ 32 /\ Z.of_nat p < 2 ^ 32.
Proof.
  intros Hj Hl Hok. pose proof (scan_inv l j Hj) as Hi. destruct (scan j l) as [[b k] p]. destruct Hi as (Hb & Hk & Hp & _).
  assert (Hs : (smax (firstn j l) <= Z.to_nat (2 ^ 32 - 1))%nat).
  { apply smax_le_iff. intros c Hc. rewrite Forall_forall in Hok. destruct (Hok c) as [_ Hc2].
    - rewrite <- (firstn_skipn j l). apply in_or_app. left. exact Hc.
    - lia. }
  lia.
Qed.

Local Notation word := (bits 32).

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  (* Le code n'appelle aucun [interact] : les preuves valent pour toute spécification externe. *)
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Global Instance spec_of_auc_step : spec_of "auc_step" :=
    fnspec! "auc_step" a st t / (D r : list bid) (x : bid) (bb k p : nat) R,
    { requires k0 tr m := m =* wa a ((flat_b D ++ (enc_b x ++ flat_b r))%list) * wa st [W bb; W k; W p] * R /\
        t = W (List.length D) /\ Z.of_nat (List.length D) < 2 ^ 32 /\ bid_ok x /\
        Z.of_nat bb < 2 ^ 32 /\ Z.of_nat k < 2 ^ 32 /\ Z.of_nat p < 2 ^ 32;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        M =* wa a ((flat_b D ++ (enc_b x ++ flat_b r))%list) *
             wa st (enc_s (sstep (bb, k, p) (List.length D) (amt x))) * R }.

  Lemma auc_step_ok : program_logic_goal_for_function! auc_step.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa3 Hm.
    seprewrite_in (wa_app a (flat_b D) (enc_b x ++ flat_b r)) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b x) (flat_b r)) Hm.
    rewrite flat_b_length in Hm. rewrite <- (put_addr a (Datatypes.length D)) in Hm.
    change (enc_b x) with [W (bidder x); W (amt x)] in Hm. seprewrite_in wa2 Hm.
    repeat straightline.
    match goal with Hq : bid_ok x |- _ => destruct Hq as (Hx1 & Hx2) end.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff in Hv.
      rewrite W_ltb in Hv by assumption.
      repeat straightline.
      cbn [sstep]. rewrite Hv. cbn [enc_s].
      split; [close_trace|].
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_b D) (enc_b x ++ flat_b r)).
      coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b x) (flat_b r)).
      rewrite flat_b_length. rewrite <- (put_addr a (Datatypes.length D)).
      change (enc_b x) with [W (bidder x); W (amt x)]. wa_goal.
      repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
      ecancel_assumption.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff0 in Hv.
      rewrite W_ltb in Hv by assumption.
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      + repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        apply ub_iff in Hv2. rewrite W_ltb in Hv2 by assumption.
        repeat straightline.
        cbn [sstep]. rewrite Hv. rewrite (Nat.max_r p (amt x)) by (apply Nat.ltb_lt in Hv2; lia). cbn [enc_s].
        split; [close_trace|].
        coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_b D) (enc_b x ++ flat_b r)).
        coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b x) (flat_b r)).
        rewrite flat_b_length. rewrite <- (put_addr a (Datatypes.length D)).
        change (enc_b x) with [W (bidder x); W (amt x)]. wa_goal.
        repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
        change (W 1) with (Zmod.of_Z (2 ^ 32) 1). ecancel_assumption.
      + repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        apply ub_iff0 in Hv2. rewrite W_ltb in Hv2 by assumption.
        repeat straightline.
        cbn [sstep]. rewrite Hv. rewrite (Nat.max_l p (amt x)) by (apply Nat.ltb_ge in Hv2; lia). cbn [enc_s].
        split; [close_trace|].
        coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_b D) (enc_b x ++ flat_b r)).
        coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b D))))) (enc_b x) (flat_b r)).
        rewrite flat_b_length. rewrite <- (put_addr a (Datatypes.length D)).
        change (enc_b x) with [W (bidder x); W (amt x)]. wa_goal.
        repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
        change (W 1) with (Zmod.of_Z (2 ^ 32) 1). ecancel_assumption.

  Qed.
  Lemma split_at (A : list bid) j : (j < List.length A)%nat ->
    A = (firstn j A ++ nth j A (mkbid 0 0) :: skipn (S j) A)%list.
  Proof.
    intros H. destruct (nth_split A (mkbid 0 0) H) as (l1 & l2 & E & Hl). remember (nth j A (mkbid 0 0)) as x eqn:Hx. subst j. rewrite E. rewrite firstn_app, skipn_app, firstn_all, skipn_all2 by (cbn; lia). replace (S (Datatypes.length l1) - Datatypes.length l1)%nat with 1%nat by lia. replace (Datatypes.length l1 - Datatypes.length l1)%nat with 0%nat by lia. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Global Instance spec_of_auc_scan : spec_of "auc_scan" :=
    fnspec! "auc_scan" a n st / (l : list bid) (z0 z1 z2 : word) R,
    { requires k0 tr m := m =* wa a (flat_b l) * wa st [z0; z1; z2] * R /\
        n = W (List.length l) /\ Z.of_nat (List.length l) < 2 ^ 32 /\ Forall bid_ok l;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        M =* wa a (flat_b l) * wa st (enc_s (scan (List.length l) l)) * R }.

  Lemma auc_scan_ok : program_logic_goal_for_function! auc_scan.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa3 Hm.
    repeat straightline.
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length l)
        (fun j m' => (wa a (flat_b l) ⋆ (wa st (enc_s (scan j l)) ⋆ R))%sep m')
        ltac:(assumption) ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { cbn [scan enc_s]. change (W 0) with (Zmod.of_Z (2 ^ 32) 0).
         coqutil.Map.SeparationLogic.seprewrite (wa3 st (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 0)).
         repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption. }
    3: { intros j mA kA trA Hj Hm2.
         pose proof (split_at l j Hj) as HA.
         assert (HF : flat_b l = (flat_b (firstn j l) ++ (enc_b (nth j l (mkbid 0 0)) ++ flat_b (skipn (S j) l)))%list).
         { rewrite HA at 1. unfold flat_b. rewrite flat_map_app. cbn [flat_map]. reflexivity. }
         assert (Hx : bid_ok (nth j l (mkbid 0 0))).
         { rewrite Forall_forall in *. match goal with HF2 : forall x, In x l -> bid_ok x |- _ => apply HF2; apply nth_In; exact Hj end. }
         pose proof (scan_bounds l j ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hsb.
         destruct (scan j l) as [[bb k] p] eqn:Es. destruct Hsb as (Hb1 & Hk1 & Hp1).
         rewrite HF in Hm2. cbn [enc_s] in Hm2.
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
           - ecancel_assumption.
           - unfold W at 1. rewrite length_firstn, Nat.min_l by lia. reflexivity.
           - rewrite length_firstn, Nat.min_l by lia. lia.
           - exact Hx.
           - exact Hb1.
           - exact Hk1.
           - exact Hp1. }
         intros (-> & -> & (kk & ->) & Hm3).
         repeat straightline.
         split; [close_trace|].
         split; [reflexivity|].
         split.
         { repeat (match goal with y := map.put _ "t" _ |- _ => progress (unfold y) end). rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S j)). }
         rewrite <- HF in Hm3. cbn [scan]. rewrite Es.
         rewrite length_firstn, Nat.min_l in Hm3 by lia.
         repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption. }
    2: { repeat (match goal with y := map.put _ _ _ |- _ => progress (unfold y) end). repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 mq1 lq1 ((kx1 & ->) & -> & -> & Hm2).
         repeat straightline.
         split; [close_trace|].
         ecancel_assumption. }
  Qed.
  Global Instance spec_of_auc_clear : spec_of "auc_clear" :=
    fnspec! "auc_clear" a n r st / (l : list bid) (rr : nat) (z0 z1 z2 : word) R,
    { requires k0 tr m := m =* wa a (flat_b l) * wa st [z0; z1; z2] * R /\
        n = W (List.length l) /\ r = W rr /\ Z.of_nat (List.length l) < 2 ^ 32 /\ Z.of_nat rr < 2 ^ 32 /\ Forall bid_ok l;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k0) /\
        M =* wa a (flat_b l) * wa st (enc_out (clear rr l)) * R }.

  Lemma auc_clear_ok : program_logic_goal_for_function! auc_clear.
  Proof.
    repeat straightline.
    straightline_call.
    { refine (conj (_ : ((wa a (flat_b l) ⋆ wa st [z0; z1; z2] ⋆ R)%sep m)) (conj _ (conj _ _))); [ecancel_assumption|reflexivity|assumption|assumption]. }
    intros (-> & -> & (kk & ->) & Hm3).
    pose proof (scan_bounds l (List.length l) (le_n _) ltac:(assumption) ltac:(assumption)) as Hsb.
    rewrite <- decide_clear.
    destruct (scan (List.length l) l) as [[bb k] p] eqn:Es. destruct Hsb as (Hb1 & Hk1 & Hp1).
    cbn [enc_s] in Hm3. seprewrite_in wa3 Hm3.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply (proj1 (or_cond (List.length l) bb rr ltac:(assumption) ltac:(assumption) ltac:(assumption))) in Hv.
      repeat straightline.
      split; [close_trace|].
      unfold decide. rewrite Hv. cbn [enc_out]. wa_goal.
      repeat (match goal with y := _ |- _ => subst y end).
      change (W 0) with (Zmod.of_Z (2 ^ 32) 0).
      ecancel_assumption.
    - repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply (or_cond0 (List.length l) bb rr ltac:(assumption) ltac:(assumption) ltac:(assumption)) in Hv.
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      + repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        apply ub_iff in Hv2. rewrite W_ltb in Hv2 by assumption.
        repeat straightline.
        split; [close_trace|].
        unfold decide. rewrite Hv. cbn [enc_out]. wa_goal.
        rewrite (Nat.max_l rr p) by (apply Nat.ltb_lt in Hv2; lia).
        repeat (match goal with y := _ |- _ => subst y end).
        change (W 1) with (Zmod.of_Z (2 ^ 32) 1). ecancel_assumption.
      + repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        apply ub_iff0 in Hv2. rewrite W_ltb in Hv2 by assumption.
        repeat straightline.
        split; [close_trace|].
        unfold decide. rewrite Hv. cbn [enc_out]. wa_goal.
        rewrite (Nat.max_r rr p) by (apply Nat.ltb_ge in Hv2; lia).
        repeat (match goal with y := _ |- _ => subst y end).
        change (W 1) with (Zmod.of_Z (2 ^ 32) 1). ecancel_assumption.
  Qed.
End WithParameters.
