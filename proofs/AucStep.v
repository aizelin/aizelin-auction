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
        ecancel_assumption.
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
        ecancel_assumption.

  Qed.
End WithParameters.
