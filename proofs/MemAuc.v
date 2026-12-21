(** Représentation mémoire : listes de mots de 32 bits (tableaux de scalaires) ; offres à 2 mots, état et sortie à 3 mots. *)
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.
From AizelinAuction Require Import Auction AuctionImpl.
Local Open Scope Z_scope.

Local Notation word := (bits 32).
Definition W (n : nat) : word := bits.of_Z 32 (Z.of_nat n).
Definition enc_b (o : bid) : list word := [W (bidder o); W (amt o)].
Definition flat_b (l : list bid) : list word := flat_map enc_b l.
Definition enc_s (s : sst) : list word := let '(b, k, p) := s in [W b; W k; W p].
Definition enc_out (o : outcome) : list word :=
  match o with NoSale => [W 0; W 0; W 0] | Sale k p => [W 1; W k; W p] end.
Definition bid_ok (o : bid) : Prop := (Z.of_nat (bidder o) < 2 ^ 32 /\ Z.of_nat (amt o) < 2 ^ 32)%Z.

Section Mem.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Definition wa (a : word) (ws : list word) : mem -> Prop := array scalar32 (bits.of_Z 32 4) a ws.

  Lemma addr_add (a : word) (x y : Z) :
    Zmod.add (Zmod.add a (bits.of_Z 32 x)) (bits.of_Z 32 y) = Zmod.add a (bits.of_Z 32 (x + y)).
  Proof.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !bits.unsigned_of_Z.
    repeat (first [rewrite Z.add_mod_idemp_r by lia | rewrite Z.add_mod_idemp_l by lia]).
    f_equal. lia.
  Qed.

  Lemma wa_app a l1 l2 :
    Lift1Prop.iff1 (wa a (l1 ++ l2)) (sep (wa a l1) (wa (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (length l1)))) l2)).
  Proof. unfold wa. rewrite array_append. reflexivity. Qed.

  Lemma wa1 (a w : word) : Lift1Prop.iff1 (wa a [w]) (scalar32 a w).
  Proof. unfold wa. rewrite array_cons, array_nil. rewrite sep_emp_True_r. reflexivity. Qed.

  Local Notation "x + y" := (Zmod.add x y) : zmod_scope.
  Local Open Scope zmod_scope.
  Lemma wa2 (a w0 w1 : word) :
    Lift1Prop.iff1 (wa a [w0; w1]) (sep (scalar32 a w0) (scalar32 (a + bits.of_Z 32 4) w1)).
  Proof. unfold wa. rewrite !array_cons, array_nil. rewrite sep_emp_True_r. reflexivity. Qed.

  Lemma wa3 (a w0 w1 w2 : word) :
    Lift1Prop.iff1 (wa a [w0; w1; w2])
      (sep (scalar32 a w0) (sep (scalar32 (a + bits.of_Z 32 4) w1) (scalar32 (a + bits.of_Z 32 8) w2))).
  Proof.
    unfold wa. rewrite !array_cons, array_nil.
    rewrite !addr_add. cbn [Z.add].
    rewrite sep_emp_True_r. reflexivity.
  Qed.
End Mem.

Ltac wa_goal :=
  repeat (match goal with
  | |- context [wa ?a [?w0; ?w1; ?w2]] => coqutil.Map.SeparationLogic.seprewrite (wa3 a w0 w1 w2)
  | |- context [wa ?a [?w0; ?w1]] => coqutil.Map.SeparationLogic.seprewrite (wa2 a w0 w1)
  end).

Lemma W_S n : W (S n) = Zmod.add (W n) (bits.of_Z 32 1).
Proof. unfold W. apply Zmod.unsigned_inj. rewrite Nat2Z.inj_succ, Zmod.unsigned_add, !bits.unsigned_of_Z. rewrite Z.add_mod_idemp_l by lia. try (f_equal; lia). Qed.
Lemma W_unsigned n : (Z.of_nat n < 2 ^ 32) -> Zmod.unsigned (W n) = Z.of_nat n.
Proof. intros H. unfold W. rewrite bits.unsigned_of_Z_small; [reflexivity|]. split; lia. Qed.
Lemma W_inj a b : (Z.of_nat a < 2 ^ 32) -> (Z.of_nat b < 2 ^ 32) -> W a = W b -> a = b.
Proof. intros Ha Hb H. apply (f_equal Zmod.unsigned) in H. rewrite !W_unsigned in H by assumption. lia. Qed.

(** Conditions de bedrock2 : une comparaison vaut 1 ou 0. *)
Lemma ub_iff (c : bool) : Zmod.unsigned (if c then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> c = true.
Proof. destruct c; vm_compute; split; intros; congruence. Qed.
Lemma ub_iff0 (c : bool) : Zmod.unsigned (if c then (1%Zmod : word) else (0%Zmod : word)) = 0 <-> c = false.
Proof. destruct c; vm_compute; split; intros; congruence. Qed.
Lemma W0 : W 0 = (0%Zmod : word). Proof. reflexivity. Qed.
Lemma W1 : W 1 = (1%Zmod : word). Proof. reflexivity. Qed.
Lemma W_ltb a b : (Z.of_nat a < 2 ^ 32)%Z -> (Z.of_nat b < 2 ^ 32)%Z ->
  (Zmod.unsigned (W a) <? Zmod.unsigned (W b))%Z = Nat.ltb a b.
Proof.
  intros Ha Hb. rewrite !W_unsigned by assumption.
  destruct (Nat.ltb_spec a b) as [H|H]; [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
Qed.
Lemma W_eqb a b : (Z.of_nat a < 2 ^ 32)%Z -> (Z.of_nat b < 2 ^ 32)%Z -> Zmod.eqb (W a) (W b) = Nat.eqb a b.
Proof.
  intros Ha Hb. destruct (Zmod.eqb_spec (W a) (W b)) as [H|H]; destruct (Nat.eqb_spec a b) as [H2|H2]; try reflexivity; exfalso.
  - apply H2. apply W_inj; assumption.
  - apply H. rewrite H2. reflexivity.
Qed.
Lemma lt_ub_iff x y : (Z.of_nat x < 2 ^ 32)%Z -> (Z.of_nat y < 2 ^ 32)%Z ->
  (Zmod.unsigned (if (Zmod.unsigned (W x) <? Zmod.unsigned (W y))%Z then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> Nat.ltb x y = true)%Z.
Proof.
  intros Hx Hy. rewrite W_ltb by assumption. destruct (Nat.ltb x y); vm_compute; split; intros; congruence.
Qed.

Lemma flat_b_length l : length (flat_b l) = (2 * length l)%nat.
Proof. unfold flat_b. induction l as [|o t IH]; cbn [flat_map length]; [reflexivity|]. rewrite length_app, IH. unfold enc_b. cbn [length]. lia. Qed.

(** Adresse de l'offre de position [r] : a + r*8 (+ 4 pour le montant). *)
Lemma put_addr (a : word) r :
  Zmod.add a (Zmod.mul (W r) (bits.of_Z 32 8)) = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (2 * r))).
Proof. unfold W. rewrite Nat2Z.inj_mul. ZnWords. Qed.

Lemma or_cond q b r : (Z.of_nat q < 2 ^ 32)%Z -> (Z.of_nat b < 2 ^ 32)%Z -> (Z.of_nat r < 2 ^ 32)%Z ->
  (Zmod.unsigned (Zmod.or (if Zmod.eqb (W q) (Zmod.of_Z (2 ^ 32) 0) then (1%Zmod : word) else (0%Zmod : word))
                          (if (Zmod.unsigned (W b) <? Zmod.unsigned (W r))%Z then (1%Zmod : word) else (0%Zmod : word))) <> 0
   <-> (Nat.eqb q 0 || Nat.ltb b r)%bool = true)%Z.
Proof.
  intros Hq Hb Hr. change (Zmod.of_Z (2 ^ 32) 0) with (W 0). rewrite (W_eqb q 0 Hq) by (cbn; lia).
  rewrite W_ltb by assumption.
  destruct (Nat.eqb q 0), (Nat.ltb b r); vm_compute; split; intros; congruence.
Qed.

Lemma or_cond0 q b r : (Z.of_nat q < 2 ^ 32)%Z -> (Z.of_nat b < 2 ^ 32)%Z -> (Z.of_nat r < 2 ^ 32)%Z ->
  Zmod.unsigned (Zmod.or (if Zmod.eqb (W q) (Zmod.of_Z (2 ^ 32) 0) then (1%Zmod : word) else (0%Zmod : word))
                         (if (Zmod.unsigned (W b) <? Zmod.unsigned (W r))%Z then (1%Zmod : word) else (0%Zmod : word))) = 0%Z
   -> (Nat.eqb q 0 || Nat.ltb b r)%bool = false.
Proof.
  intros Hq Hb Hr H0. destruct ((Nat.eqb q 0 || Nat.ltb b r)%bool) eqn:E; [|reflexivity].
  exfalso. pose proof (proj2 (or_cond q b r Hq Hb Hr) E) as H1. apply H1. exact H0.
Qed.
