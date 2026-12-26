(** Témoin de [AuctionE2E.auc_clear_binary] : un état initial concret qui en vérifie toutes les hypothèses (le théorème
    n'est donc pas vide), et exécution calculée du binaire depuis cet état, indépendante des preuves du compilateur.
    Disposition : binaire (560 octets) en 0, pile de 200 octets, puis les offres et [st] ; adresse de retour 4096. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinAuction Require Import Auction AuctionImpl MemAuc AuctionSize Machine Binary BinaryWitness AuctionE2E.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

Definition stack_lo0 : word := bits.of_Z 32 560.
Definition stack_hi0 : word := bits.of_Z 32 760.
Definition st0 (l : list bid) : word := Zmod.add stack_hi0 (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b l)))).
Definition ret0 : word := bits.of_Z 32 4096.

Definition reg0 (l : list bid) (rr : nat) (r : Z) : word :=
  if r =? 1 then ret0 else if r =? 2 then stack_hi0 else if r =? 10 then stack_hi0 else
  if r =? 11 then W (List.length l) else if r =? 12 then W rr else if r =? 13 then st0 l else bits.of_Z 32 0.

(** État initial : les offres [l] après la pile, [st] à zéro après les offres. *)
Definition init (l : list bid) (rr : nat) : RM :=
  init_state binary_auc 200 (flat_b l ++ [W 0; W 0; W 0]) (bits.of_Z 32 entry_auc) (reg0 l rr).

Lemma init_data (l : list bid) (rr : nat) : Z.of_nat (List.length l) <= 1048576 ->
  (ptsto_bytes (bits.of_Z 32 0) binary_auc * mem_available stack_lo0 stack_hi0 *
     (wa stack_hi0 (flat_b l) * wa (st0 l) [W 0; W 0; W 0]) * emp True)%sep (getMem (init l rr)).
Proof.
  intros Hl. apply (proj2 (sep_emp_True_r _ _)).
  pose proof (init_mem binary_auc 200 (flat_b l ++ [W 0; W 0; W 0]) (bits.of_Z 32 entry_auc) (reg0 l rr)) as H.
  rewrite (proj1 binary_auc_facts) in H.
  specialize (H ltac:(rewrite length_app, flat_b_length; cbn [List.length]; lia)).
  change (Z.of_nat 560 + Z.of_nat 200) with 760 in H. change (Z.of_nat 560) with 560 in H.
  change (array scalar32 (bits.of_Z 32 4)) with (wa (mem := mem32)) in H.
  seprewrite_in (@wa_app mem32 _) H. unfold init, st0, stack_lo0, stack_hi0. ecancel_assumption.
Qed.

(** Le théorème appliqué à [init] : toutes ses hypothèses sont satisfaites pour toute liste d'au plus 2^20 offres. *)
Theorem auc_clear_binary_init (l : list bid) (rr : nat) :
  Z.of_nat (List.length l) <= 1048576 -> Z.of_nat rr < 2 ^ 32 -> Forall bid_ok l ->
  exists (n : nat) (final : RM),
    steps n (init l rr) = Some final /\
    getPc final = ret0 /\
    (ptsto_bytes (bits.of_Z 32 0) binary_auc * mem_available stack_lo0 stack_hi0 *
       (wa stack_hi0 (flat_b l) * wa (st0 l) (enc_out (clear rr l))) * emp True)%sep (getMem final).
Proof.
  intros Hl Hr Hok.
  destruct (auc_clear_binary (init l rr) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l) l rr
              (W 0) (W 0) (W 0) (emp True)) as (n & final & Hs & Hpc & Hm & _).
  - apply init_data. exact Hl.
  - apply init_xaddrs.
  - reflexivity.
  - rewrite (proj2 binary_auc_facts). vm_compute. discriminate.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (regs_of_get (reg0 l rr) 1 ltac:(lia)).
  - reflexivity.
  - exact (regs_of_get (reg0 l rr) 2 ltac:(lia)).
  - exact (regs_of_get (reg0 l rr) 10 ltac:(lia)).
  - exact (regs_of_get (reg0 l rr) 11 ltac:(lia)).
  - exact (regs_of_get (reg0 l rr) 12 ltac:(lia)).
  - exact (regs_of_get (reg0 l rr) 13 ltac:(lia)).
  - intros r H. eexists. exact (regs_of_get (reg0 l rr) r H).
  - discriminate.
  - lia.
  - exact Hr.
  - exact Hok.
  - exists n, final. auto.
Qed.

Definition l0 : list bid := [mkbid 1 5; mkbid 2 9; mkbid 3 7].

Lemma l0_ok : Forall bid_ok l0.
Proof. repeat constructor; cbn; lia. Qed.

(** Vente : l'offre 1 (montant 9) gagne et paie 7.  Pas de vente avec une réserve de 100. *)
Theorem witness_sale : exists n final,
  steps n (init l0 3) = Some final /\ getPc final = ret0 /\
  (ptsto_bytes (bits.of_Z 32 0) binary_auc * mem_available stack_lo0 stack_hi0 *
     (wa stack_hi0 (flat_b l0) * wa (st0 l0) [W 1; W 1; W 7]) * emp True)%sep (getMem final).
Proof. apply (auc_clear_binary_init l0 3); [cbn; lia|lia|exact l0_ok]. Qed.

Theorem witness_nosale : exists n final,
  steps n (init l0 100) = Some final /\ getPc final = ret0 /\
  (ptsto_bytes (bits.of_Z 32 0) binary_auc * mem_available stack_lo0 stack_hi0 *
     (wa stack_hi0 (flat_b l0) * wa (st0 l0) [W 0; W 0; W 0]) * emp True)%sep (getMem final).
Proof. apply (auc_clear_binary_init l0 100); [cbn; lia|lia|exact l0_ok]. Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans le théorème ni le compilateur prouvé) *)
Example run_sale : option_map snd (observe ret0 (st0 l0) 3 (init l0 3)) = Some [Some 1; Some 1; Some 7].
Proof. vm_compute. reflexivity. Qed.
Example run_nosale : option_map snd (observe ret0 (st0 l0) 3 (init l0 100)) = Some [Some 0; Some 0; Some 0].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions auc_clear_binary_init.
