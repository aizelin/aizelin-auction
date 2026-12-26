(** Témoin de [UniformE2E.uni_clear_binary] : un état initial concret qui en vérifie toutes les hypothèses (le théorème
    n'est donc pas vide), et exécution calculée du binaire depuis cet état, indépendante des preuves du compilateur.
    Disposition : binaire (920 octets) en 0, pile de 400 octets, puis les offres, [st] et [out] ; adresse de retour 4096. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array.
Require Import compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine.
From AizelinAuction Require Import Auction AuctionImpl Uniform UniformImpl MemAuc UniformSize Machine Binary BinaryWitness UniformE2E.
Local Open Scope Z_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

Definition stack_lo0 : word := bits.of_Z 32 920.
Definition stack_hi0 : word := bits.of_Z 32 1320.
Definition st0 (l : list bid) : word := Zmod.add stack_hi0 (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_b l)))).
Definition out0 (l : list bid) : word := Zmod.add (st0 l) (bits.of_Z 32 8).
Definition ret0 : word := bits.of_Z 32 4096.

Definition reg0 (l : list bid) (K rr : nat) (r : Z) : word :=
  if r =? 1 then ret0 else if r =? 2 then stack_hi0 else if r =? 10 then stack_hi0 else
  if r =? 11 then W (List.length l) else if r =? 12 then W K else if r =? 13 then W rr else
  if r =? 14 then st0 l else if r =? 15 then out0 l else bits.of_Z 32 0.

Definition ws0 (l : list bid) : list word := repeat (W 0) (List.length l).

(** État initial : les offres [l] après la pile, puis [st] et [out] à zéro. *)
Definition init (l : list bid) (K rr : nat) : RM :=
  init_state binary_uni 400 (flat_b l ++ [W 0; W 0] ++ ws0 l) (bits.of_Z 32 entry_uni) (reg0 l K rr).

Lemma init_data (l : list bid) (K rr : nat) : Z.of_nat (List.length l) <= 1048576 ->
  (ptsto_bytes (bits.of_Z 32 0) binary_uni * mem_available stack_lo0 stack_hi0 *
     (wa stack_hi0 (flat_b l) * wa (st0 l) [W 0; W 0] * wa (out0 l) (ws0 l)) * emp True)%sep (getMem (init l K rr)).
Proof.
  intros Hl. apply (proj2 (sep_emp_True_r _ _)).
  pose proof (init_mem binary_uni 400 (flat_b l ++ [W 0; W 0] ++ ws0 l) (bits.of_Z 32 entry_uni) (reg0 l K rr)) as H.
  rewrite (proj1 binary_uni_facts) in H.
  specialize (H ltac:(unfold ws0; rewrite !length_app, repeat_length, flat_b_length; cbn [List.length]; lia)).
  change (Z.of_nat 920 + Z.of_nat 400) with 1320 in H. change (Z.of_nat 920) with 920 in H.
  change (array scalar32 (bits.of_Z 32 4)) with (wa (mem := mem32)) in H.
  seprewrite_in (@wa_app mem32 _) H. seprewrite_in (@wa_app mem32 _) H.
  change (4 * Z.of_nat (List.length [W 0; W 0])) with 8 in H.
  unfold init, out0, st0, stack_lo0, stack_hi0. ecancel_assumption.
Qed.

(** Le théorème appliqué à [init] : toutes ses hypothèses sont satisfaites pour toute liste d'au plus 2^20 offres. *)
Theorem uni_clear_binary_init (l : list bid) (K rr : nat) :
  Z.of_nat (List.length l) <= 1048576 -> Z.of_nat K < 2 ^ 32 -> Z.of_nat rr < 2 ^ 32 -> Forall bid_ok l ->
  exists (n : nat) (final : RM) (c : word),
    steps n (init l K rr) = Some final /\
    getPc final = ret0 /\
    (ptsto_bytes (bits.of_Z 32 0) binary_uni * mem_available stack_lo0 stack_hi0 *
       (wa stack_hi0 (flat_b l) * wa (st0 l) [c; W (uprice K rr l)] *
        wa (out0 l) (List.map W (flags K rr l (List.length l)))) * emp True)%sep (getMem final).
Proof.
  intros Hl HK Hr Hok.
  destruct (uni_clear_binary (init l K rr) (bits.of_Z 32 0) stack_lo0 stack_hi0 ret0 stack_hi0 (st0 l) (out0 l) l K rr
              (W 0) (W 0) (ws0 l) (emp True)) as (n & final & c & Hs & Hpc & Hm & _).
  - apply init_data. exact Hl.
  - apply init_xaddrs.
  - reflexivity.
  - rewrite (proj2 binary_uni_facts). vm_compute. discriminate.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (regs_of_get (reg0 l K rr) 1 ltac:(lia)).
  - reflexivity.
  - exact (regs_of_get (reg0 l K rr) 2 ltac:(lia)).
  - exact (regs_of_get (reg0 l K rr) 10 ltac:(lia)).
  - exact (regs_of_get (reg0 l K rr) 11 ltac:(lia)).
  - exact (regs_of_get (reg0 l K rr) 12 ltac:(lia)).
  - exact (regs_of_get (reg0 l K rr) 13 ltac:(lia)).
  - exact (regs_of_get (reg0 l K rr) 14 ltac:(lia)).
  - exact (regs_of_get (reg0 l K rr) 15 ltac:(lia)).
  - intros r H. eexists. exact (regs_of_get (reg0 l K rr) r H).
  - discriminate.
  - apply repeat_length.
  - lia.
  - exact HK.
  - exact Hr.
  - exact Hok.
  - exists n, final, c. auto.
Qed.

Definition l0 : list bid := [mkbid 1 5; mkbid 2 9; mkbid 3 7].

Lemma l0_ok : Forall bid_ok l0.
Proof. repeat constructor; cbn; lia. Qed.

(** Une unité, réserve 3 : l'offre 1 (montant 9) gagne, au prix 7.  Deux unités : les offres 1 et 2, au prix 5. *)
Theorem witness_one_unit : exists n final c,
  steps n (init l0 1 3) = Some final /\ getPc final = ret0 /\
  (ptsto_bytes (bits.of_Z 32 0) binary_uni * mem_available stack_lo0 stack_hi0 *
     (wa stack_hi0 (flat_b l0) * wa (st0 l0) [c; W 7] * wa (out0 l0) [W 0; W 1; W 0]) * emp True)%sep (getMem final).
Proof. apply (uni_clear_binary_init l0 1 3); [cbn; lia|lia|lia|exact l0_ok]. Qed.

Theorem witness_two_units : exists n final c,
  steps n (init l0 2 3) = Some final /\ getPc final = ret0 /\
  (ptsto_bytes (bits.of_Z 32 0) binary_uni * mem_available stack_lo0 stack_hi0 *
     (wa stack_hi0 (flat_b l0) * wa (st0 l0) [c; W 5] * wa (out0 l0) [W 0; W 1; W 1]) * emp True)%sep (getMem final).
Proof. apply (uni_clear_binary_init l0 2 3); [cbn; lia|lia|lia|exact l0_ok]. Qed.

(** * Contre-épreuve : exécution calculée du binaire (sans le théorème ni le compilateur prouvé).
    Les 4 mots observés sont le prix ([st + 4]) puis les 3 drapeaux. *)
Definition prix0 : word := Zmod.add (st0 l0) (bits.of_Z 32 4).
Example run_one_unit : option_map snd (observe ret0 prix0 4 (init l0 1 3)) = Some [Some 7; Some 0; Some 1; Some 0].
Proof. vm_compute. reflexivity. Qed.
Example run_two_units : option_map snd (observe ret0 prix0 4 (init l0 2 3)) = Some [Some 5; Some 0; Some 1; Some 1].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions uni_clear_binary_init.
