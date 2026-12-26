(** Bout en bout, prix uniforme pour K unités : le binaire RV32IM de [uni_count], [uni_rank], [uni_one], [uni_clear]
    (compilateur prouvé de bedrock2), appelé à [uni_clear] et exécuté par la sémantique riscv-coq, revient à l'appelant en
    écrivant le prix [uprice] (prix d'équilibre du marché) et le drapeau de chaque offre.  Théorème :
    [uni_clear_binary] ; témoin : UniformWitness.v. *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.MMIO compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.RiscvMachine.
From AizelinAuction Require Import Auction AuctionImpl Uniform UniformImpl UniformCode MemAuc UniformStep UniformSize Machine Binary.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).

(** * Le binaire *)
Definition binary_uni : list byte := instrencode instrs_uni.
(** Décalage de [uni_clear] dans le binaire. *)
Definition entry_uni : Z := 660.

Lemma entry_uni_ok : map.get (map.of_list finfo_uni) "uni_clear" = Some entry_uni.
Proof. vm_compute. reflexivity. Qed.
(** 920 octets, 57 mots de pile. *)
Lemma binary_uni_facts : List.length binary_uni = 920%nat /\ req_stack_uni = 57.
Proof. vm_compute. auto. Qed.
Lemma compile_uni : compile compile_ext_call fs_uni = Success (instrs_uni, finfo_uni, req_stack_uni).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_uni : valid_src_funs fs_uni = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodup_uni : NoDup (map fst fs_uni).
Proof. cbn [fs_uni map fst]. repeat constructor; cbn; intuition discriminate. Qed.
Lemma wf_uni : wf_instrs instrs_uni.
Proof. solve_wf_instrs. Qed.

(** * Niveau source : les quatre preuves enchaînées *)
Theorem uni_clear_linked (pick_sp : PickSp) :
  spec_of_uni_clear (mem := mem32) (ext_spec := ext0) (map.of_list fs_uni).
Proof.
  apply uni_clear_ok; [reflexivity|]. apply uni_one_ok; [reflexivity|].
  apply uni_rank_ok; [reflexivity|]. apply uni_count_ok; reflexivity.
Qed.

(** Mémoire de sortie : [st] reçoit un compteur [c] quelconque puis le prix ; [out] un drapeau (0 ou 1) par offre. *)
Definition uni_post (a st out : word) (l : list bid) (K rr : nat) : mem32 -> Prop :=
  fun m => exists c : word,
    (wa a (flat_b l) * wa st [c; W (uprice K rr l)] * wa out (List.map W (flags K rr l (List.length l))))%sep m.

Lemma uni_call (a st out : word) (l : list bid) (K rr : nat) (z0 z1 : word) (ws : list word) :
  List.length ws = List.length l -> Z.of_nat (List.length l) < 2 ^ 32 -> Z.of_nat K < 2 ^ 32 ->
  Z.of_nat rr < 2 ^ 32 -> Forall bid_ok l ->
  call_spec fs_uni "uni_clear" [a; W (List.length l); W K; W rr; st; out]
    (wa a (flat_b l) * wa st [z0; z1] * wa out ws)%sep (uni_post a st out l K rr).
Proof.
  intros Hws Hl HK Hr Hok pick_sp kH t m Hm.
  eapply LeakageSemantics.weaken_call.
  - eapply (uni_clear_linked pick_sp a (W (List.length l)) (W K) (W rr) st out l K rr z0 z1 ws (emp True) kH t m).
    split; [apply (proj2 (sep_emp_True_r _ _)); exact Hm|auto 10].
  - cbv beta. intros k' t' m' rets (Hr' & Ht & _ & c & Hm').
    split; [exact Hr'|]. split; [exact Ht|]. exists c. ecancel_assumption.
Qed.

(** * Le théorème sur le binaire *)
Theorem uni_clear_binary
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr a st out : word) (l : list bid) (K rr : nat) (z0 z1 : word)
  (ws : list word) (R : mem32 -> Prop) :
  (* Mémoire : binaire, pile, les offres à [a], les 2 mots de [st], un mot de [out] par offre et le reste [R], disjoints. *)
  (ptsto_bytes p_funcs binary_uni * mem_available stack_lo stack_hi *
     (wa a (flat_b l) * wa st [z0; z1] * wa out ws) * R)%sep (getMem initial) ->
  (forall i, 0 <= i < Z.of_nat (List.length binary_uni) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  4 * req_stack_uni <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  (* ABI : pc au point d'entrée, ra, sp, a0 = offres, a1 = nombre, a2 = unités, a3 = réserve, a4 = st, a5 = out. *)
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_uni) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  map.get (getRegs initial) 10 = Some a ->
  map.get (getRegs initial) 11 = Some (W (List.length l)) ->
  map.get (getRegs initial) 12 = Some (W K) ->
  map.get (getRegs initial) 13 = Some (W rr) ->
  map.get (getRegs initial) 14 = Some st ->
  map.get (getRegs initial) 15 = Some out ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  getTrace initial <> None ->
  List.length ws = List.length l ->
  Z.of_nat (List.length l) < 2 ^ 32 -> Z.of_nat K < 2 ^ 32 -> Z.of_nat rr < 2 ^ 32 -> Forall bid_ok l ->
  exists (n : nat) (final : RM) (c : word),
    (* [n] pas sans échec, puis retour à l'appelant. *)
    steps n initial = Some final /\
    getPc final = ret_addr /\
    (* Prix et drapeaux de la spécification ; offres, binaire et reste inchangés. *)
    (ptsto_bytes p_funcs binary_uni * mem_available stack_lo stack_hi *
       (wa a (flat_b l) * wa st [c; W (uprice K rr l)] * wa out (List.map W (flags K rr l (List.length l)))) * R)%sep
      (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    (* Le prix écrit équilibre le marché et les gagnants ne dépassent pas l'offre. *)
    clearing K rr l (uprice K rr l) /\ (List.length (winners K rr l) <= K)%nat.
Proof.
  intros Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Ha4 Ha5 Hregs Htr Hws Hl HK Hr Hok.
  assert (Hargs : arg_regs_contain (getRegs initial) [a; W (List.length l); W K; W rr; st; out]).
  { unfold arg_regs_contain. cbn [List.length].
    let x := eval vm_compute in (List.firstn 6 (reg_class.all reg_class.arg))
      in change (List.firstn 6 (reg_class.all reg_class.arg)) with x.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1, Ha2, Ha3, Ha4, Ha5. reflexivity. }
  destruct (run_binary fs_uni instrs_uni finfo_uni req_stack_uni entry_uni "uni_clear"
              valid_uni compile_uni nodup_uni entry_uni_ok eq_refl wf_uni
              ltac:(change (instrencode instrs_uni) with binary_uni; rewrite (proj1 binary_uni_facts); cbv; discriminate)
              initial p_funcs stack_lo stack_hi ret_addr _ _ _ R
              (uni_call a st out l K rr z0 z1 ws Hws Hl HK Hr Hok)
              Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr)
    as (n & final & Hs & Hf & Hm & Hod & Hlog).
  destruct Hm as (m1 & mR & Hsplit & (m2 & mP & Hsplit2 & H2 & (c & HP)) & HR).
  exists n, final, c.
  split; [exact Hs|]. split; [exact Hf|]. split.
  { exists m1, mR. split; [exact Hsplit|]. split; [|exact HR]. exists m2, mP. auto. }
  split; [exact Hod|]. split; [exact Hlog|]. split; [apply uprice_clearing|apply supply].
Qed.

Print Assumptions uni_clear_binary.
