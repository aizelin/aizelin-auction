(** Bout en bout, enchère au second prix : le binaire RV32IM de [auc_step], [auc_scan], [auc_clear] (compilateur prouvé de
    bedrock2), appelé à [auc_clear] et exécuté par la sémantique riscv-coq, revient à l'appelant en écrivant dans [st] le
    résultat de [Auction.clear], unique résultat valide pour la spécification déclarative.  Théorème :
    [auc_clear_binary] ; témoin : AuctionWitness.v. *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Byte coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.MMIO compiler.LowerPipeline compiler.Registers.
Require Import riscv.Spec.Decode riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.RiscvMachine.
From AizelinAuction Require Import Auction AuctionImpl AuctionCode MemAuc AucStep AuctionSize Machine Binary.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).

(** * Le binaire *)
Definition binary_auc : list byte := instrencode instrs_auc.
(** Décalage de [auc_clear] dans le binaire. *)
Definition entry_auc : Z := 332.

Lemma entry_auc_ok : map.get (map.of_list finfo_auc) "auc_clear" = Some entry_auc.
Proof. vm_compute. reflexivity. Qed.
(** 560 octets, 27 mots de pile. *)
Lemma binary_auc_facts : List.length binary_auc = 560%nat /\ req_stack_auc = 27.
Proof. vm_compute. auto. Qed.
Lemma compile_auc : compile compile_ext_call fs_auc = Success (instrs_auc, finfo_auc, req_stack_auc).
Proof. vm_compute. reflexivity. Qed.
Lemma valid_auc : valid_src_funs fs_auc = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nodup_auc : NoDup (map fst fs_auc).
Proof. cbn [fs_auc map fst]. repeat constructor; cbn; intuition discriminate. Qed.
Lemma wf_auc : wf_instrs instrs_auc.
Proof. solve_wf_instrs. Qed.

(** * Niveau source : les trois preuves enchaînées *)
Theorem auc_clear_linked (pick_sp : PickSp) :
  spec_of_auc_clear (mem := mem32) (ext_spec := ext0) (map.of_list fs_auc).
Proof. apply auc_clear_ok; [reflexivity|]. apply auc_scan_ok; [reflexivity|]. apply auc_step_ok; reflexivity. Qed.

Lemma auc_call (a st : word) (l : list bid) (rr : nat) (z0 z1 z2 : word) :
  Z.of_nat (List.length l) < 2 ^ 32 -> Z.of_nat rr < 2 ^ 32 -> Forall bid_ok l ->
  call_spec fs_auc "auc_clear" [a; W (List.length l); W rr; st]
    (wa a (flat_b l) * wa st [z0; z1; z2])%sep (wa a (flat_b l) * wa st (enc_out (clear rr l)))%sep.
Proof.
  intros Hl Hr Hok pick_sp kH t m Hm.
  eapply LeakageSemantics.weaken_call.
  - eapply (auc_clear_linked pick_sp a (W (List.length l)) (W rr) st l rr z0 z1 z2 (emp True) kH t m).
    split; [apply (proj2 (sep_emp_True_r _ _)); exact Hm|auto].
  - cbv beta. intros k' t' m' rets (Hr' & Ht & _ & Hm').
    split; [exact Hr'|]. split; [exact Ht|]. ecancel_assumption.
Qed.

(** * Le théorème sur le binaire *)
Theorem auc_clear_binary
  (initial : RM) (p_funcs stack_lo stack_hi ret_addr a st : word) (l : list bid) (rr : nat) (z0 z1 z2 : word)
  (R : mem32 -> Prop) :
  (* Mémoire : binaire, pile, les offres à [a], les 3 mots de [st] et le reste [R], deux à deux disjoints. *)
  (ptsto_bytes p_funcs binary_auc * mem_available stack_lo stack_hi * (wa a (flat_b l) * wa st [z0; z1; z2]) * R)%sep
    (getMem initial) ->
  (forall i, 0 <= i < Z.of_nat (List.length binary_auc) -> In (Zmod.add p_funcs (bits.of_Z 32 i)) (getXAddrs initial)) ->
  Zmod.unsigned p_funcs mod 4 = 0 ->
  4 * req_stack_auc <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) ->
  Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod 4 = 0 ->
  (* ABI : pc au point d'entrée, ra, sp, a0 = offres, a1 = nombre, a2 = réserve, a3 = st. *)
  getPc initial = Zmod.add p_funcs (bits.of_Z 32 entry_auc) ->
  getNextPc initial = Zmod.add (getPc initial) (bits.of_Z 32 4) ->
  map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
  Zmod.unsigned ret_addr mod 4 = 0 ->
  map.get (getRegs initial) RegisterNames.sp = Some stack_hi ->
  map.get (getRegs initial) 10 = Some a ->
  map.get (getRegs initial) 11 = Some (W (List.length l)) ->
  map.get (getRegs initial) 12 = Some (W rr) ->
  map.get (getRegs initial) 13 = Some st ->
  (forall r, 0 < r < 32 -> exists w, map.get (getRegs initial) r = Some w) ->
  getTrace initial <> None ->
  (* Données : nombre d'offres, réserve, enchérisseurs et montants tiennent sur 32 bits. *)
  Z.of_nat (List.length l) < 2 ^ 32 -> Z.of_nat rr < 2 ^ 32 -> Forall bid_ok l ->
  exists (n : nat) (final : RM),
    (* [n] pas sans échec, puis retour à l'appelant. *)
    steps n initial = Some final /\
    getPc final = ret_addr /\
    (* [st] reçoit le résultat de la spécification ; offres, binaire et reste inchangés. *)
    (ptsto_bytes p_funcs binary_auc * mem_available stack_lo stack_hi *
       (wa a (flat_b l) * wa st (enc_out (clear rr l))) * R)%sep (getMem final) /\
    map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
    getLog final = getLog initial /\
    valid rr l (clear rr l).
Proof.
  intros Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Ha0 Ha1 Ha2 Ha3 Hregs Htr Hl Hr Hok.
  assert (Hargs : arg_regs_contain (getRegs initial) [a; W (List.length l); W rr; st]).
  { unfold arg_regs_contain. cbn [List.length].
    let x := eval vm_compute in (List.firstn 4 (reg_class.all reg_class.arg))
      in change (List.firstn 4 (reg_class.all reg_class.arg)) with x.
    unfold map.getmany_of_list. cbn [List.map]. rewrite Ha0, Ha1, Ha2, Ha3. reflexivity. }
  destruct (run_binary fs_auc instrs_auc finfo_auc req_stack_auc entry_auc "auc_clear"
              valid_auc compile_auc nodup_auc entry_auc_ok eq_refl wf_auc
              ltac:(change (instrencode instrs_auc) with binary_auc; rewrite (proj1 binary_auc_facts); cbv; discriminate)
              initial p_funcs stack_lo stack_hi ret_addr _ _ _ R
              (auc_call a st l rr z0 z1 z2 Hl Hr Hok)
              Hmem HX Hpf Hstk Hstkm Hpc Hnpc Hra Hrm Hsp Hargs Hregs Htr)
    as (n & final & Hs & Hf & Hm & Hod & Hlog).
  exists n, final. repeat (split; [assumption|]). apply clear_valid.
Qed.

Print Assumptions auc_clear_binary.
