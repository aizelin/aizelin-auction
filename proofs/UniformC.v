(** Sortie C du code bedrock2 (back-end ToCString) pour le test croisé sous QEMU RV32IM. *)
Require Import bedrock2.ToCString bedrock2.Syntax coqutil.Macros.WithBaseName.
Require Import Coq.Strings.String Coq.Lists.List.
From AizelinAuction Require Import UniformCode.
Import ListNotations.
Local Open Scope string_scope.
Definition prog : list (string * Syntax.func) :=
  [("uni_count", uni_count); ("uni_rank", uni_rank); ("uni_one", uni_one); ("uni_clear", uni_clear)].
Redirect "uniform_c_out" Compute (ToCString.c_module prog).
