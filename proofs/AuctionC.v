(** Sortie C du code bedrock2 (back-end ToCString) pour le test croisé sous QEMU RV32IM. *)
Require Import bedrock2.ToCString bedrock2.Syntax coqutil.Macros.WithBaseName.
Require Import Coq.Strings.String Coq.Lists.List.
From AizelinAuction Require Import AuctionCode.
Import ListNotations.
Local Open Scope string_scope.
Definition prog : list (string * Syntax.func) :=
  [("auc_step", auc_step); ("auc_scan", auc_scan); ("auc_clear", auc_clear)].
Redirect "auction_c_out" Compute (ToCString.c_module prog).
