(** Axiomes des théorèmes de l'enchère. *)
From AizelinAuction Require Import AuctionImpl AucStep UniformImpl UniformStep.
Print Assumptions AuctionImpl.decide_clear.
Print Assumptions AucStep.auc_step_ok.
Print Assumptions AucStep.auc_scan_ok.
Print Assumptions AucStep.auc_clear_ok.
Print Assumptions UniformImpl.cand_uprice.
Print Assumptions UniformImpl.flags_winners.
Print Assumptions UniformStep.uni_count_ok.
Print Assumptions UniformStep.uni_rank_ok.
Print Assumptions UniformStep.uni_one_ok.
Print Assumptions UniformStep.uni_clear_ok.
