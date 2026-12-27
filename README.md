> **This project has moved** to [aizelin-modules/auction](https://github.com/aizelin/aizelin-modules/tree/main/auction). This repository is archived.

<div align="center">

# aizelin-auction

[Français](README.fr.md) · **English**

**A sealed-bid second-price auction, proved in Rocq.**<br/>
One result only, and bidding your true value is the best strategy. Also K identical items at a uniform price.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[How it works](#how-it-works) · [Status](#status) · [Machine code](#machine-code-rv32im) · [Model](#model) · [Building](#building) · [Limits](#limits)

</div>

---

## How it works

<p align="center">
  <img alt="aizelin-auction: sealed bids go to a specification proved unique and truthful; the bedrock2 code is proved to compute it; the RV32IM binary from the proved compiler is proved on the riscv-coq machine model; hardware, loading and calling code are not covered" src="docs/img/how-it-works.en.svg" width="640">
</p>

## Status
`spec/Auction.v`: declarative specification (`valid`), executable `clear` and proofs, axiom-free (`spec/TestAuction.v` checks `Print Assumptions`):
- `clear_valid`, `clear_unique`: `clear` meets the specification, which determines the result.
- `feasible`, `winner_highest`: a single winner, a bid of the list; a maximal bid, the earliest one on ties.
- `no_sale_iff`: no sale exactly when every bid is below the reserve.
- `price_second`: price = max(reserve, highest other bid); at most the winner's bid, at least the reserve.
- `budget`: in case of a sale, reserve ≤ seller revenue ≤ the winner's bid; without a sale, revenue is zero. "Revenue = price" and "losers pay nothing" hold by the definition of payments (`payment`): they are not results about `clear`.
- `truthful`, `truthful_nonneg`: bidding one's true value is a dominant strategy, with never-negative utility.

`spec/TestAuction.v`: scenarios computed with `vm_compute` (ties, reserve, single bid, empty list).

Milestone 2, bedrock2 implementation (RV32IM, axiom-free, details in [docs/implantation.en.md](docs/implantation.en.md)): `auc_clear` (`src/AuctionCode.v`) scans the bids in one pass (`auc_step`, `auc_scan`); `auc_clear_ok` (`proofs/AucStep.v`): the final memory holds the encoding of `clear r l` (flag, winner position, price). 140 instructions (560 bytes); cross-test on 6,000 auctions, RV32IM under qemu-user or system QEMU (`tools/auction-test`) and execution on the RTL of the binary produced by the verified compiler (`tools/auction-rtl`).

Milestone 4, uniform price for K identical items, one unit per bid (`spec/Uniform.v`, axiom-free, `spec/TestUniform.v`): the K highest bids meeting the reserve win (ties: earliest first) and pay the (K+1)-th bid, or the reserve if higher.
- `uprice_clearing`, `clearing_unique`, `uprice_least_equilibrium`: the price is the lowest market-clearing price at or above the reserve (market-clearing prices form an interval in general).
- `supply`, `no_waste`: at most K winners; if a unit is left, every bid meeting the reserve wins.
- `winner_pays`, `loser_below`: a winner pays at most its bid; a loser meeting the reserve did not bid more than the price.
- `earlier_wins`: earliest-first tie-breaking; if a bid wins, every earlier bid at least as high wins too.
- `efficient`: the sum of winning bids is maximal among allocations of at most K units to bids meeting the reserve.
- `utruthful`, `utruthful_nonneg`: for a bidder with a single bid, truthfulness is a dominant strategy.
- `uclear_one`: K = 1 gives back `clear`.
- Counterexample (`u_reduction`): a bidder demanding two units gains by reducing its demand.

bedrock2 implementation of the uniform price (axiom-free): `uni_clear` (`src/UniformCode.v`) counts the rank of each bid by scanning the list (quadratic time); `uni_clear_ok` (`proofs/UniformStep.v`): the final memory holds the price `uprice K r l` and, for each bid, the flag `wins K r l j`. 230 instructions (920 bytes); cross-test on 6,000 auctions, RV32IM under qemu-user (`tools/uniform-test`).

## Machine code (RV32IM)
Composition of the correctness theorem of bedrock2's verified compiler with the proofs above. The binary computed by the compiler, called at its entry point and run by the riscv-coq semantics (`Run.run1 RV32IM`), returns to the caller after finitely many steps without failure; memory other than outputs and stack is unchanged.

| Theorem | Binary | Result in memory |
|---|---|---|
| `auc_clear_binary` (`proofs/AuctionE2E.v`) | 560 bytes, entry at 332, 27-word stack | `st` = encoding of `clear rr l`, which satisfies `valid` |
| `uni_clear_binary` (`proofs/UniformE2E.v`) | 920 bytes, entry at 660, 57-word stack | `st + 4` = `uprice K rr l` (market-clearing price), `out` = one `wins` flag per bid |

Hypotheses: binary, stack, bids, outputs and the rest of memory disjoint; executable code at a multiple of 4; stack of at least the size given, a multiple of 4 bytes; registers per the ABI (arguments in `a0`…, `sp`, return address in `ra`, a multiple of 4); all 31 registers defined; number of bids, reserve, units, bidders and amounts < 2^32. They are satisfiable: `proofs/AuctionWitness.v` and `proofs/UniformWitness.v` build the initial state for every list of at most 2^20 bids and, on one list of three bids, run the binary by computation (`run_to`), without the theorem. Axioms (`Print Assumptions`, inherited from bedrock2): `propositional_extensionality`, `functional_extensionality_dep`.

## Model
Bids `(bidder, amount)` in natural numbers, in arrival order; the winner is designated by its position in the list. Ties: the first maximal bid wins. Reserve met: amount ≥ reserve.

## Building
Specification: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`). bedrock2 code and proofs: `F=<built fiat-crypto> bash scripts/build-impl.sh` (it provides bedrock2, the compiler, riscv-coq and coqutil).

## Limits
Economic limits, stated and proved in `spec/Limits.v` (axiom-free; counterexamples computed by `vm_compute`):
- **Several bids**: at the uniform price, truthfulness is not dominant for a bidder with two bids (`multi_bid_not_truthful`). Two units worth 10 each, against one bid of 8: truthful, it gains 4; lowering its second bid to 0, it gains 10 (`demand_reduction`).
- **False identities**: for a one-unit demand, they never yield more than a single truthful bid, at the uniform price (`false_names_useless`) and at the second price (`false_names_useless_clear`). For several units, they amount to several bids under one name (`names_irrelevant`), so demand reduction remains possible (`false_name_two_units`). The seller can raise the price with a fake bid (`seller_shill`).
- **Collusion**: possible. At the second price, with a side payment between two bidders (`collusion_second_price`); at the uniform price, without side payment, if each demands two units (`collusion_uniform`). With one bid per member and no side payment, if the list keeps its length and the non-members' bids stay unchanged at their positions, no coalition makes all its members strictly better off (`no_strict_collusion`). `no_strict_coalition` (`spec/UniformEco.v`) extends this result to withdrawn, added and moved bids and to false identities of the coalition, if each member wants only one unit; non-members may place several bids, in any order, but these stay the same. The reference situation is the one where each member present in the list places a single, truthful bid. A strict gain for one member without loss for another remains possible (`coalition_weak_gain`).
- **Uniform-price guarantees**: revenue is at least the reserve per unit sold and at most the sum of the winning bids (`urevenue_bounds`); the author of a truthful bid does not prefer the outcome of any other bid (`envy_free`).

Other uniform-price properties (`spec/UniformEco.v`, axiom-free):
- `units_sold`: the number of units sold is the smaller of K and the number of bids meeting the reserve.
- `win_monotone`, `critical_price`: raising a winning bid keeps it winning; a bid wins above a threshold set by the other bids alone, loses below it (on a tie, the earliest bid prevails), and this threshold is the price paid (K > 0).
- `winner_bid_irrelevant`: as long as a bid wins, its amount changes neither the price nor the other winners (at the second price: `clear_raise_winner`). A loser, however, can raise the price (`loser_moves_price`).
- `uprice_mono`, `urevenue_mono`: the price increases with the bids and the reserve and decreases with K; for a fixed K and reserve, raising or adding a bid never lowers revenue (`raise_bids`, `extra_bid`). Revenue is monotone neither in K nor in the reserve (`revenue_not_monotone`).
- `last_winner_price_not_truthful`: at the price of the last winning bid, instead of the first losing one, truthfulness would no longer be dominant.

The theorems of `spec/Limits.v` and `spec/UniformEco.v` are about the specification (`uclear`, `clear`), with unbounded integers. They hold for the outputs of the code through `uni_clear_ok` and `uni_clear_binary` (price `uprice`, flags `wins`), and through `auc_clear_ok` and `auc_clear_binary` for `clear`, under the hypotheses of these theorems and for each auction compared. Two composed statements are proved on the outputs of the uniform-price binary (`proofs/UniformEcoE2E.v`, same axioms as `uni_clear_binary`): raising a winning bid keeps its flag at 1 (`uni_binary_win_monotone`); for a fixed K and reserve, the revenue read from the outputs (price times number of flags at 1) does not decrease when bids are raised or added (`uni_binary_revenue_monotone`). The others have no composed statement.

Other limits: no cryptographic commitment of the sealed bids, the implementations are limited to amounts, reserve, bid and unit counts < 2^32, the binary theorems are stated for the riscv-coq machine (flat memory, no privilege levels or interrupts): neither the RTL, the loading, nor the calling code is covered; the uniform-price binary has not run on the RTL (details in [docs/implantation.en.md](docs/implantation.en.md)). The scripts check library axioms only through the `Print Assumptions` present: `clear_unique`, `feasible`, `no_sale_iff`, `truthful_nonneg` and `rcnt_rank` have none of their own, and a library axiom used by them alone would not be detected.
The proofs were rebuilt from a fresh clone for this version, and the emulator (qemu-user) tests were replayed. The RTL simulation was not: the code, harness and compiled binary it uses are unchanged since the previous version, where it was replayed.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
