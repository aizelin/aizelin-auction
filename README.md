<div align="center">

# aizelin-auction

[Français](README.fr.md) · **English**

**A sealed-bid second-price auction, proved in Rocq.**<br/>
One result only, and bidding your true value is the best strategy. Also K identical items at a uniform price.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[How it works](#how-it-works) · [Status](#status) · [Model](#model) · [Building](#building) · [Limits](#limits)

</div>

---

## How it works

<p align="center">
  <img alt="aizelin-auction: sealed bids go to a specification proved unique and truthful; the bedrock2 code is proved to compute it; the binary is not covered by the theorems" src="docs/img/how-it-works.en.svg" width="640">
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
- `efficient`: the sum of winning bids is maximal among allocations of at most K units to bids meeting the reserve.
- `utruthful`, `utruthful_nonneg`: for a bidder with a single bid, truthfulness is a dominant strategy.
- `uclear_one`: K = 1 gives back `clear`.
- Counterexample (`u_reduction`): a bidder demanding two units gains by reducing its demand.

bedrock2 implementation of the uniform price (axiom-free): `uni_clear` (`src/UniformCode.v`) counts the rank of each bid by scanning the list (quadratic time); `uni_clear_ok` (`proofs/UniformStep.v`): the final memory holds the price `uprice K r l` and, for each bid, the flag `wins K r l j`. 230 instructions (920 bytes); cross-test on 6,000 auctions, RV32IM under qemu-user (`tools/uniform-test`).

## Model
Bids `(bidder, amount)` in natural numbers, in arrival order; the winner is designated by its position in the list. Ties: the first maximal bid wins. Reserve met: amount ≥ reserve.

## Building
Specification: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`). bedrock2 code and proofs: `F=<built fiat-crypto> bash scripts/build-impl.sh` (it provides bedrock2, the compiler, riscv-coq and coqutil).

## Limits
Bids are treated independently (no collusion or false identities; uniform-price truthfulness assumes one bid per bidder), no cryptographic commitment of the sealed bids, the implementations are limited to amounts, reserve, bid and unit counts < 2^32, the compiler correctness theorem is not instantiated on these functions (the theorems do not cover the binary), the uniform-price binary has not run on the RTL (details in [docs/implantation.en.md](docs/implantation.en.md)).
The proofs were rebuilt from a fresh clone for this release, and the emulator (qemu-user) and RTL simulation tests were replayed.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
