# aizelin-auction

[Français](README.md) · **English**

Aizelin project 5: proved sealed-bid second-price (Vickrey) auction, single item, reserve price, and uniform-price variant for K units, in Rocq. License: [Apache-2.0](LICENSE).

## Status
`spec/Auction.v`: declarative specification (`valid`), executable `clear` and proofs, axiom-free (`spec/TestAuction.v` checks `Print Assumptions`):
- `clear_valid`, `clear_unique`: `clear` meets the specification, which determines the result.
- `feasible`, `winner_highest`: a single winner, a bid of the list; a maximal bid, the earliest one on ties.
- `no_sale_iff`: no sale exactly when every bid is below the reserve.
- `price_second`: price = max(reserve, highest other bid); at most the winner's bid, at least the reserve.
- `budget`: seller revenue = price; losers pay nothing; no deficit.
- `truthful`, `truthful_nonneg`: bidding one's true value is a dominant strategy, with never-negative utility.

`spec/TestAuction.v`: scenarios computed with `vm_compute` (ties, reserve, single bid, empty list).

Milestone 2, bedrock2 implementation (RV32IM, axiom-free, details in [docs/implantation.en.md](docs/implantation.en.md)): `auc_clear` (`src/AuctionCode.v`) scans the bids in one pass (`auc_step`, `auc_scan`); `auc_clear_ok` (`proofs/AucStep.v`): the final memory holds the encoding of `clear r l` (flag, winner position, price). 140 instructions (560 bytes); cross-test on 6,000 auctions, RV32IM under qemu-user or system QEMU (`tools/auction-test`) and execution of the proved binary on the RTL (`tools/auction-rtl`).

Milestone 4, uniform price for K identical items, one unit per bid (`spec/Uniform.v`, axiom-free, `spec/TestUniform.v`): the K highest bids meeting the reserve win (ties: earliest first) and pay the (K+1)-th bid, or the reserve if higher.
- `uprice_clearing`, `clearing_unique`: the price is the unique market-clearing price at or above the reserve.
- `supply`, `no_waste`: at most K winners; if a unit is left, every bid meeting the reserve wins.
- `winner_pays`, `loser_below`: a winner pays at most its bid; a loser meeting the reserve did not bid more than the price.
- `efficient`: the sum of winning bids is maximal among allocations of at most K units to bids meeting the reserve.
- `utruthful`, `utruthful_nonneg`: for a bidder with a single bid, truthfulness is a dominant strategy.
- `uclear_one`: K = 1 gives back `clear`.
- Counterexample (`u_reduction`): a bidder demanding two units gains by reducing its demand.

## Model
Bids `(bidder, amount)` in natural numbers, in arrival order; the winner is designated by its position in the list. Ties: the first maximal bid wins. Reserve met: amount ≥ reserve.

## Building
Specification and proofs: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`).

## Limits
Bids are treated independently (no collusion or false identities; uniform-price truthfulness assumes one bid per bidder), no cryptographic commitment of the sealed bids, the implementation is limited to the single-item auction and to amounts, reserve and bid count < 2^32 (details in [docs/implantation.en.md](docs/implantation.en.md)).

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
