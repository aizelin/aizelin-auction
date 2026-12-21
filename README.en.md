# aizelin-auction

[Français](README.md) · **English**

Aizelin project 5: proved sealed-bid second-price (Vickrey) auction, single item, reserve price, in Rocq. License: [Apache-2.0](LICENSE).

## Status
`spec/Auction.v`: declarative specification (`valid`), executable `clear` and proofs, axiom-free (`spec/TestAuction.v` checks `Print Assumptions`):
- `clear_valid`, `clear_unique`: `clear` meets the specification, which determines the result.
- `feasible`, `winner_highest`: a single winner, a bid of the list; a maximal bid, the earliest one on ties.
- `no_sale_iff`: no sale exactly when every bid is below the reserve.
- `price_second`: price = max(reserve, highest other bid); at most the winner's bid, at least the reserve.
- `budget`: seller revenue = price; losers pay nothing; no deficit.
- `truthful`, `truthful_nonneg`: bidding one's true value is a dominant strategy, with never-negative utility.

`spec/TestAuction.v`: scenarios computed with `vm_compute` (ties, reserve, single bid, empty list).

## Model
Bids `(bidder, amount)` in natural numbers, in arrival order; the winner is designated by its position in the list. Ties: the first maximal bid wins. Reserve met: amount ≥ reserve.

## Building
Specification and proofs: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`).

## Limits
Single item, one bid per position (no collusion or false identities), no cryptographic commitment of the sealed bids, no hardware implementation at this milestone.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
