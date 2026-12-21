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

Milestone 2, bedrock2 implementation (RV32IM, axiom-free, details in [docs/implantation.en.md](docs/implantation.en.md)): `auc_clear` (`src/AuctionCode.v`) scans the bids in one pass (`auc_step`, `auc_scan`); `auc_clear_ok` (`proofs/AucStep.v`): the final memory holds the encoding of `clear r l` (flag, winner position, price). 140 instructions (560 bytes); cross-test on 6,000 auctions, RV32IM under qemu-user or system QEMU (`tools/auction-test`) and execution of the proved binary on the RTL (`tools/auction-rtl`).

## Model
Bids `(bidder, amount)` in natural numbers, in arrival order; the winner is designated by its position in the list. Ties: the first maximal bid wins. Reserve met: amount ≥ reserve.

## Building
Specification and proofs: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`).

## Limits
Single item, one bid per position (no collusion or false identities), no cryptographic commitment of the sealed bids, the implementation is limited to amounts, reserve and bid count < 2^32 (details in [docs/implantation.en.md](docs/implantation.en.md)).

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
