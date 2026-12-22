#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
cd "$root"
python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" bash -c "rocq compile -Q spec AizelinAuction spec/Auction.v && rocq compile -Q spec AizelinAuction spec/TestAuction.v && rocq compile -Q spec AizelinAuction spec/AuctionImpl.v && rocq compile -Q spec AizelinAuction spec/Uniform.v && rocq compile -Q spec AizelinAuction spec/TestUniform.v && rocq compile -Q spec AizelinAuction spec/UniformImpl.v"
