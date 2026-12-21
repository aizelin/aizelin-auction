#!/usr/bin/env python3
"""Condensés de contrôle de la spécification (lignes de tools/auction-test/ref.py sur stdin), mêmes que ceux de harness.c."""
import sys
h = 2166136261
def feed(w):
    global h
    h = ((h ^ w) * 16777619) & 0xFFFFFFFF
cps = []
for n, line in enumerate(sys.stdin, 1):
    head, bids, out = [s.strip() for s in line.rstrip("\n").split("|")[:3]]
    cnt, r = head.split()
    feed(int(cnt)); feed(int(r.split("=")[1]))
    for b in bids.split():
        for w in b.split(":"): feed(int(w))
    for w in out.split(): feed(int(w))
    if n % 100 == 0: cps.append(h)
for c in cps: print(f"{c:08x}")
print("00c0ffee")
