# Référence : la spécification (Auction.clear) en Python, mêmes enchères pseudo-aléatoires que harness.c.
lcg = 12345
def rnd(n):
    global lcg
    lcg = (lcg * 1103515245 + 12345) & 0xFFFFFFFF
    return (lcg >> 16) % n

def amount():
    k = rnd(4)
    if k == 0: return rnd(6)
    if k == 1: return rnd(20)
    if k == 2: return 0xFFFFFFF0 + rnd(16)
    return rnd(1000)

def smax(l):
    return max([a for _, a in l], default=0)

def clear(r, l):
    """Auction.clear : la première offre maximale gagne, elle paie max(réserve, meilleure autre offre)."""
    m = smax(l)
    if m < r:
        return (0, 0, 0)
    k = next((i for i, (_, a) in enumerate(l) if a == m), None)
    if k is None:
        return (0, 0, 0)
    return (1, k, max(r, smax(l[:k] + l[k + 1:])))

import sys
for ev in range(int(sys.argv[1]) if len(sys.argv) > 1 else 6000):
    n = rnd(13)
    l = [(1 + rnd(100000), amount()) for _ in range(n)]
    r = 0 if rnd(3) == 0 else amount()
    f, k, p = clear(r, l)
    print(f"{n} r={r} |" + "".join(f" {b}:{a}" for b, a in l) + f" | {f} {k} {p}")
