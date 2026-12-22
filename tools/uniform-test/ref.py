# Référence : la spécification (Uniform.uclear) en Python, mêmes enchères pseudo-aléatoires que harness.c.
import sys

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

def uclear(k, r, l):
    """Les k meilleures offres atteignant la réserve (égalité : la plus ancienne) ; prix : max(réserve, (k+1)-ième)."""
    order = sorted(range(len(l)), key=lambda j: (-l[j][1], j))
    win = {j for j in order[:k] if l[j][1] >= r}
    return win, max(r, l[order[k]][1] if k < len(l) else 0)

for ev in range(int(sys.argv[1]) if len(sys.argv) > 1 else 6000):
    n = rnd(13)
    l = [(1 + rnd(100000), amount()) for _ in range(n)]
    k = rnd(14)
    r = 0 if rnd(3) == 0 else amount()
    win, p = uclear(k, r, l)
    out = [int(j in win) for j in range(n)] + [0xDEADBEEF] * (12 - n)
    print(f"{n} k={k} r={r} |" + "".join(f" {b}:{a}" for b, a in l) + f" | {p} |" + "".join(f" {x}" for x in out))
