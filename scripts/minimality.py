"""Minimality: for every admissible n below each counterexample, exhibit a prime witness k.

Witnesses are searched from k = n-1 downwards (small exponents first), so almost all
are tiny.  A witness below psi_13 = 3317044064679887385961981 is certified by deterministic
Miller-Rabin with the first 13 prime bases (2, ..., 41), which is rigorous in that range:
psi_13 is the smallest strong pseudoprime to those 13 bases (Sorenson-Webster,
arXiv:1509.00864, Theorem 1.1).  Larger ones are reported separately as BPSW-only.
Output: witnesses_c{1,3,4}.txt with lines "n k" and a summary.
"""
import sys
from math import isqrt
from multiprocessing import Pool
from sympy import totient
import gmpy2

BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)  # the first 13 primes

def det_prime(N):
    """Rigorous for N < LIM = psi_13 (Sorenson-Webster, Theorem 1.1: no composite below psi_13
    is a strong probable prime to all of the first 13 prime bases)."""
    if N < 2: return False
    for p in BASES:
        if N % p == 0: return N == p
    d, s = N - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in BASES:
        x = pow(a, d, N)
        if x in (1, N - 1): continue
        for _ in range(s - 1):
            x = x * x % N
            if x == N - 1: break
        else: return False
    return True

def cand(which, n, k):
    t = int(totient(n - k))
    if which == 1: return (k + 1) ** t + k
    if which == 3: return k * (k + 1) ** t + 1
    if t % 2 == 0: return k * (k + 1) ** (t // 2) - 1
    X = k * k * (k + 1) ** t
    r = isqrt(X)
    return r - 1 if r * r == X else None

# Sorenson-Webster, "Strong pseudoprimes to twelve prime bases", arXiv:1509.00864, Theorem 1.1:
#   psi_12 =  318665857834031151167461  (first 12 prime bases, 2..37)
#   psi_13 = 3317044064679887385961981  (first 13 prime bases, 2..41)
# BASES has 13 entries, so the bound that applies is psi_13.
LIM = 3317044064679887385961981
assert len(BASES) == 13

def find(args):
    which, n = args
    for k in range(n - 1, 0, -1):
        N = cand(which, n, k)
        if N is None: continue
        if N < LIM:
            if det_prime(N): return (n, k, N.bit_length(), True)
        elif gmpy2.is_prime(N, 25):
            return (n, k, N.bit_length(), False)
    return (n, 0, 0, False)

if __name__ == "__main__":
    import os
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data"))
    for which, lo, hi in ((1, 2, 4722), (3, 2, 7588), (4, 4, 3998)):
        with Pool(14) as p:
            res = p.map(find, [(which, n) for n in range(lo, hi)], chunksize=16)
        bad = [r[0] for r in res if r[1] == 0]
        unproved = [r for r in res if r[1] and not r[3]]
        with open(f"witnesses_c{which}.txt", "w") as f:
            for n, k, b, ok in res: f.write(f"{n} {k}\n")
        print(f"c{which}: n in [{lo},{hi}) -> {len(res)-len(bad)} have a prime witness, "
              f"{len(bad)} without {bad[:10]}; max witness bits {max(r[2] for r in res)}; "
              f"witnesses beyond deterministic range: {[(r[0],r[1],r[2]) for r in unproved][:20]} ({len(unproved)})", flush=True)
