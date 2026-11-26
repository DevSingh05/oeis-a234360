#!/usr/bin/env python3
"""Generate the certificate chunks and the final theorems for A234360.
For each k: cert = smallest prime q < 10^6 dividing the value (found by modular exponentiation),
or 0 meaning "use the base-2 Fermat test".  The Lean checker re-verifies everything; nothing here
is trusted."""
import os, sys
CH = 16
def phi(m):
    r, x, p = m, m, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0: x //= p
            r -= r // p
        p += 1
    if x > 1: r -= r // x
    return r
LIM = 10**6
sv = bytearray([1]) * LIM; sv[0] = sv[1] = 0
for i in range(2, 1000):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
PR = [i for i in range(2, LIM) if sv[i]]
CASES = [("C1", 4722, "fun k q => certOK (f1 4722 k) q"),
         ("C3", 7588, "fun k q => certOK (f3 7588 k) q"),
         ("C4", 3998, "fun k q => ok4 3998 k q")]
def cert(case, n, k):
    e = phi(n - k)
    import math
    if case == "C1": f = lambda q: (pow(k + 1, e, q) + k) % q; bits = e * math.log2(k + 1)
    elif case == "C3": f = lambda q: (k * pow(k + 1, e, q) + 1) % q; bits = e * math.log2(k + 1)
    else:
        if e % 2: return 0, 0.0
        f = lambda q: (k * pow(k + 1, e // 2, q) - 1) % q; bits = e / 2 * math.log2(k + 1)
    for q in PR:
        if f(q) == 0:
            if bits > 21: return q, 0.0      # value certainly exceeds q
            break
    return 0, bits ** 2.6
from multiprocessing import Pool
def one(a): return cert(*a)
if __name__ == "__main__":
    out = "OeisA234360"
    imports = []
    for case, n, g in CASES:
        with Pool(14) as p: res = p.map(one, [(case, n, k) for k in range(1, n)], chunksize=16)
        total = sum(w for _, w in res); bounds = [1]; acc = 0
        for i, (_, w) in enumerate(res):
            acc += w
            if acc >= total * len(bounds) / CH and len(bounds) < CH: bounds.append(i + 2)
        bounds.append(n)
        comb = []
        for c in range(len(bounds) - 1):
            lo, hi = bounds[c], bounds[c + 1]
            qs = [res[k - 1][0] for k in range(lo, hi)]
            name = f"{case}Chunk{c:02d}"
            with open(f"{out}/{name}.lean", "w") as fh:
                fh.write(f"import OeisA234360.Basic\n\n/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/\n\nnamespace OeisA234360\n\n"
                         f"/-- Certificates for `k = {lo}, ..., {hi-1}` (`0` = base-2 Fermat test, else a divisor). -/\n"
                         f"def cert{name} : List ℕ := [{', '.join(map(str, qs))}]\n\n"
                         f"theorem check{name} : checkRange ({g}) {lo} {hi-lo} cert{name} = true := by\n  native_decide\n\nend OeisA234360\n")
            imports.append(f"import OeisA234360.{name}")
            comb.append((lo, hi, name))
        nf = sum(1 for q, w in res if q == 0)
        print(case, n, "fermat certs:", nf, "chunks:", [(lo, hi) for lo, hi, _ in comb], flush=True)
        with open(f"{out}/{case}Cover.lean", "w") as fh:
            fh.write("\n".join(f"import OeisA234360.{nm}" for _, _, nm in comb))
            fh.write(f"\n\nnamespace OeisA234360\n\n/-- Every `0 < k < {n}` passes the check. -/\n"
                     f"theorem cover{case} (k : ℕ) (h1 : 0 < k) (h2 : k < {n}) : ∃ q, ({g}) k q = true := by\n")
            for lo, hi, nm in comb[:-1]:
                fh.write(f"  by_cases h : k < {hi}\n  · exact checkRange_spec check{nm} (by omega) (by omega)\n")
                fh.write("  clear h1\n  have h1 : %d ≤ k := by omega\n  clear h\n" % hi)
            lo, hi, nm = comb[-1]
            fh.write(f"  exact checkRange_spec check{nm} (by omega) (by omega)\n\nend OeisA234360\n")
