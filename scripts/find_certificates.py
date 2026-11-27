#!/usr/bin/env python3
"""Step 1 of 2: find a compositeness certificate for every k of the three counterexamples.

For each k the certificate is a prime factor q of the value (smallest one below the search
bound), or 0, meaning "no small factor: use the base-2 Fermat test".  For odd phi in case C4 it
is the floor square root of k^2 (k+1)^phi.  Output: data/certs_c{1,3,4}.txt, lines "k q bits",
where bits is the size of the value when q = 0 and 0 otherwise.

Trial division runs to 10^6 for every k, then to 10^8 for the survivors, and to 10^9 for the
survivors above 20,000 bits: an explicit factor costs the Lean kernel nothing, a Fermat test on a
66,000-bit number costs it about 20 s and 6 GB.

Nothing here is trusted.  The Lean kernel re-checks every certificate.
"""
import math, os, sys
from multiprocessing import Pool
import numpy as np

CASES = {"c1": 4722, "c3": 7588, "c4": 3998}

def phi(m):
    r, x, p = m, m, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0: x //= p
            r -= r // p
        p += 1
    if x > 1: r -= r // x
    return r

def shape(case, n, k):
    """value = c * (k+1)^e + d ; returns (c, e, d), or None for the odd-phi case of C4"""
    t = phi(n - k)
    if case == "c1": return 1, t, k
    if case == "c3": return k, t, 1
    return None if t % 2 else (k, t // 2, -1)

def bits(case, n, k):
    c, e, d = shape(case, n, k)
    return math.log2(c) + e * math.log2(k + 1)

def powmod_vec(base, e, q):
    """base^e mod q for an array q of moduli below 2^31.5 (products fit in uint64)"""
    b = np.full(q.shape, base, dtype=np.uint64) % q
    r = np.ones(q.shape, dtype=np.uint64)
    for bit in bin(e)[2:]:
        r = r * r % q
        if bit == "1": r = r * b % q
    return r

def primes_between(lo, hi, base):
    sieve = np.ones(hi - lo, dtype=bool)
    for p in base:
        if p * p >= hi: break
        start = max(p * p, (lo + p - 1) // p * p)
        sieve[start - lo::p] = False
    return (np.nonzero(sieve)[0] + lo).astype(np.uint64)

def search(args):
    """items: list of (case, n, k); look for a factor in [lo, hi)"""
    items, lo, hi = args
    base = [int(p) for p in primes_between(2, 40000, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199])]
    found, todo = {}, list(items)
    step = 10**7
    for a in range(lo, hi, step):
        if not todo: break
        q = primes_between(max(a, 2), min(a + step, hi), base)
        rest = []
        for case, n, k in todo:
            c, e, d = shape(case, n, k)
            v = (np.uint64(c) * powmod_vec(k + 1, e, q) + np.uint64(d % 2**63 if d >= 0 else 0)) % q
            hit = np.nonzero(v == (0 if d >= 0 else 1))[0]      # d = -1: need c*x == 1 (mod q)
            if len(hit): found[(case, k)] = int(q[hit[0]])
            else: rest.append((case, n, k))
        todo = rest
    return found

def run(items, lo, hi, nproc=6):
    chunks = [(items[i::nproc * 4], lo, hi) for i in range(nproc * 4)]
    out = {}
    with Pool(nproc) as p:
        for d in p.imap_unordered(search, chunks): out.update(d)
    return out

if __name__ == "__main__":
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data"))
    items = [(c, n, k) for c, n in CASES.items() for k in range(1, n) if shape(c, n, k)]
    cert = {}
    for lo, hi, minbits in ((2, 10**6, 0), (10**6, 10**8, 0), (10**8, 10**9, 20000)):
        todo = [(c, n, k) for c, n, k in items if (c, k) not in cert and bits(c, n, k) > max(minbits, 64)]
        got = run(todo, lo, hi)
        cert.update(got)
        print(f"factors in [{lo}, {hi}): searched {len(todo)}, found {len(got)}", flush=True)
    for c, n in CASES.items():
        with open(f"certs_{c}.txt", "w") as f:
            for k in range(1, n):
                sh = shape(c, n, k)
                if sh is None:
                    f.write(f"{k} {math.isqrt(k * k * (k + 1) ** phi(n - k))} 0\n")
                elif (c, k) in cert: f.write(f"{k} {cert[(c, k)]} 0\n")
                else: f.write(f"{k} 0 {bits(c, n, k):.0f}\n")
        nf = sum(1 for k in range(1, n) if shape(c, n, k) and (c, k) not in cert)
        print(c, n, "Fermat tests left:", nf, flush=True)
