#!/usr/bin/env python3
"""Certificates for n = 1408 in A234360 conjecture (i) b: for 0 < k < 1408 with phi(1408-k) even,
N = (k+1)^(phi/2) - k is not prime.  Output certs.txt, lines "k q": q = smallest prime factor
below BOUND, 0 = base-2 Fermat test, for odd phi q = isqrt(k+1); "k 1" when N < 2 (no cert needed).
Usage: find_certs.py [BOUND]"""
import sys, math, os
import numpy as np, gmpy2
N0 = 1408
BOUND = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7

def phi(m):
    r, x, p = m, m, 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0: x //= p
            r -= r // p
        p += 1
    if x > 1: r -= r // x
    return r

def powmod_vec(base, e, q):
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

small = [p for p in range(2, 20000) if all(p % d for d in range(2, int(p**.5) + 1))]
cert, todo = {}, []
for k in range(1, N0):
    t = phi(N0 - k)
    if t % 2:
        q = math.isqrt(k + 1); assert q * q < k + 1 < (q + 1) ** 2; cert[k] = q; continue
    N = (k + 1) ** (t // 2) - k
    if N < 2: cert[k] = 1; continue
    assert not gmpy2.is_prime(N), k
    if N < 10**6:
        cert[k] = next(p for p in small if N % p == 0); continue
    todo.append((k, t // 2))
step = 10**7
for a in range(2, BOUND, step):
    if not todo: break
    q = primes_between(a, min(a + step, BOUND), small)
    rest = []
    for k, e in todo:
        v = powmod_vec(k + 1, e, q)
        hit = np.nonzero(v == np.uint64(k) % q)[0]
        if len(hit): cert[k] = int(q[hit[0]])
        else: rest.append((k, e))
    todo = rest
    print(a, len(todo), flush=True)
for k, e in todo:
    N = (k + 1) ** e - k
    assert pow(2, N - 1, N) != 1, k
    cert[k] = 0
# verify all
nf = 0
for k in range(1, N0):
    t = phi(N0 - k); q = cert[k]
    if t % 2: continue
    N = (k + 1) ** (t // 2) - k
    if N < 2: continue
    if q == 0: nf += 1
    else: assert 1 < q < N and N % q == 0, k
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs.txt"), "w") as f:
    for k in range(1, N0): f.write(f"{k} {cert[k]}\n")
print("fermat:", nf, "max bits:", max(((k + 1) ** (phi(N0 - k) // 2)).bit_length() for k, _ in todo))
