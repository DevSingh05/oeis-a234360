"""Primality PROOFS for the witnesses that minimality.py could only test with BPSW.

c3: N = k(k+1)^t + 1, so N-1 is fully factored -> Pocklington (N-1) proof, done here in pure Python.
c1, c4: PARI isprime() (APRCL / ECPP, a proof, not a probable-prime test).
Writes proofs_c{1,3,4}.txt, one line per witness: n k bits method.
"""
import sys
from math import gcd
from multiprocessing import Pool
from sympy import totient, factorint
from minimality import cand, LIM

def pocklington(n, k):
    N = cand(3, n, k)
    for q in set(factorint(k)) | set(factorint(k + 1)):
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
            if pow(a, N - 1, N) != 1: return (n, k, N.bit_length(), "FAIL-composite")
            if gcd(pow(a, (N - 1) // q, N) - 1, N) == 1: break
        else: return (n, k, N.bit_length(), "FAIL-nobase")
    return (n, k, N.bit_length(), "pocklington")

_pari = None
def pari_proof(args):
    global _pari
    which, n, k = args
    if _pari is None:
        import cypari2
        _pari = cypari2.Pari(); _pari.allocatemem(64 * 10**6, 2 * 10**9, silent=True)
    N = cand(which, n, k)
    ok = bool(_pari.isprime(_pari(str(N))))
    return (n, k, N.bit_length(), "pari-isprime" if ok else "FAIL")

if __name__ == "__main__":
    import os
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data"))
    for which in (3, 4, 1):
        todo = []
        for line in open(f"witnesses_c{which}.txt"):
            n, k = map(int, line.split())
            if cand(which, n, k) >= LIM: todo.append((n, k))
        todo.sort(key=lambda nk: cand(which, *nk))
        with Pool(14) as p, open(f"proofs_c{which}.txt", "w") as f:
            it = p.starmap(pocklington, todo, chunksize=4) if which == 3 else \
                 p.imap_unordered(pari_proof, [(which, n, k) for n, k in todo])
            res = []
            for r in it:
                res.append(r); f.write("%d %d %d %s\n" % r); f.flush()
        fails = [r for r in res if r[3].startswith("FAIL")]
        print(f"c{which}: {len(res)} large witnesses, {len(res)-len(fails)} proved prime, fails: {fails[:5]}", flush=True)
