#!/usr/bin/env python3
"""Generate the certificate files and cover theorems for A234360.

For each k the certificate is the smallest prime q < 10^6 dividing the value, or 0 meaning "use
the base-2 Fermat test" (for odd phi in C4: the floor square root).  The Lean kernel re-checks
everything, so nothing written here is trusted: a wrong certificate makes the build fail.

Layout.  Kernel evaluation of a Fermat test on a B-bit number needs about 6.5 (B/65537)^2 GB, so
the checks are sorted into four size classes ("lanes") and the lanes into chains of files in which
each file imports the previous one.  Lake then compiles a chain sequentially:
  lane 0 (factor certificates, Fermat <= 20,000 bits): 3 chains
  lane 1 (Fermat <= 40,000 bits):                      2 chains
  lane 2 (Fermat <= 50,000 bits):                      appended to the first lane-1 chain
  lane 3 (larger):                                     1 chain
A Lean process keeps its high-water memory, so the peak is about 6.5 + 3.8 + 2.4 GB for these
chains plus about 1 GB for each lane-0 chain, on top of the shared Mathlib mapping.  The totient
table is checked first (the certificate files import it), three files at a time.
"""
import math, os
from multiprocessing import Pool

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
    """-> (certificate, bits of the number if a Fermat test is needed else 0)"""
    e = phi(n - k)
    if case == "C1": f = lambda q: (pow(k + 1, e, q) + k) % q; bits = e * math.log2(k + 1)
    elif case == "C3": f = lambda q: (k * pow(k + 1, e, q) + 1) % q; bits = e * math.log2(k + 1)
    else:
        if e % 2: return math.isqrt(k * k * (k + 1) ** e), 0.0
        f = lambda q: (k * pow(k + 1, e // 2, q) - 1) % q; bits = e / 2 * math.log2(k + 1)
    for q in PR:
        if f(q) == 0:
            if bits > 21: return q, 0.0      # the value certainly exceeds q
            break
    return 0, max(bits, 1.0)
def one(a): return cert(*a)

def cls(bits): return 0 if bits <= 20000 else 1 if bits <= 40000 else 2 if bits <= 50000 else 3
def mem(bits): return 6.5 * (bits / 65537) ** 2           # GB
def secs(bits): return 21 * (bits / 65537) ** 2.3 + 0.002
CAP = [0.6, 2.4, 0.0, 0.0]                                 # GB per declaration; lanes 2, 3: one test
NCHAIN = {"L": 3, "M": 2, "H": 1}
LANE = "LMHH"
FILE_SECS = 240

if __name__ == "__main__":
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    out = "OeisA234360"
    chains = {(l, i): [] for l in NCHAIN for i in range(NCHAIN[l])}   # -> list of (secs, text)
    load = {key: 0.0 for key in chains}
    deferred = []            # lane 2: appended to chain M0 after all lane-1 work
    for case, n, g in CASES:
        with Pool(14) as p: res = p.map(one, [(case, n, k) for k in range(1, n)], chunksize=16)
        # cut [1, n) into ranges so that no declaration exceeds its lane's memory cap
        ranges, lo, acc = [], 1, [0.0] * 4
        for k in range(1, n):
            q, bits = res[k - 1]
            if bits:
                c = cls(bits)
                if (acc[c] > 0 and acc[c] + mem(bits) > CAP[c]) or k - lo >= 400:
                    ranges.append((lo, k)); lo, acc = k, [0.0] * 4
                acc[c] += mem(bits)
        ranges.append((lo, n))
        certs = [f"import OeisA234360.PhiSpec\n\n/-! Generated certificates for {case}, n = {n} (scripts/gen_certificates.py).\n"
                 f"`cert`: `0` = base-2 Fermat test, otherwise a divisor"
                 + ("; for odd `φ`, a floor square root" if case == "C4" else "") +
                 ". `sel`: the lane (size class) of each position. -/\n\nnamespace OeisA234360\n"]
        triv = [f"import OeisA234360.{case}Certs\n\n/-! Lanes with nothing to check in a range. -/\n\nset_option Elab.async false\n\nnamespace OeisA234360\n"]
        cover = []
        for r, (lo, hi) in enumerate(ranges):
            m = hi - lo
            qs = [res[k - 1][0] for k in range(lo, hi)]
            bs = [res[k - 1][1] for k in range(lo, hi)]
            sel = [cls(b) if b else 0 for b in bs]
            certs.append(f"def cert{case}_{r} : List ℕ := [{', '.join(map(str, qs))}]\n"
                         f"def sel{case}_{r} : List ℕ := [{', '.join(map(str, sel))}]\n"
                         f"theorem selOK{case}_{r} : selOK {m} sel{case}_{r} = true := by decide +kernel\n")
            for c in range(4):
                t = sum(secs(b) for b, s in zip(bs, sel) if s == c and b) + (0.002 * m if c == 0 else 0)
                txt = (f"theorem lane{case}_{r}_{c} : checkLane ({g}) {lo} {m} sel{case}_{r} cert{case}_{r} {c} = true := by\n"
                       f"  decide +kernel\n")
                if c not in sel: triv.append(txt); continue
                if c == 2: deferred.append((t, case, txt)); continue
                l = LANE[c]
                key = min(((l, i) for i in range(NCHAIN[l])), key=lambda key: load[key])
                chains[key].append((t, case, txt)); load[key] += t
            cover.append((lo, hi, f"exact checkLane_spec lane{case}_{r}_0 lane{case}_{r}_1 lane{case}_{r}_2 lane{case}_{r}_3 selOK{case}_{r} h1 (by omega)"))
        open(f"{out}/{case}Certs.lean", "w").write("\n".join(certs) + "\nend OeisA234360\n")
        open(f"{out}/{case}Triv.lean", "w").write("\n".join(triv) + "\nend OeisA234360\n")
        # cover theorems: one per range, then merged 16 at a time
        body = [f"import OeisA234360.Lanes\nimport OeisA234360.{case}Triv\n\nnamespace OeisA234360\n"]
        level, items = 0, []
        for r, (lo, hi, pf) in enumerate(cover):
            nm = f"cov{case}_0_{r}"
            body.append(f"theorem {nm} (k : ℕ) (h1 : {lo} ≤ k) (h2 : k < {hi}) : ∃ q, ({g}) k q = true := by\n  {pf}\n")
            items.append((lo, hi, nm))
        while len(items) > 1:
            level += 1; nxt = []
            for j in range(0, len(items), 16):
                grp = items[j:j + 16]; lo, hi = grp[0][0], grp[-1][1]
                nm = f"cov{case}_{level}_{j // 16}"
                s = f"theorem {nm} (k : ℕ) (h1 : {lo} ≤ k) (h2 : k < {hi}) : ∃ q, ({g}) k q = true := by\n"
                for a, b, sub in grp[:-1]:
                    s += f"  by_cases h : k < {b}\n  · exact {sub} k (by omega) h\n"
                s += f"  exact {grp[-1][2]} k (by omega) h2\n"
                body.append(s); nxt.append((lo, hi, nm))
            items = nxt
        body.append(f"/-- Every `0 < k < {n}` passes the check. -/\n"
                    f"theorem cover{case} (k : ℕ) (h1 : 0 < k) (h2 : k < {n}) : ∃ q, ({g}) k q = true :=\n"
                    f"  {items[0][2]} k h1 h2\n")
        open(f"{out}/{case}Cover.lean", "w").write("\n".join(body) + "\nend OeisA234360\n")
        nf = [sum(1 for q, b in res if b and cls(b) == c) for c in range(4)]
        print(case, n, "ranges:", len(ranges), "Fermat tests per lane:", nf, flush=True)
    for item in deferred:
        chains[("M", 0)].append(item); load[("M", 0)] += item[0]
    # totient table, checked against the kernel-evaluable `phiK` in pieces of bounded cost
    NT = 7588
    blocks = [[phi(m) if m else 0 for m in range(b, min(b + 128, NT))] for b in range(0, NT, 128)]
    open(f"{out}/PhiTable.lean", "w").write(
        "/-! Euler's totient for `m < 7588`, in blocks of 128 (generated; checked in `PhiChk*.lean`). -/\n\n"
        "namespace OeisA234360\n\n" +
        "".join(f"def phiBlock{j} : List Nat := [" + ", ".join(map(str, b)) + "]\n" for j, b in enumerate(blocks)) +
        "\ndef phiBlocks : List (List Nat) := [" + ", ".join(f"phiBlock{j}" for j in range(len(blocks))) + "]\n\nend OeisA234360\n")
    pieces, lo, cost = [], 0, 0
    for m in range(NT):
        cost += m + 50
        if cost > 60000: pieces.append((lo, m + 1)); lo, cost = m + 1, 0
    if lo < NT: pieces.append((lo, NT))
    NPF = 3
    for old in os.listdir(out):
        if old.startswith("PhiChk"): os.remove(f"{out}/{old}")
    for f in range(NPF):
        body = "import OeisA234360.Basic\n\n/-! `phiT m = phiK m` on pieces of `[0, 7588)` (generated). -/\n\nset_option Elab.async false\n\nnamespace OeisA234360\n\n"
        for j, (a, b) in enumerate(pieces):
            if j % NPF == f:
                body += (f"theorem phiChk_{j} : ((List.range {b - a}).all fun i => phiT ({a} + i) == phiK ({a} + i)) = true := by\n"
                         f"  decide +kernel\n\n")
        open(f"{out}/PhiChk{f}.lean", "w").write(body + "end OeisA234360\n")
    body = ["\n".join(f"import OeisA234360.PhiChk{f}" for f in range(NPF)) + "\n\nnamespace OeisA234360\n"]
    items = []
    for j, (a, b) in enumerate(pieces):
        nm = f"phiEq_0_{j}"
        body.append(f"theorem {nm} (m : ℕ) (h1 : {a} ≤ m) (h2 : m < {b}) : phiT m = phiK m := by\n"
                    f"  have h := List.all_eq_true.1 phiChk_{j} (m - {a}) (List.mem_range.2 (by omega))\n"
                    f"  rw [show {a} + (m - {a}) = m by omega] at h\n  exact beq_iff_eq.1 h\n")
        items.append((a, b, nm))
    level = 0
    while len(items) > 1:
        level += 1; nxt = []
        for j in range(0, len(items), 16):
            grp = items[j:j + 16]; a, b = grp[0][0], grp[-1][1]
            nm = f"phiEq_{level}_{j // 16}"
            t = f"theorem {nm} (m : ℕ) (h1 : {a} ≤ m) (h2 : m < {b}) : phiT m = phiK m := by\n"
            for _, bb, sub in grp[:-1]:
                t += f"  by_cases h : m < {bb}\n  · exact {sub} m (by omega) h\n"
            t += f"  exact {grp[-1][2]} m (by omega) h2\n"
            body.append(t); nxt.append((a, b, nm))
        items = nxt
    body.append("/-- The table is Euler's totient. -/\ntheorem phiT_eq (m : ℕ) (h : m < 7588) : phiT m = m.totient := by\n"
                f"  rw [{items[0][2]} m (Nat.zero_le _) h, phiK_eq]\n")
    open(f"{out}/PhiSpec.lean", "w").write("\n".join(body) + "\nend OeisA234360\n")
    print("phi table pieces:", len(pieces), flush=True)
    # lane chains: files of about FILE_SECS each; each file imports the previous one in its chain
    for old in os.listdir(out):
        if old.startswith("Lane"): os.remove(f"{out}/{old}")
    lasts = []
    for (l, i), items in sorted(chains.items()):
        files, cur, t = [], [], 0.0
        for s, case, txt in items:
            cur.append(txt); t += s
            if t >= FILE_SECS: files.append(cur); cur, t = [], 0.0
        if cur: files.append(cur)
        for j, cur in enumerate(files):
            imp = (f"import OeisA234360.Lane{l}{i}x{j-1:02d}\n" if j else
                   "import OeisA234360.C1Certs\nimport OeisA234360.C3Certs\nimport OeisA234360.C4Certs\n")
            open(f"{out}/Lane{l}{i}x{j:02d}.lean", "w").write(
                imp + f"\n/-! Lane {l}, chain {i}, part {j} (generated). Compiled after the previous part, on purpose. -/\n\n"
                "set_option Elab.async false\n\nnamespace OeisA234360\n\n" + "\n".join(cur) + "\nend OeisA234360\n")
        lasts.append(f"import OeisA234360.Lane{l}{i}x{len(files)-1:02d}")
        print(f"chain {l}{i}: {len(items)} declarations, {len(files)} files, est {load[(l, i)]/60:.1f} min", flush=True)
    open(f"{out}/Lanes.lean", "w").write("\n".join(lasts) + "\n")
