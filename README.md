# Three of the four assertions in Sun's Conjecture 3.28 (OEIS A234360) are false

Zhi-Wei Sun, *Conjectures on representations involving primes*
([arXiv:1211.1588](https://arxiv.org/abs/1211.1588), Conjecture 3.28, dated 2012-12-24; also the
conjecture in [OEIS A234360](https://oeis.org/A234360)) makes four assertions. With φ Euler's
totient function:

| | Assertion | Status |
|---|---|---|
| (i) a | for every n > 1, (k+1)^φ(n−k) + k is prime for some 0 < k < n | **False. It fails at n = 4722, the smallest counterexample.** |
| (i) b | for every n > 5, (k+1)^(φ(n−k)/2) − k is prime for some 0 < k < n | False at n = 1408 (T. Adamczewski, OEIS Open, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941)). Not this repo. |
| (ii) a | for every n > 1, k(k+1)^φ(n−k) + 1 is prime for some 0 < k < n | **False. It fails at n = 7588, the smallest counterexample.** |
| (ii) b | for every n > 3, k(k+1)^(φ(n−k)/2) − 1 is prime for some 0 < k < n | **False. It fails at n = 3998, the smallest counterexample.** |

(The labels follow the OEIS entry; the paper groups the same four assertions differently.)

| Claim | How it is established |
|---|---|
| The three assertions are false | Lean 4 proofs checked by the Lean kernel. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` and nothing else: no `sorry`, no `native_decide`. |
| 4722, 7588 and 3998 are the smallest counterexamples | Computation: every smaller n has a witness k whose value is **proved** prime (not a probable-prime test). Not a Lean proof. |

In [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
the three statements are `OeisA234360.conjecture_1`, `conjecture_3` and `conjecture_4`, tagged
`research open` at commit `9097e2f`. Sun's b-file covers n ≤ 2500, where all four assertions hold.

## Lean proofs

[`OeisA234360/Main.lean`](OeisA234360/Main.lean) proves the negations, with the sequence `a`
imported unchanged from formal-conjectures:

```lean
theorem conjecture_1_false : ¬ ∀ n : ℕ, 1 < n → 0 < a n
theorem conjecture_3_false :
    ¬ ∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)
theorem conjecture_4_false :
    ¬ ∀ n : ℕ, 3 < n → ∃ k, 0 < k ∧ k < n ∧
      ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient
```

```
'OeisA234360.conjecture_1_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA234360.conjecture_3_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'OeisA234360.conjecture_4_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### How the proofs work

Each counterexample needs every value of k shown composite: 4721, 7587 and 3997 numbers, the
largest of about 38,000, 66,000 and 16,000 bits.
[`OeisA234360/Basic.lean`](OeisA234360/Basic.lean) defines a checker and proves it sound:

- `powMod b e m = b ^ e % m`, binary exponentiation by structural recursion, with the running
  value forced to a numeral at each step so that the Lean kernel can evaluate it on numbers of
  this size.
- `certOK N q = true → ¬ N.Prime`. If `q ≠ 0` it must be a nontrivial divisor of `N`. If `q = 0`
  the check is `2 ^ (N − 1) % N ≠ 1`, which is sound by Fermat's little theorem (from Mathlib).
- Euler's totient is read from a table for m < 7588 (`PhiTable.lean`). `PhiSpec.lean` proves the
  table equal to `Nat.totient`, by kernel evaluation of a coprime-counting loop.
- For (ii) b the statement is `(p+1)² = k²(k+1)^φ`. For even φ this forces
  `p = k(k+1)^(φ/2) − 1`. For odd φ (k = n − 2 and n − 1) the right-hand side lies strictly
  between two consecutive squares, which the certificate exhibits.

About 78% of the k have an explicit prime factor below 10⁶ as certificate (`C1Certs.lean`, …).
The other 1026, 1634 and 382 use the Fermat test. Every check is closed by `decide +kernel`.
[`Sanity.lean`](OeisA234360/Sanity.lean) checks that the checker refuses primes, including the
prime witnesses at n = 1408.

Kernel evaluation is memory-hungry: one Fermat test on a 66,000-bit number needs about 6 GB. The
checks are therefore sorted by size into `Lane*.lean` files that import each other in chains, so
that Lake compiles the large ones one after another and only the small ones in parallel.
`scripts/gen_certificates.py` documents the layout.

### Build

    lake exe cache get
    lake build

This took 69 minutes of wall time (3.2 CPU-hours) on an 18-core Apple-silicon laptop with 24 GB
of RAM, and needs about 16 GB free. The last lines of the build are the `#print axioms` output
above.

## The counterexamples are the smallest

For every n below each counterexample (4720, 7586 and 3994 values of n),
[`data/witnesses_c*.txt`](data) lists a k for which the expression is prime, and each of those
primes has a primality proof:

| Method | (i) a | (ii) a | (ii) b |
|---|---|---|---|
| Below 3.3·10²⁴: Miller–Rabin with the first 12 prime bases, which is a proof in that range (Sorenson–Webster) | 4250 | 5605 | 3684 |
| N − 1 fully factored, since N − 1 = k(k+1)^φ: Pocklington's theorem | | 1981 | |
| PARI/GP `isprime` (APRCL or ECPP, a proof), up to 7060 bits | 470 | | 310 |

`scripts/minimality.py` finds the witnesses and `scripts/prove_witnesses.py` proves the large
ones. Together they take a few minutes on a laptop.

## Independent checks of the counterexamples

- `scripts/verify_independent.py`: a separate Python program, with its own totient code, that
  certifies every k for all three n (trial division by modular exponentiation, Fermat base 2).
- The search that found them used different code again, with Fermat base 3.

`scripts/gen_certificates.py` regenerates the chunk files. Nothing it writes is trusted: a wrong
certificate makes the Lean build fail.

## Prior work

On 2026-11-26 I looked for earlier reports of these three counterexamples and found none in:
the OEIS entry and its revision history; Sun's paper (v29, Remark 3.28); formal-conjectures pull
requests and issues; the OEIS Open paper and results repository, which settle (i) b only; GitHub
code search; lefttosolve.com, which lists all three as open; and web search. If an earlier report
exists, please open an issue and I will credit it here.

## Credits

Found on 2026-11-26 by Dev Pratap Singh in a computational screen of the open OEIS conjectures in
formal-conjectures. The search, certificates and Lean proofs were produced with AI assistance
(Claude, Anthropic). MIT license.
