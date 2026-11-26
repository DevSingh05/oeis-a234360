# Three more assertions of Sun's A234360 conjecture are false

[OEIS A234360](https://oeis.org/A234360) (Zhi-Wei Sun, December 2013) makes four assertions, with
φ Euler's totient function:

| | Assertion | Status |
|---|---|---|
| (i) a | for every n > 1, (k+1)^φ(n−k) + k is prime for some 0 < k < n | **false at n = 4722** (this repo) |
| (i) b | for every n > 5, (k+1)^(φ(n−k)/2) − k is prime for some 0 < k < n | false at n = 1408 (T. Adamczewski, OEIS Open, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941)) |
| (ii) a | for every n > 1, k(k+1)^φ(n−k) + 1 is prime for some 0 < k < n | **false at n = 7588** (this repo) |
| (ii) b | for every n > 3, k(k+1)^(φ(n−k)/2) − 1 is prime for some 0 < k < n | **false at n = 3998** (this repo) |

At n = 1408 the three assertions disproved here still hold (prime witnesses k = 144, 444, 38), so
these are separate results from (i) b.

In [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
these are `OeisA234360.conjecture_1`, `conjecture_3`, `conjecture_4`, tagged `research open` at
commit `9097e2f`.

## Lean proofs

[`OeisA234360/Main.lean`](OeisA234360/Main.lean) proves the negations of the three statements,
with `a` imported unchanged from formal-conjectures:

```lean
theorem conjecture_1_false : ¬ ∀ n : ℕ, 1 < n → 0 < a n
theorem conjecture_3_false :
    ¬ ∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)
theorem conjecture_4_false :
    ¬ ∀ n : ℕ, 3 < n → ∃ k, 0 < k ∧ k < n ∧
      ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient
```

### How

[`OeisA234360/Basic.lean`](OeisA234360/Basic.lean) defines a compositeness checker and proves it
sound:

- `powMod b e m = b ^ e % m` (binary exponentiation, by strong induction);
- `certOK N q = true → ¬ N.Prime`, where `q ≠ 0` must be a nontrivial divisor of `N`, and
  `q = 0` requires `2 ^ (N − 1) % N ≠ 1` (sound by Fermat's little theorem, from Mathlib);
- for (ii) b, `(p+1)² = k²(k+1)^φ` forces `p = k(k+1)^(φ/2) − 1` when φ is even, and is
  impossible when the right-hand side is not a perfect square (φ odd).

Every k then needs a certificate: 4721, 7587 and 3997 of them. They are split over 16 files per
statement (`C1Chunk00.lean`, …), each checked by one `native_decide` evaluation. About 78% of the
k have an explicit prime factor below 10⁶; the rest (1026, 1634 and 384) use the Fermat test on
numbers of up to about 90,000 bits. [`Sanity.lean`](OeisA234360/Sanity.lean) checks that the
checker rejects primes, including the prime witnesses at n = 1408.

### Trust base

`#print axioms` reports `propext`, `Classical.choice`, `Quot.sound`, plus one `native_decide`
axiom per certificate chunk. So these proofs trust the Lean compiler and GMP arithmetic in
addition to the kernel. There is no `sorry`. A kernel-only proof would need about 3000 modular
exponentiations with 90,000-bit moduli inside the kernel and has not been attempted.

### Build

    lake exe cache get
    lake build        # about 10 minutes on 16 cores (about 80 CPU-minutes)

## Independent checks

- `scripts/verify_independent.py`: a separate Python program (own totient code, trial division by
  modular exponentiation, Fermat base 2) certifies every k for all three n.
- The original search used different code again, with Fermat base 3.

`scripts/gen_certificates.py` regenerates the chunk files. Nothing it writes is trusted: a wrong
certificate makes the Lean build fail.

## Caveats

- The n given are counterexamples, not proven to be the least ones. Smaller n have
  probable-prime witnesses only.
- I searched the OEIS entry, formal-conjectures, the OEIS Open results and the web for earlier
  reports of these three counterexamples and found none. That is not a proof of priority.

Found on 2026-11-26 in a computational screen of the open OEIS conjectures in formal-conjectures.
The search, certificates and Lean proofs were produced with AI assistance (Claude).
