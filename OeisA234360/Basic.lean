import FormalConjectures.OEIS.«234360»

/-!
# Verified compositeness checker used for the A234360 counterexamples

* `powMod b e m = b ^ e % m` (binary exponentiation, proved correct).
* `certOK N q = true → ¬ N.Prime`, where `q ≠ 0` is a claimed nontrivial divisor of `N` and
  `q = 0` asks for the Fermat test `2 ^ (N - 1) % N ≠ 1` (sound by Fermat's little theorem).
-/

namespace OeisA234360

/-- Binary modular exponentiation. -/
def powMod (b e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let r := powMod b (e / 2) m
    let s := r * r % m
    if e % 2 = 1 then s * b % m else s
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    unfold powMod
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      have key : b ^ e = b ^ (e / 2) * b ^ (e / 2) * b := by
        conv_lhs => rw [show e = e / 2 + e / 2 + 1 by omega]
        ring
      simp only [ih _ hlt]
      rw [key]
      have h1 : b ^ (e / 2) % m * (b ^ (e / 2) % m) ≡ b ^ (e / 2) * b ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      exact ((Nat.mod_modEq _ _).trans h1).mul_right b
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      have key : b ^ e = b ^ (e / 2) * b ^ (e / 2) := by
        conv_lhs => rw [show e = e / 2 + e / 2 by omega]
        ring
      simp only [ih _ hlt]
      rw [key]
      exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)

/-- Fermat's little theorem for base `2`, in the form used by the checker. -/
theorem two_pow_pred_mod_of_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : 2 ^ (p - 1) % p = 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at h
  have : 2 ^ (p - 1) % p = 1 % p := h
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Certificate check for "`N` is not prime". `q ≠ 0`: `q` is a nontrivial divisor.
`q = 0`: `N > 2` fails the base-2 Fermat test. -/
def certOK (N q : ℕ) : Bool :=
  if q = 0 then decide (2 < N) && (powMod 2 (N - 1) N != 1)
  else decide (1 < q) && decide (q < N) && (N % q == 0)

theorem not_prime_of_certOK {N q : ℕ} (h : certOK N q = true) : ¬ N.Prime := by
  intro hp
  unfold certOK at h
  split_ifs at h with hq
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    exact h.2 (by rw [powMod_eq]; exact two_pow_pred_mod_of_prime hp h.1)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hdvd : q ∣ N := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega

/- ## The three expressions, and range checkers -/

/-- `(k+1)^φ(n-k) + k` -/
def f1 (n k : ℕ) : ℕ := (k + 1) ^ (n - k).totient + k
/-- `k (k+1)^φ(n-k) + 1` -/
def f3 (n k : ℕ) : ℕ := k * (k + 1) ^ (n - k).totient + 1

/-- For `conjecture_4`: either `k^2 (k+1)^φ` is visibly not a square (odd `φ`), or the only
candidate `p = k (k+1)^(φ/2) - 1` is certified composite. -/
def ok4 (n k q : ℕ) : Bool :=
  let t := (n - k).totient
  if t % 2 = 0 then certOK (k * (k + 1) ^ (t / 2) - 1) q
  else
    let X := k ^ 2 * (k + 1) ^ t
    Nat.sqrt X ^ 2 != X

/-- Check `k = lo + i` for `i < m`, with `cert[i]` the certificate for that `k`. -/
def checkRange (g : ℕ → ℕ → Bool) (lo m : ℕ) (cert : List ℕ) : Bool :=
  (List.range m).all fun i => g (lo + i) (cert.getD i 0)

theorem checkRange_spec {g : ℕ → ℕ → Bool} {lo m : ℕ} {cert : List ℕ}
    (h : checkRange g lo m cert = true) {k : ℕ} (h1 : lo ≤ k) (h2 : k < lo + m) :
    ∃ q, g k q = true := by
  unfold checkRange at h
  rw [List.all_eq_true] at h
  have := h (k - lo) (List.mem_range.2 (by omega))
  rw [show lo + (k - lo) = k by omega] at this
  exact ⟨_, this⟩

theorem ok4_spec {n k q : ℕ} (h : ok4 n k q = true) :
    ¬ ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient := by
  rintro ⟨p, hp, he⟩
  unfold ok4 at h
  simp only at h
  generalize (n - k).totient = t at *
  split_ifs at h with ht
  · obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m := ⟨t / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at h
    have he' : (p + 1) ^ 2 = (k * (k + 1) ^ m) ^ 2 := by rw [he]; ring
    have hsq : p + 1 = k * (k + 1) ^ m :=
      Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) he'
    have : k * (k + 1) ^ m - 1 = p := by omega
    exact not_prime_of_certOK h (this ▸ hp)
  · simp only [bne_iff_ne, ne_eq] at h
    apply h
    rw [← he, Nat.sqrt_eq']

end OeisA234360
