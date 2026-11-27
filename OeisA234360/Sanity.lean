import OeisA234360.Checker

/-! Sanity checks: the checker must REFUSE to certify numbers that are prime.
At `n = 1408` each of the three expressions is prime for some `k`, so no certificate can pass. -/

namespace OeisA234360

-- small primes: neither a "divisor" nor the Fermat test can certify them
example : certOK 7 0 = false := by decide +kernel
example : certOK 7 7 = false := by decide +kernel
example : certOK 13 1 = false := by decide +kernel
-- a composite that the Fermat test does catch, and one caught by a divisor
example : certOK 15 0 = true := by decide +kernel
example : certOK 15 3 = true := by decide +kernel
-- 341 = 11 * 31 is a base-2 pseudoprime: Fermat alone does NOT certify it (sound, not complete)
example : certOK 341 0 = false := by decide +kernel
example : certOK 341 11 = true := by decide +kernel
-- the known prime witnesses at n = 1408 (k = 144, 444, 38) are rejected by the Fermat branch
example : certOK (f1 1408 144) 0 = false := by decide +kernel
example : certOK (f3 1408 444) 0 = false := by decide +kernel
example : ok4 1408 38 0 = false := by decide +kernel

-- the totient table agrees with Mathlib's totient on a few values
example : phiT 1 = 1 ∧ phiT 72 = 24 ∧ phiT 7477 = Nat.totient 7477 := by decide +kernel

end OeisA234360
