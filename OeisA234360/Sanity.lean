import OeisA234360.Basic

/-! Sanity checks: the checker must REFUSE to certify numbers that are prime.
At `n = 1408` each of the three expressions is prime for some `k`, so no certificate can pass. -/

namespace OeisA234360

-- small primes: neither a "divisor" nor the Fermat test can certify them
example : certOK 7 0 = false := by native_decide
example : certOK 7 7 = false := by native_decide
example : certOK 13 1 = false := by native_decide
-- a composite that the Fermat test does catch, and one caught by a divisor
example : certOK 15 0 = true := by native_decide
example : certOK 15 3 = true := by native_decide
-- 341 = 11 * 31 is a base-2 pseudoprime: Fermat alone does NOT certify it (sound, not complete)
example : certOK 341 0 = false := by native_decide
example : certOK 341 11 = true := by native_decide
-- the known prime witnesses at n = 1408 (k = 144, 444, 38) are rejected by the Fermat branch
example : certOK (f1 1408 144) 0 = false := by native_decide
example : certOK (f3 1408 444) 0 = false := by native_decide
example : ok4 1408 38 0 = false := by native_decide

end OeisA234360
