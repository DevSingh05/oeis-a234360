import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 998, ..., 1101` (`0` = base-2 Fermat test, else a divisor). -/
def certC1Chunk07 : List ℕ := [461, 251, 23, 487, 3061, 0, 23, 1871, 73, 572027, 137, 11, 0, 331, 467, 53503, 1663, 109, 83, 0, 197, 19, 99289, 17, 1723, 13627, 7753, 0, 37, 241169, 1117, 23, 0, 5, 0, 0, 0, 103, 76819, 25771, 0, 0, 11, 79, 11, 0, 181, 257, 0, 2381, 32993, 23, 29, 5, 11, 1429, 0, 199, 51713, 19, 0, 0, 0, 30517, 10501, 1229, 1381, 991, 223, 239, 3011, 0, 0, 31, 131, 0, 1103, 23, 5, 31, 197, 307, 11, 0, 563, 43, 167, 3203, 29, 0, 199, 61, 163, 5, 107, 167, 0, 599, 0, 0, 8263, 0, 1193, 0]

theorem checkC1Chunk07 : checkRange (fun k q => certOK (f1 4722 k) q) 998 104 certC1Chunk07 = true := by
  native_decide

end OeisA234360
