import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 716, ..., 827` (`0` = base-2 Fermat test, else a divisor). -/
def certC1Chunk05 : List ℕ := [5, 11, 109, 0, 41, 25943, 59, 7687, 0, 0, 53, 53, 31, 193, 107, 29, 53, 6353, 19, 499, 1151, 89, 7, 401, 59, 0, 769, 37, 354337, 0, 1489, 23, 941, 0, 0, 59, 0, 0, 1931, 13, 3119, 64301, 0, 1913, 223, 11, 59, 17053, 0, 131, 0, 11, 4441, 17, 23, 31, 19, 7, 131, 2549, 11, 6761, 14369, 0, 223, 0, 19, 48571, 293, 1567, 0, 51449, 409, 619159, 0, 5, 7589, 23, 7, 47, 0, 1123, 113, 647, 56393, 19, 359, 251, 79, 0, 9001, 67, 0, 67, 0, 5, 53, 0, 149, 37, 29, 107, 179, 0, 13, 0, 1553, 131, 0, 43, 881, 0]

theorem checkC1Chunk05 : checkRange (fun k q => certOK (f1 4722 k) q) 716 112 certC1Chunk05 = true := by
  native_decide

end OeisA234360
