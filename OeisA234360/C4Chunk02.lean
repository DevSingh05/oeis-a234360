import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 340, ..., 439` (`0` = base-2 Fermat test, else a divisor). -/
def certC4Chunk02 : List ℕ := [3, 5, 53, 3, 7, 43, 3, 7, 167, 3, 0, 5, 971, 17, 7, 11, 0, 89, 3, 223, 163, 3, 137, 83, 3, 7, 5, 0, 29, 701, 3, 5, 7, 3, 23, 59, 191, 31, 13, 3, 31, 5, 3, 359, 850177, 3, 5, 0, 3, 97, 0, 11, 17, 7, 3, 907, 5, 3, 1879, 0, 3, 5, 239, 3, 19, 141319, 3, 7, 2593, 3, 307, 5, 3, 61, 7, 173, 79, 2903, 3, 13, 0, 3, 7, 15131, 11, 937, 5, 5, 7, 1409, 3, 5, 11, 3, 709, 7, 3, 277, 23, 0]

theorem checkC4Chunk02 : checkRange (fun k q => ok4 3998 k q) 340 100 certC4Chunk02 = true := by
  native_decide

end OeisA234360
