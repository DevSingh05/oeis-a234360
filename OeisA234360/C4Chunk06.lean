import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 802, ..., 879` (`0` = base-2 Fermat test, else a divisor). -/
def certC4Chunk06 : List ℕ := [3, 20483, 643, 3, 5, 17, 3, 109, 43, 0, 197, 7, 3, 11, 5, 3, 61, 113, 3, 5, 31, 3, 83, 17191, 3, 7, 107, 3, 997, 11, 11, 13, 7, 0, 5, 19, 3, 0, 23, 3, 0, 421, 3, 211, 5, 3, 7, 859, 3, 5, 23, 3, 13, 7, 0, 0, 461, 3, 0, 5, 3, 0, 11, 3, 5, 227, 3, 7, 149, 3, 7, 43, 3, 0, 7, 3, 5197, 0]

theorem checkC4Chunk06 : checkRange (fun k q => ok4 3998 k q) 802 78 certC4Chunk06 = true := by
  native_decide

end OeisA234360
