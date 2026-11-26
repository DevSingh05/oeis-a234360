import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 1596, ..., 1719` (`0` = base-2 Fermat test, else a divisor). -/
def certC4Chunk11 : List ℕ := [5, 5, 0, 0, 3, 5, 13, 3, 7, 19, 3, 7, 509, 3, 137, 5, 3, 13, 7, 739, 5, 347, 3, 108541, 0, 3, 23, 241, 167, 7, 5, 5, 31, 0, 3, 11, 7, 3, 181, 23, 3, 353, 0, 3, 11, 17, 3, 877, 31, 3, 5, 1093, 3, 0, 359, 251, 193, 7, 3, 59, 0, 3, 937, 11783, 3, 5, 0, 3, 19, 6203, 3, 7, 0, 3, 151, 5, 5, 11, 7, 3, 97, 179, 3, 19, 73, 3, 31, 29, 3, 0, 5, 0, 7, 0, 3, 5, 19, 3, 233, 7, 43, 11, 43, 3, 1583, 5, 3, 37, 13, 3, 5, 0, 3, 7, 315421, 11, 793553, 41759, 3, 19, 7, 3, 17, 0]

theorem checkC4Chunk11 : checkRange (fun k q => ok4 3998 k q) 1596 124 certC4Chunk11 = true := by
  native_decide

end OeisA234360
