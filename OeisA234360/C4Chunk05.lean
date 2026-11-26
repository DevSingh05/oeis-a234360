import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 682, ..., 801` (`0` = base-2 Fermat test, else a divisor). -/
def certC4Chunk05 : List ℕ := [3, 53, 839, 3, 5, 7, 3, 19, 7, 281, 69061, 653, 3, 397, 5, 3, 13, 37, 3, 5, 151, 3, 19, 3209, 3, 11, 7, 3, 19, 5, 3, 888773, 19, 3, 17, 23, 3, 11, 0, 3, 7, 7, 3, 7, 5, 29, 353, 7, 3, 73, 43, 3, 608483, 53, 3, 0, 26863, 1277, 0, 5, 3, 7, 113, 3, 5, 5, 3, 23, 7, 3, 941, 1021, 3, 570781, 151, 3, 5881, 47, 13, 5, 281, 3, 7, 0, 3, 17, 13, 3, 0, 5, 3, 0, 29, 3, 79, 13, 3, 172307, 599, 3, 0, 31, 0, 7, 5, 3, 7, 0, 3, 5, 7, 3, 13, 11, 3, 587, 23, 3, 17, 0]

theorem checkC4Chunk05 : checkRange (fun k q => ok4 3998 k q) 682 120 certC4Chunk05 = true := by
  native_decide

end OeisA234360
