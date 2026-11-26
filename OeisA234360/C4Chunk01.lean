import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 272, ..., 339` (`0` = base-2 Fermat test, else a divisor). -/
def certC4Chunk01 : List ℕ := [229589, 17, 3, 113, 11, 3, 40093, 0, 3, 5, 7, 3, 0, 0, 3, 13, 7, 3, 11, 5, 3, 73, 313, 3, 5, 709, 3, 2843, 4603, 3, 7, 257, 0, 0, 5, 5, 230729, 7, 3, 5, 701, 3, 29, 2897, 3, 43, 43, 3, 199, 276251, 3, 7, 311, 3, 5, 8951, 3, 31, 7, 3, 9277, 70843, 3, 43207, 23, 3, 199, 0]

theorem checkC4Chunk01 : checkRange (fun k q => ok4 3998 k q) 272 68 certC4Chunk01 = true := by
  native_decide

end OeisA234360
