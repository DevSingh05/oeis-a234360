import OeisA234360.Basic

/-! Generated certificate chunk for A234360 (see scripts/gen_a234360.py). -/

namespace OeisA234360

/-- Certificates for `k = 610, ..., 681` (`0` = base-2 Fermat test, else a divisor). -/
def certC4Chunk04 : List ℕ := [3, 5, 0, 3, 23, 0, 3, 7, 0, 3, 7, 17, 3, 307, 7, 3, 5, 5, 3, 163, 17, 3, 47, 0, 3, 47, 5, 3, 7, 263, 3, 5, 412807, 3, 523, 7, 3, 19, 271, 3, 11, 379, 3, 3919, 0, 13, 5, 72341, 3, 7, 41, 3, 349, 137, 61, 73, 5, 5, 119611, 140663, 3, 5, 43, 3, 59, 109, 3, 13, 0, 0, 7, 0]

theorem checkC4Chunk04 : checkRange (fun k q => ok4 3998 k q) 610 72 certC4Chunk04 = true := by
  native_decide

end OeisA234360
