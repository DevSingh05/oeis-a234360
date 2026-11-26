import OeisA234360.C3Chunk00
import OeisA234360.C3Chunk01
import OeisA234360.C3Chunk02
import OeisA234360.C3Chunk03
import OeisA234360.C3Chunk04
import OeisA234360.C3Chunk05
import OeisA234360.C3Chunk06
import OeisA234360.C3Chunk07
import OeisA234360.C3Chunk08
import OeisA234360.C3Chunk09
import OeisA234360.C3Chunk10
import OeisA234360.C3Chunk11
import OeisA234360.C3Chunk12
import OeisA234360.C3Chunk13
import OeisA234360.C3Chunk14
import OeisA234360.C3Chunk15

namespace OeisA234360

/-- Every `0 < k < 7588` passes the check. -/
theorem coverC3 (k : ℕ) (h1 : 0 < k) (h2 : k < 7588) : ∃ q, (fun k q => certOK (f3 7588 k) q) k q = true := by
  by_cases h : k < 360
  · exact checkRange_spec checkC3Chunk00 (by omega) (by omega)
  clear h1
  have h1 : 360 ≤ k := by omega
  clear h
  by_cases h : k < 606
  · exact checkRange_spec checkC3Chunk01 (by omega) (by omega)
  clear h1
  have h1 : 606 ≤ k := by omega
  clear h
  by_cases h : k < 813
  · exact checkRange_spec checkC3Chunk02 (by omega) (by omega)
  clear h1
  have h1 : 813 ≤ k := by omega
  clear h
  by_cases h : k < 1105
  · exact checkRange_spec checkC3Chunk03 (by omega) (by omega)
  clear h1
  have h1 : 1105 ≤ k := by omega
  clear h
  by_cases h : k < 1280
  · exact checkRange_spec checkC3Chunk04 (by omega) (by omega)
  clear h1
  have h1 : 1280 ≤ k := by omega
  clear h
  by_cases h : k < 1482
  · exact checkRange_spec checkC3Chunk05 (by omega) (by omega)
  clear h1
  have h1 : 1482 ≤ k := by omega
  clear h
  by_cases h : k < 1632
  · exact checkRange_spec checkC3Chunk06 (by omega) (by omega)
  clear h1
  have h1 : 1632 ≤ k := by omega
  clear h
  by_cases h : k < 1918
  · exact checkRange_spec checkC3Chunk07 (by omega) (by omega)
  clear h1
  have h1 : 1918 ≤ k := by omega
  clear h
  by_cases h : k < 2206
  · exact checkRange_spec checkC3Chunk08 (by omega) (by omega)
  clear h1
  have h1 : 2206 ≤ k := by omega
  clear h
  by_cases h : k < 2446
  · exact checkRange_spec checkC3Chunk09 (by omega) (by omega)
  clear h1
  have h1 : 2446 ≤ k := by omega
  clear h
  by_cases h : k < 2698
  · exact checkRange_spec checkC3Chunk10 (by omega) (by omega)
  clear h1
  have h1 : 2698 ≤ k := by omega
  clear h
  by_cases h : k < 3066
  · exact checkRange_spec checkC3Chunk11 (by omega) (by omega)
  clear h1
  have h1 : 3066 ≤ k := by omega
  clear h
  by_cases h : k < 3465
  · exact checkRange_spec checkC3Chunk12 (by omega) (by omega)
  clear h1
  have h1 : 3465 ≤ k := by omega
  clear h
  by_cases h : k < 3976
  · exact checkRange_spec checkC3Chunk13 (by omega) (by omega)
  clear h1
  have h1 : 3976 ≤ k := by omega
  clear h
  by_cases h : k < 4668
  · exact checkRange_spec checkC3Chunk14 (by omega) (by omega)
  clear h1
  have h1 : 4668 ≤ k := by omega
  clear h
  exact checkRange_spec checkC3Chunk15 (by omega) (by omega)

end OeisA234360
