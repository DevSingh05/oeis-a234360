import OeisA234360.C1Chunk00
import OeisA234360.C1Chunk01
import OeisA234360.C1Chunk02
import OeisA234360.C1Chunk03
import OeisA234360.C1Chunk04
import OeisA234360.C1Chunk05
import OeisA234360.C1Chunk06
import OeisA234360.C1Chunk07
import OeisA234360.C1Chunk08
import OeisA234360.C1Chunk09
import OeisA234360.C1Chunk10
import OeisA234360.C1Chunk11
import OeisA234360.C1Chunk12
import OeisA234360.C1Chunk13
import OeisA234360.C1Chunk14
import OeisA234360.C1Chunk15

namespace OeisA234360

/-- Every `0 < k < 4722` passes the check. -/
theorem coverC1 (k : ℕ) (h1 : 0 < k) (h2 : k < 4722) : ∃ q, (fun k q => certOK (f1 4722 k) q) k q = true := by
  by_cases h : k < 228
  · exact checkRange_spec checkC1Chunk00 (by omega) (by omega)
  clear h1
  have h1 : 228 ≤ k := by omega
  clear h
  by_cases h : k < 346
  · exact checkRange_spec checkC1Chunk01 (by omega) (by omega)
  clear h1
  have h1 : 346 ≤ k := by omega
  clear h
  by_cases h : k < 486
  · exact checkRange_spec checkC1Chunk02 (by omega) (by omega)
  clear h1
  have h1 : 486 ≤ k := by omega
  clear h
  by_cases h : k < 600
  · exact checkRange_spec checkC1Chunk03 (by omega) (by omega)
  clear h1
  have h1 : 600 ≤ k := by omega
  clear h
  by_cases h : k < 716
  · exact checkRange_spec checkC1Chunk04 (by omega) (by omega)
  clear h1
  have h1 : 716 ≤ k := by omega
  clear h
  by_cases h : k < 828
  · exact checkRange_spec checkC1Chunk05 (by omega) (by omega)
  clear h1
  have h1 : 828 ≤ k := by omega
  clear h
  by_cases h : k < 998
  · exact checkRange_spec checkC1Chunk06 (by omega) (by omega)
  clear h1
  have h1 : 998 ≤ k := by omega
  clear h
  by_cases h : k < 1102
  · exact checkRange_spec checkC1Chunk07 (by omega) (by omega)
  clear h1
  have h1 : 1102 ≤ k := by omega
  clear h
  by_cases h : k < 1246
  · exact checkRange_spec checkC1Chunk08 (by omega) (by omega)
  clear h1
  have h1 : 1246 ≤ k := by omega
  clear h
  by_cases h : k < 1419
  · exact checkRange_spec checkC1Chunk09 (by omega) (by omega)
  clear h1
  have h1 : 1419 ≤ k := by omega
  clear h
  by_cases h : k < 1644
  · exact checkRange_spec checkC1Chunk10 (by omega) (by omega)
  clear h1
  have h1 : 1644 ≤ k := by omega
  clear h
  by_cases h : k < 1808
  · exact checkRange_spec checkC1Chunk11 (by omega) (by omega)
  clear h1
  have h1 : 1808 ≤ k := by omega
  clear h
  by_cases h : k < 2105
  · exact checkRange_spec checkC1Chunk12 (by omega) (by omega)
  clear h1
  have h1 : 2105 ≤ k := by omega
  clear h
  by_cases h : k < 2368
  · exact checkRange_spec checkC1Chunk13 (by omega) (by omega)
  clear h1
  have h1 : 2368 ≤ k := by omega
  clear h
  by_cases h : k < 2789
  · exact checkRange_spec checkC1Chunk14 (by omega) (by omega)
  clear h1
  have h1 : 2789 ≤ k := by omega
  clear h
  exact checkRange_spec checkC1Chunk15 (by omega) (by omega)

end OeisA234360
