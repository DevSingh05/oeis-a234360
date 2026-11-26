import OeisA234360.C4Chunk00
import OeisA234360.C4Chunk01
import OeisA234360.C4Chunk02
import OeisA234360.C4Chunk03
import OeisA234360.C4Chunk04
import OeisA234360.C4Chunk05
import OeisA234360.C4Chunk06
import OeisA234360.C4Chunk07
import OeisA234360.C4Chunk08
import OeisA234360.C4Chunk09
import OeisA234360.C4Chunk10
import OeisA234360.C4Chunk11
import OeisA234360.C4Chunk12
import OeisA234360.C4Chunk13
import OeisA234360.C4Chunk14
import OeisA234360.C4Chunk15

namespace OeisA234360

/-- Every `0 < k < 3998` passes the check. -/
theorem coverC4 (k : ℕ) (h1 : 0 < k) (h2 : k < 3998) : ∃ q, (fun k q => ok4 3998 k q) k q = true := by
  by_cases h : k < 272
  · exact checkRange_spec checkC4Chunk00 (by omega) (by omega)
  clear h1
  have h1 : 272 ≤ k := by omega
  clear h
  by_cases h : k < 340
  · exact checkRange_spec checkC4Chunk01 (by omega) (by omega)
  clear h1
  have h1 : 340 ≤ k := by omega
  clear h
  by_cases h : k < 440
  · exact checkRange_spec checkC4Chunk02 (by omega) (by omega)
  clear h1
  have h1 : 440 ≤ k := by omega
  clear h
  by_cases h : k < 610
  · exact checkRange_spec checkC4Chunk03 (by omega) (by omega)
  clear h1
  have h1 : 610 ≤ k := by omega
  clear h
  by_cases h : k < 682
  · exact checkRange_spec checkC4Chunk04 (by omega) (by omega)
  clear h1
  have h1 : 682 ≤ k := by omega
  clear h
  by_cases h : k < 802
  · exact checkRange_spec checkC4Chunk05 (by omega) (by omega)
  clear h1
  have h1 : 802 ≤ k := by omega
  clear h
  by_cases h : k < 880
  · exact checkRange_spec checkC4Chunk06 (by omega) (by omega)
  clear h1
  have h1 : 880 ≤ k := by omega
  clear h
  by_cases h : k < 1068
  · exact checkRange_spec checkC4Chunk07 (by omega) (by omega)
  clear h1
  have h1 : 1068 ≤ k := by omega
  clear h
  by_cases h : k < 1240
  · exact checkRange_spec checkC4Chunk08 (by omega) (by omega)
  clear h1
  have h1 : 1240 ≤ k := by omega
  clear h
  by_cases h : k < 1384
  · exact checkRange_spec checkC4Chunk09 (by omega) (by omega)
  clear h1
  have h1 : 1384 ≤ k := by omega
  clear h
  by_cases h : k < 1596
  · exact checkRange_spec checkC4Chunk10 (by omega) (by omega)
  clear h1
  have h1 : 1596 ≤ k := by omega
  clear h
  by_cases h : k < 1720
  · exact checkRange_spec checkC4Chunk11 (by omega) (by omega)
  clear h1
  have h1 : 1720 ≤ k := by omega
  clear h
  by_cases h : k < 1975
  · exact checkRange_spec checkC4Chunk12 (by omega) (by omega)
  clear h1
  have h1 : 1975 ≤ k := by omega
  clear h
  by_cases h : k < 2150
  · exact checkRange_spec checkC4Chunk13 (by omega) (by omega)
  clear h1
  have h1 : 2150 ≤ k := by omega
  clear h
  by_cases h : k < 2470
  · exact checkRange_spec checkC4Chunk14 (by omega) (by omega)
  clear h1
  have h1 : 2470 ≤ k := by omega
  clear h
  exact checkRange_spec checkC4Chunk15 (by omega) (by omega)

end OeisA234360
