import OeisA234360.PhiChk0
import OeisA234360.PhiChk1
import OeisA234360.PhiChk2

namespace OeisA234360

theorem phiEq_0_0 (m : ℕ) (h1 : 0 ≤ m) (h2 : m < 301) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_0 (m - 0) (List.mem_range.2 (by omega))
  rw [show 0 + (m - 0) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_1 (m : ℕ) (h1 : 301 ≤ m) (h2 : m < 444) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_1 (m - 301) (List.mem_range.2 (by omega))
  rw [show 301 + (m - 301) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_2 (m : ℕ) (h1 : 444 ≤ m) (h2 : m < 554) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_2 (m - 444) (List.mem_range.2 (by omega))
  rw [show 444 + (m - 444) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_3 (m : ℕ) (h1 : 554 ≤ m) (h2 : m < 647) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_3 (m - 554) (List.mem_range.2 (by omega))
  rw [show 554 + (m - 554) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_4 (m : ℕ) (h1 : 647 ≤ m) (h2 : m < 729) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_4 (m - 647) (List.mem_range.2 (by omega))
  rw [show 647 + (m - 647) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_5 (m : ℕ) (h1 : 729 ≤ m) (h2 : m < 803) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_5 (m - 729) (List.mem_range.2 (by omega))
  rw [show 729 + (m - 729) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_6 (m : ℕ) (h1 : 803 ≤ m) (h2 : m < 871) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_6 (m - 803) (List.mem_range.2 (by omega))
  rw [show 803 + (m - 803) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_7 (m : ℕ) (h1 : 871 ≤ m) (h2 : m < 935) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_7 (m - 871) (List.mem_range.2 (by omega))
  rw [show 871 + (m - 871) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_8 (m : ℕ) (h1 : 935 ≤ m) (h2 : m < 995) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_8 (m - 935) (List.mem_range.2 (by omega))
  rw [show 935 + (m - 935) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_9 (m : ℕ) (h1 : 995 ≤ m) (h2 : m < 1051) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_9 (m - 995) (List.mem_range.2 (by omega))
  rw [show 995 + (m - 995) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_10 (m : ℕ) (h1 : 1051 ≤ m) (h2 : m < 1105) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_10 (m - 1051) (List.mem_range.2 (by omega))
  rw [show 1051 + (m - 1051) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_11 (m : ℕ) (h1 : 1105 ≤ m) (h2 : m < 1156) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_11 (m - 1105) (List.mem_range.2 (by omega))
  rw [show 1105 + (m - 1105) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_12 (m : ℕ) (h1 : 1156 ≤ m) (h2 : m < 1205) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_12 (m - 1156) (List.mem_range.2 (by omega))
  rw [show 1156 + (m - 1156) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_13 (m : ℕ) (h1 : 1205 ≤ m) (h2 : m < 1252) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_13 (m - 1205) (List.mem_range.2 (by omega))
  rw [show 1205 + (m - 1205) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_14 (m : ℕ) (h1 : 1252 ≤ m) (h2 : m < 1298) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_14 (m - 1252) (List.mem_range.2 (by omega))
  rw [show 1252 + (m - 1252) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_15 (m : ℕ) (h1 : 1298 ≤ m) (h2 : m < 1342) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_15 (m - 1298) (List.mem_range.2 (by omega))
  rw [show 1298 + (m - 1298) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_16 (m : ℕ) (h1 : 1342 ≤ m) (h2 : m < 1385) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_16 (m - 1342) (List.mem_range.2 (by omega))
  rw [show 1342 + (m - 1342) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_17 (m : ℕ) (h1 : 1385 ≤ m) (h2 : m < 1427) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_17 (m - 1385) (List.mem_range.2 (by omega))
  rw [show 1385 + (m - 1385) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_18 (m : ℕ) (h1 : 1427 ≤ m) (h2 : m < 1468) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_18 (m - 1427) (List.mem_range.2 (by omega))
  rw [show 1427 + (m - 1427) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_19 (m : ℕ) (h1 : 1468 ≤ m) (h2 : m < 1508) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_19 (m - 1468) (List.mem_range.2 (by omega))
  rw [show 1468 + (m - 1468) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_20 (m : ℕ) (h1 : 1508 ≤ m) (h2 : m < 1547) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_20 (m - 1508) (List.mem_range.2 (by omega))
  rw [show 1508 + (m - 1508) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_21 (m : ℕ) (h1 : 1547 ≤ m) (h2 : m < 1585) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_21 (m - 1547) (List.mem_range.2 (by omega))
  rw [show 1547 + (m - 1547) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_22 (m : ℕ) (h1 : 1585 ≤ m) (h2 : m < 1622) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_22 (m - 1585) (List.mem_range.2 (by omega))
  rw [show 1585 + (m - 1585) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_23 (m : ℕ) (h1 : 1622 ≤ m) (h2 : m < 1658) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_23 (m - 1622) (List.mem_range.2 (by omega))
  rw [show 1622 + (m - 1622) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_24 (m : ℕ) (h1 : 1658 ≤ m) (h2 : m < 1693) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_24 (m - 1658) (List.mem_range.2 (by omega))
  rw [show 1658 + (m - 1658) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_25 (m : ℕ) (h1 : 1693 ≤ m) (h2 : m < 1728) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_25 (m - 1693) (List.mem_range.2 (by omega))
  rw [show 1693 + (m - 1693) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_26 (m : ℕ) (h1 : 1728 ≤ m) (h2 : m < 1762) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_26 (m - 1728) (List.mem_range.2 (by omega))
  rw [show 1728 + (m - 1728) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_27 (m : ℕ) (h1 : 1762 ≤ m) (h2 : m < 1795) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_27 (m - 1762) (List.mem_range.2 (by omega))
  rw [show 1762 + (m - 1762) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_28 (m : ℕ) (h1 : 1795 ≤ m) (h2 : m < 1828) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_28 (m - 1795) (List.mem_range.2 (by omega))
  rw [show 1795 + (m - 1795) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_29 (m : ℕ) (h1 : 1828 ≤ m) (h2 : m < 1860) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_29 (m - 1828) (List.mem_range.2 (by omega))
  rw [show 1828 + (m - 1828) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_30 (m : ℕ) (h1 : 1860 ≤ m) (h2 : m < 1892) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_30 (m - 1860) (List.mem_range.2 (by omega))
  rw [show 1860 + (m - 1860) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_31 (m : ℕ) (h1 : 1892 ≤ m) (h2 : m < 1923) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_31 (m - 1892) (List.mem_range.2 (by omega))
  rw [show 1892 + (m - 1892) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_32 (m : ℕ) (h1 : 1923 ≤ m) (h2 : m < 1954) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_32 (m - 1923) (List.mem_range.2 (by omega))
  rw [show 1923 + (m - 1923) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_33 (m : ℕ) (h1 : 1954 ≤ m) (h2 : m < 1984) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_33 (m - 1954) (List.mem_range.2 (by omega))
  rw [show 1954 + (m - 1954) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_34 (m : ℕ) (h1 : 1984 ≤ m) (h2 : m < 2014) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_34 (m - 1984) (List.mem_range.2 (by omega))
  rw [show 1984 + (m - 1984) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_35 (m : ℕ) (h1 : 2014 ≤ m) (h2 : m < 2043) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_35 (m - 2014) (List.mem_range.2 (by omega))
  rw [show 2014 + (m - 2014) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_36 (m : ℕ) (h1 : 2043 ≤ m) (h2 : m < 2072) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_36 (m - 2043) (List.mem_range.2 (by omega))
  rw [show 2043 + (m - 2043) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_37 (m : ℕ) (h1 : 2072 ≤ m) (h2 : m < 2101) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_37 (m - 2072) (List.mem_range.2 (by omega))
  rw [show 2072 + (m - 2072) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_38 (m : ℕ) (h1 : 2101 ≤ m) (h2 : m < 2129) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_38 (m - 2101) (List.mem_range.2 (by omega))
  rw [show 2101 + (m - 2101) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_39 (m : ℕ) (h1 : 2129 ≤ m) (h2 : m < 2157) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_39 (m - 2129) (List.mem_range.2 (by omega))
  rw [show 2129 + (m - 2129) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_40 (m : ℕ) (h1 : 2157 ≤ m) (h2 : m < 2185) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_40 (m - 2157) (List.mem_range.2 (by omega))
  rw [show 2157 + (m - 2157) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_41 (m : ℕ) (h1 : 2185 ≤ m) (h2 : m < 2212) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_41 (m - 2185) (List.mem_range.2 (by omega))
  rw [show 2185 + (m - 2185) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_42 (m : ℕ) (h1 : 2212 ≤ m) (h2 : m < 2239) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_42 (m - 2212) (List.mem_range.2 (by omega))
  rw [show 2212 + (m - 2212) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_43 (m : ℕ) (h1 : 2239 ≤ m) (h2 : m < 2266) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_43 (m - 2239) (List.mem_range.2 (by omega))
  rw [show 2239 + (m - 2239) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_44 (m : ℕ) (h1 : 2266 ≤ m) (h2 : m < 2292) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_44 (m - 2266) (List.mem_range.2 (by omega))
  rw [show 2266 + (m - 2266) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_45 (m : ℕ) (h1 : 2292 ≤ m) (h2 : m < 2318) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_45 (m - 2292) (List.mem_range.2 (by omega))
  rw [show 2292 + (m - 2292) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_46 (m : ℕ) (h1 : 2318 ≤ m) (h2 : m < 2344) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_46 (m - 2318) (List.mem_range.2 (by omega))
  rw [show 2318 + (m - 2318) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_47 (m : ℕ) (h1 : 2344 ≤ m) (h2 : m < 2369) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_47 (m - 2344) (List.mem_range.2 (by omega))
  rw [show 2344 + (m - 2344) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_48 (m : ℕ) (h1 : 2369 ≤ m) (h2 : m < 2394) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_48 (m - 2369) (List.mem_range.2 (by omega))
  rw [show 2369 + (m - 2369) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_49 (m : ℕ) (h1 : 2394 ≤ m) (h2 : m < 2419) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_49 (m - 2394) (List.mem_range.2 (by omega))
  rw [show 2394 + (m - 2394) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_50 (m : ℕ) (h1 : 2419 ≤ m) (h2 : m < 2444) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_50 (m - 2419) (List.mem_range.2 (by omega))
  rw [show 2419 + (m - 2419) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_51 (m : ℕ) (h1 : 2444 ≤ m) (h2 : m < 2468) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_51 (m - 2444) (List.mem_range.2 (by omega))
  rw [show 2444 + (m - 2444) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_52 (m : ℕ) (h1 : 2468 ≤ m) (h2 : m < 2492) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_52 (m - 2468) (List.mem_range.2 (by omega))
  rw [show 2468 + (m - 2468) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_53 (m : ℕ) (h1 : 2492 ≤ m) (h2 : m < 2516) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_53 (m - 2492) (List.mem_range.2 (by omega))
  rw [show 2492 + (m - 2492) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_54 (m : ℕ) (h1 : 2516 ≤ m) (h2 : m < 2540) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_54 (m - 2516) (List.mem_range.2 (by omega))
  rw [show 2516 + (m - 2516) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_55 (m : ℕ) (h1 : 2540 ≤ m) (h2 : m < 2564) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_55 (m - 2540) (List.mem_range.2 (by omega))
  rw [show 2540 + (m - 2540) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_56 (m : ℕ) (h1 : 2564 ≤ m) (h2 : m < 2587) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_56 (m - 2564) (List.mem_range.2 (by omega))
  rw [show 2564 + (m - 2564) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_57 (m : ℕ) (h1 : 2587 ≤ m) (h2 : m < 2610) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_57 (m - 2587) (List.mem_range.2 (by omega))
  rw [show 2587 + (m - 2587) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_58 (m : ℕ) (h1 : 2610 ≤ m) (h2 : m < 2633) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_58 (m - 2610) (List.mem_range.2 (by omega))
  rw [show 2610 + (m - 2610) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_59 (m : ℕ) (h1 : 2633 ≤ m) (h2 : m < 2656) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_59 (m - 2633) (List.mem_range.2 (by omega))
  rw [show 2633 + (m - 2633) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_60 (m : ℕ) (h1 : 2656 ≤ m) (h2 : m < 2679) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_60 (m - 2656) (List.mem_range.2 (by omega))
  rw [show 2656 + (m - 2656) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_61 (m : ℕ) (h1 : 2679 ≤ m) (h2 : m < 2701) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_61 (m - 2679) (List.mem_range.2 (by omega))
  rw [show 2679 + (m - 2679) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_62 (m : ℕ) (h1 : 2701 ≤ m) (h2 : m < 2723) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_62 (m - 2701) (List.mem_range.2 (by omega))
  rw [show 2701 + (m - 2701) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_63 (m : ℕ) (h1 : 2723 ≤ m) (h2 : m < 2745) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_63 (m - 2723) (List.mem_range.2 (by omega))
  rw [show 2723 + (m - 2723) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_64 (m : ℕ) (h1 : 2745 ≤ m) (h2 : m < 2767) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_64 (m - 2745) (List.mem_range.2 (by omega))
  rw [show 2745 + (m - 2745) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_65 (m : ℕ) (h1 : 2767 ≤ m) (h2 : m < 2789) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_65 (m - 2767) (List.mem_range.2 (by omega))
  rw [show 2767 + (m - 2767) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_66 (m : ℕ) (h1 : 2789 ≤ m) (h2 : m < 2811) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_66 (m - 2789) (List.mem_range.2 (by omega))
  rw [show 2789 + (m - 2789) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_67 (m : ℕ) (h1 : 2811 ≤ m) (h2 : m < 2832) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_67 (m - 2811) (List.mem_range.2 (by omega))
  rw [show 2811 + (m - 2811) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_68 (m : ℕ) (h1 : 2832 ≤ m) (h2 : m < 2853) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_68 (m - 2832) (List.mem_range.2 (by omega))
  rw [show 2832 + (m - 2832) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_69 (m : ℕ) (h1 : 2853 ≤ m) (h2 : m < 2874) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_69 (m - 2853) (List.mem_range.2 (by omega))
  rw [show 2853 + (m - 2853) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_70 (m : ℕ) (h1 : 2874 ≤ m) (h2 : m < 2895) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_70 (m - 2874) (List.mem_range.2 (by omega))
  rw [show 2874 + (m - 2874) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_71 (m : ℕ) (h1 : 2895 ≤ m) (h2 : m < 2916) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_71 (m - 2895) (List.mem_range.2 (by omega))
  rw [show 2895 + (m - 2895) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_72 (m : ℕ) (h1 : 2916 ≤ m) (h2 : m < 2937) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_72 (m - 2916) (List.mem_range.2 (by omega))
  rw [show 2916 + (m - 2916) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_73 (m : ℕ) (h1 : 2937 ≤ m) (h2 : m < 2958) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_73 (m - 2937) (List.mem_range.2 (by omega))
  rw [show 2937 + (m - 2937) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_74 (m : ℕ) (h1 : 2958 ≤ m) (h2 : m < 2978) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_74 (m - 2958) (List.mem_range.2 (by omega))
  rw [show 2958 + (m - 2958) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_75 (m : ℕ) (h1 : 2978 ≤ m) (h2 : m < 2998) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_75 (m - 2978) (List.mem_range.2 (by omega))
  rw [show 2978 + (m - 2978) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_76 (m : ℕ) (h1 : 2998 ≤ m) (h2 : m < 3018) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_76 (m - 2998) (List.mem_range.2 (by omega))
  rw [show 2998 + (m - 2998) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_77 (m : ℕ) (h1 : 3018 ≤ m) (h2 : m < 3038) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_77 (m - 3018) (List.mem_range.2 (by omega))
  rw [show 3018 + (m - 3018) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_78 (m : ℕ) (h1 : 3038 ≤ m) (h2 : m < 3058) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_78 (m - 3038) (List.mem_range.2 (by omega))
  rw [show 3038 + (m - 3038) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_79 (m : ℕ) (h1 : 3058 ≤ m) (h2 : m < 3078) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_79 (m - 3058) (List.mem_range.2 (by omega))
  rw [show 3058 + (m - 3058) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_80 (m : ℕ) (h1 : 3078 ≤ m) (h2 : m < 3098) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_80 (m - 3078) (List.mem_range.2 (by omega))
  rw [show 3078 + (m - 3078) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_81 (m : ℕ) (h1 : 3098 ≤ m) (h2 : m < 3118) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_81 (m - 3098) (List.mem_range.2 (by omega))
  rw [show 3098 + (m - 3098) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_82 (m : ℕ) (h1 : 3118 ≤ m) (h2 : m < 3137) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_82 (m - 3118) (List.mem_range.2 (by omega))
  rw [show 3118 + (m - 3118) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_83 (m : ℕ) (h1 : 3137 ≤ m) (h2 : m < 3156) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_83 (m - 3137) (List.mem_range.2 (by omega))
  rw [show 3137 + (m - 3137) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_84 (m : ℕ) (h1 : 3156 ≤ m) (h2 : m < 3175) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_84 (m - 3156) (List.mem_range.2 (by omega))
  rw [show 3156 + (m - 3156) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_85 (m : ℕ) (h1 : 3175 ≤ m) (h2 : m < 3194) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_85 (m - 3175) (List.mem_range.2 (by omega))
  rw [show 3175 + (m - 3175) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_86 (m : ℕ) (h1 : 3194 ≤ m) (h2 : m < 3213) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_86 (m - 3194) (List.mem_range.2 (by omega))
  rw [show 3194 + (m - 3194) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_87 (m : ℕ) (h1 : 3213 ≤ m) (h2 : m < 3232) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_87 (m - 3213) (List.mem_range.2 (by omega))
  rw [show 3213 + (m - 3213) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_88 (m : ℕ) (h1 : 3232 ≤ m) (h2 : m < 3251) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_88 (m - 3232) (List.mem_range.2 (by omega))
  rw [show 3232 + (m - 3232) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_89 (m : ℕ) (h1 : 3251 ≤ m) (h2 : m < 3270) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_89 (m - 3251) (List.mem_range.2 (by omega))
  rw [show 3251 + (m - 3251) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_90 (m : ℕ) (h1 : 3270 ≤ m) (h2 : m < 3289) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_90 (m - 3270) (List.mem_range.2 (by omega))
  rw [show 3270 + (m - 3270) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_91 (m : ℕ) (h1 : 3289 ≤ m) (h2 : m < 3307) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_91 (m - 3289) (List.mem_range.2 (by omega))
  rw [show 3289 + (m - 3289) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_92 (m : ℕ) (h1 : 3307 ≤ m) (h2 : m < 3325) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_92 (m - 3307) (List.mem_range.2 (by omega))
  rw [show 3307 + (m - 3307) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_93 (m : ℕ) (h1 : 3325 ≤ m) (h2 : m < 3343) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_93 (m - 3325) (List.mem_range.2 (by omega))
  rw [show 3325 + (m - 3325) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_94 (m : ℕ) (h1 : 3343 ≤ m) (h2 : m < 3361) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_94 (m - 3343) (List.mem_range.2 (by omega))
  rw [show 3343 + (m - 3343) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_95 (m : ℕ) (h1 : 3361 ≤ m) (h2 : m < 3379) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_95 (m - 3361) (List.mem_range.2 (by omega))
  rw [show 3361 + (m - 3361) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_96 (m : ℕ) (h1 : 3379 ≤ m) (h2 : m < 3397) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_96 (m - 3379) (List.mem_range.2 (by omega))
  rw [show 3379 + (m - 3379) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_97 (m : ℕ) (h1 : 3397 ≤ m) (h2 : m < 3415) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_97 (m - 3397) (List.mem_range.2 (by omega))
  rw [show 3397 + (m - 3397) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_98 (m : ℕ) (h1 : 3415 ≤ m) (h2 : m < 3433) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_98 (m - 3415) (List.mem_range.2 (by omega))
  rw [show 3415 + (m - 3415) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_99 (m : ℕ) (h1 : 3433 ≤ m) (h2 : m < 3451) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_99 (m - 3433) (List.mem_range.2 (by omega))
  rw [show 3433 + (m - 3433) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_100 (m : ℕ) (h1 : 3451 ≤ m) (h2 : m < 3469) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_100 (m - 3451) (List.mem_range.2 (by omega))
  rw [show 3451 + (m - 3451) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_101 (m : ℕ) (h1 : 3469 ≤ m) (h2 : m < 3487) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_101 (m - 3469) (List.mem_range.2 (by omega))
  rw [show 3469 + (m - 3469) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_102 (m : ℕ) (h1 : 3487 ≤ m) (h2 : m < 3504) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_102 (m - 3487) (List.mem_range.2 (by omega))
  rw [show 3487 + (m - 3487) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_103 (m : ℕ) (h1 : 3504 ≤ m) (h2 : m < 3521) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_103 (m - 3504) (List.mem_range.2 (by omega))
  rw [show 3504 + (m - 3504) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_104 (m : ℕ) (h1 : 3521 ≤ m) (h2 : m < 3538) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_104 (m - 3521) (List.mem_range.2 (by omega))
  rw [show 3521 + (m - 3521) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_105 (m : ℕ) (h1 : 3538 ≤ m) (h2 : m < 3555) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_105 (m - 3538) (List.mem_range.2 (by omega))
  rw [show 3538 + (m - 3538) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_106 (m : ℕ) (h1 : 3555 ≤ m) (h2 : m < 3572) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_106 (m - 3555) (List.mem_range.2 (by omega))
  rw [show 3555 + (m - 3555) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_107 (m : ℕ) (h1 : 3572 ≤ m) (h2 : m < 3589) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_107 (m - 3572) (List.mem_range.2 (by omega))
  rw [show 3572 + (m - 3572) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_108 (m : ℕ) (h1 : 3589 ≤ m) (h2 : m < 3606) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_108 (m - 3589) (List.mem_range.2 (by omega))
  rw [show 3589 + (m - 3589) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_109 (m : ℕ) (h1 : 3606 ≤ m) (h2 : m < 3623) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_109 (m - 3606) (List.mem_range.2 (by omega))
  rw [show 3606 + (m - 3606) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_110 (m : ℕ) (h1 : 3623 ≤ m) (h2 : m < 3640) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_110 (m - 3623) (List.mem_range.2 (by omega))
  rw [show 3623 + (m - 3623) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_111 (m : ℕ) (h1 : 3640 ≤ m) (h2 : m < 3657) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_111 (m - 3640) (List.mem_range.2 (by omega))
  rw [show 3640 + (m - 3640) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_112 (m : ℕ) (h1 : 3657 ≤ m) (h2 : m < 3674) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_112 (m - 3657) (List.mem_range.2 (by omega))
  rw [show 3657 + (m - 3657) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_113 (m : ℕ) (h1 : 3674 ≤ m) (h2 : m < 3691) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_113 (m - 3674) (List.mem_range.2 (by omega))
  rw [show 3674 + (m - 3674) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_114 (m : ℕ) (h1 : 3691 ≤ m) (h2 : m < 3708) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_114 (m - 3691) (List.mem_range.2 (by omega))
  rw [show 3691 + (m - 3691) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_115 (m : ℕ) (h1 : 3708 ≤ m) (h2 : m < 3724) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_115 (m - 3708) (List.mem_range.2 (by omega))
  rw [show 3708 + (m - 3708) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_116 (m : ℕ) (h1 : 3724 ≤ m) (h2 : m < 3740) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_116 (m - 3724) (List.mem_range.2 (by omega))
  rw [show 3724 + (m - 3724) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_117 (m : ℕ) (h1 : 3740 ≤ m) (h2 : m < 3756) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_117 (m - 3740) (List.mem_range.2 (by omega))
  rw [show 3740 + (m - 3740) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_118 (m : ℕ) (h1 : 3756 ≤ m) (h2 : m < 3772) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_118 (m - 3756) (List.mem_range.2 (by omega))
  rw [show 3756 + (m - 3756) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_119 (m : ℕ) (h1 : 3772 ≤ m) (h2 : m < 3788) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_119 (m - 3772) (List.mem_range.2 (by omega))
  rw [show 3772 + (m - 3772) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_120 (m : ℕ) (h1 : 3788 ≤ m) (h2 : m < 3804) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_120 (m - 3788) (List.mem_range.2 (by omega))
  rw [show 3788 + (m - 3788) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_121 (m : ℕ) (h1 : 3804 ≤ m) (h2 : m < 3820) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_121 (m - 3804) (List.mem_range.2 (by omega))
  rw [show 3804 + (m - 3804) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_122 (m : ℕ) (h1 : 3820 ≤ m) (h2 : m < 3836) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_122 (m - 3820) (List.mem_range.2 (by omega))
  rw [show 3820 + (m - 3820) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_123 (m : ℕ) (h1 : 3836 ≤ m) (h2 : m < 3852) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_123 (m - 3836) (List.mem_range.2 (by omega))
  rw [show 3836 + (m - 3836) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_124 (m : ℕ) (h1 : 3852 ≤ m) (h2 : m < 3868) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_124 (m - 3852) (List.mem_range.2 (by omega))
  rw [show 3852 + (m - 3852) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_125 (m : ℕ) (h1 : 3868 ≤ m) (h2 : m < 3884) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_125 (m - 3868) (List.mem_range.2 (by omega))
  rw [show 3868 + (m - 3868) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_126 (m : ℕ) (h1 : 3884 ≤ m) (h2 : m < 3900) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_126 (m - 3884) (List.mem_range.2 (by omega))
  rw [show 3884 + (m - 3884) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_127 (m : ℕ) (h1 : 3900 ≤ m) (h2 : m < 3916) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_127 (m - 3900) (List.mem_range.2 (by omega))
  rw [show 3900 + (m - 3900) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_128 (m : ℕ) (h1 : 3916 ≤ m) (h2 : m < 3932) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_128 (m - 3916) (List.mem_range.2 (by omega))
  rw [show 3916 + (m - 3916) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_129 (m : ℕ) (h1 : 3932 ≤ m) (h2 : m < 3948) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_129 (m - 3932) (List.mem_range.2 (by omega))
  rw [show 3932 + (m - 3932) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_130 (m : ℕ) (h1 : 3948 ≤ m) (h2 : m < 3963) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_130 (m - 3948) (List.mem_range.2 (by omega))
  rw [show 3948 + (m - 3948) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_131 (m : ℕ) (h1 : 3963 ≤ m) (h2 : m < 3978) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_131 (m - 3963) (List.mem_range.2 (by omega))
  rw [show 3963 + (m - 3963) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_132 (m : ℕ) (h1 : 3978 ≤ m) (h2 : m < 3993) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_132 (m - 3978) (List.mem_range.2 (by omega))
  rw [show 3978 + (m - 3978) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_133 (m : ℕ) (h1 : 3993 ≤ m) (h2 : m < 4008) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_133 (m - 3993) (List.mem_range.2 (by omega))
  rw [show 3993 + (m - 3993) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_134 (m : ℕ) (h1 : 4008 ≤ m) (h2 : m < 4023) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_134 (m - 4008) (List.mem_range.2 (by omega))
  rw [show 4008 + (m - 4008) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_135 (m : ℕ) (h1 : 4023 ≤ m) (h2 : m < 4038) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_135 (m - 4023) (List.mem_range.2 (by omega))
  rw [show 4023 + (m - 4023) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_136 (m : ℕ) (h1 : 4038 ≤ m) (h2 : m < 4053) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_136 (m - 4038) (List.mem_range.2 (by omega))
  rw [show 4038 + (m - 4038) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_137 (m : ℕ) (h1 : 4053 ≤ m) (h2 : m < 4068) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_137 (m - 4053) (List.mem_range.2 (by omega))
  rw [show 4053 + (m - 4053) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_138 (m : ℕ) (h1 : 4068 ≤ m) (h2 : m < 4083) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_138 (m - 4068) (List.mem_range.2 (by omega))
  rw [show 4068 + (m - 4068) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_139 (m : ℕ) (h1 : 4083 ≤ m) (h2 : m < 4098) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_139 (m - 4083) (List.mem_range.2 (by omega))
  rw [show 4083 + (m - 4083) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_140 (m : ℕ) (h1 : 4098 ≤ m) (h2 : m < 4113) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_140 (m - 4098) (List.mem_range.2 (by omega))
  rw [show 4098 + (m - 4098) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_141 (m : ℕ) (h1 : 4113 ≤ m) (h2 : m < 4128) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_141 (m - 4113) (List.mem_range.2 (by omega))
  rw [show 4113 + (m - 4113) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_142 (m : ℕ) (h1 : 4128 ≤ m) (h2 : m < 4143) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_142 (m - 4128) (List.mem_range.2 (by omega))
  rw [show 4128 + (m - 4128) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_143 (m : ℕ) (h1 : 4143 ≤ m) (h2 : m < 4158) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_143 (m - 4143) (List.mem_range.2 (by omega))
  rw [show 4143 + (m - 4143) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_144 (m : ℕ) (h1 : 4158 ≤ m) (h2 : m < 4173) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_144 (m - 4158) (List.mem_range.2 (by omega))
  rw [show 4158 + (m - 4158) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_145 (m : ℕ) (h1 : 4173 ≤ m) (h2 : m < 4188) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_145 (m - 4173) (List.mem_range.2 (by omega))
  rw [show 4173 + (m - 4173) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_146 (m : ℕ) (h1 : 4188 ≤ m) (h2 : m < 4203) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_146 (m - 4188) (List.mem_range.2 (by omega))
  rw [show 4188 + (m - 4188) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_147 (m : ℕ) (h1 : 4203 ≤ m) (h2 : m < 4218) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_147 (m - 4203) (List.mem_range.2 (by omega))
  rw [show 4203 + (m - 4203) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_148 (m : ℕ) (h1 : 4218 ≤ m) (h2 : m < 4233) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_148 (m - 4218) (List.mem_range.2 (by omega))
  rw [show 4218 + (m - 4218) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_149 (m : ℕ) (h1 : 4233 ≤ m) (h2 : m < 4247) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_149 (m - 4233) (List.mem_range.2 (by omega))
  rw [show 4233 + (m - 4233) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_150 (m : ℕ) (h1 : 4247 ≤ m) (h2 : m < 4261) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_150 (m - 4247) (List.mem_range.2 (by omega))
  rw [show 4247 + (m - 4247) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_151 (m : ℕ) (h1 : 4261 ≤ m) (h2 : m < 4275) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_151 (m - 4261) (List.mem_range.2 (by omega))
  rw [show 4261 + (m - 4261) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_152 (m : ℕ) (h1 : 4275 ≤ m) (h2 : m < 4289) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_152 (m - 4275) (List.mem_range.2 (by omega))
  rw [show 4275 + (m - 4275) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_153 (m : ℕ) (h1 : 4289 ≤ m) (h2 : m < 4303) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_153 (m - 4289) (List.mem_range.2 (by omega))
  rw [show 4289 + (m - 4289) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_154 (m : ℕ) (h1 : 4303 ≤ m) (h2 : m < 4317) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_154 (m - 4303) (List.mem_range.2 (by omega))
  rw [show 4303 + (m - 4303) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_155 (m : ℕ) (h1 : 4317 ≤ m) (h2 : m < 4331) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_155 (m - 4317) (List.mem_range.2 (by omega))
  rw [show 4317 + (m - 4317) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_156 (m : ℕ) (h1 : 4331 ≤ m) (h2 : m < 4345) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_156 (m - 4331) (List.mem_range.2 (by omega))
  rw [show 4331 + (m - 4331) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_157 (m : ℕ) (h1 : 4345 ≤ m) (h2 : m < 4359) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_157 (m - 4345) (List.mem_range.2 (by omega))
  rw [show 4345 + (m - 4345) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_158 (m : ℕ) (h1 : 4359 ≤ m) (h2 : m < 4373) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_158 (m - 4359) (List.mem_range.2 (by omega))
  rw [show 4359 + (m - 4359) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_159 (m : ℕ) (h1 : 4373 ≤ m) (h2 : m < 4387) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_159 (m - 4373) (List.mem_range.2 (by omega))
  rw [show 4373 + (m - 4373) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_160 (m : ℕ) (h1 : 4387 ≤ m) (h2 : m < 4401) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_160 (m - 4387) (List.mem_range.2 (by omega))
  rw [show 4387 + (m - 4387) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_161 (m : ℕ) (h1 : 4401 ≤ m) (h2 : m < 4415) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_161 (m - 4401) (List.mem_range.2 (by omega))
  rw [show 4401 + (m - 4401) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_162 (m : ℕ) (h1 : 4415 ≤ m) (h2 : m < 4429) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_162 (m - 4415) (List.mem_range.2 (by omega))
  rw [show 4415 + (m - 4415) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_163 (m : ℕ) (h1 : 4429 ≤ m) (h2 : m < 4443) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_163 (m - 4429) (List.mem_range.2 (by omega))
  rw [show 4429 + (m - 4429) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_164 (m : ℕ) (h1 : 4443 ≤ m) (h2 : m < 4457) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_164 (m - 4443) (List.mem_range.2 (by omega))
  rw [show 4443 + (m - 4443) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_165 (m : ℕ) (h1 : 4457 ≤ m) (h2 : m < 4471) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_165 (m - 4457) (List.mem_range.2 (by omega))
  rw [show 4457 + (m - 4457) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_166 (m : ℕ) (h1 : 4471 ≤ m) (h2 : m < 4485) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_166 (m - 4471) (List.mem_range.2 (by omega))
  rw [show 4471 + (m - 4471) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_167 (m : ℕ) (h1 : 4485 ≤ m) (h2 : m < 4499) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_167 (m - 4485) (List.mem_range.2 (by omega))
  rw [show 4485 + (m - 4485) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_168 (m : ℕ) (h1 : 4499 ≤ m) (h2 : m < 4513) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_168 (m - 4499) (List.mem_range.2 (by omega))
  rw [show 4499 + (m - 4499) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_169 (m : ℕ) (h1 : 4513 ≤ m) (h2 : m < 4527) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_169 (m - 4513) (List.mem_range.2 (by omega))
  rw [show 4513 + (m - 4513) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_170 (m : ℕ) (h1 : 4527 ≤ m) (h2 : m < 4541) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_170 (m - 4527) (List.mem_range.2 (by omega))
  rw [show 4527 + (m - 4527) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_171 (m : ℕ) (h1 : 4541 ≤ m) (h2 : m < 4555) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_171 (m - 4541) (List.mem_range.2 (by omega))
  rw [show 4541 + (m - 4541) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_172 (m : ℕ) (h1 : 4555 ≤ m) (h2 : m < 4569) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_172 (m - 4555) (List.mem_range.2 (by omega))
  rw [show 4555 + (m - 4555) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_173 (m : ℕ) (h1 : 4569 ≤ m) (h2 : m < 4582) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_173 (m - 4569) (List.mem_range.2 (by omega))
  rw [show 4569 + (m - 4569) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_174 (m : ℕ) (h1 : 4582 ≤ m) (h2 : m < 4595) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_174 (m - 4582) (List.mem_range.2 (by omega))
  rw [show 4582 + (m - 4582) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_175 (m : ℕ) (h1 : 4595 ≤ m) (h2 : m < 4608) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_175 (m - 4595) (List.mem_range.2 (by omega))
  rw [show 4595 + (m - 4595) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_176 (m : ℕ) (h1 : 4608 ≤ m) (h2 : m < 4621) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_176 (m - 4608) (List.mem_range.2 (by omega))
  rw [show 4608 + (m - 4608) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_177 (m : ℕ) (h1 : 4621 ≤ m) (h2 : m < 4634) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_177 (m - 4621) (List.mem_range.2 (by omega))
  rw [show 4621 + (m - 4621) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_178 (m : ℕ) (h1 : 4634 ≤ m) (h2 : m < 4647) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_178 (m - 4634) (List.mem_range.2 (by omega))
  rw [show 4634 + (m - 4634) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_179 (m : ℕ) (h1 : 4647 ≤ m) (h2 : m < 4660) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_179 (m - 4647) (List.mem_range.2 (by omega))
  rw [show 4647 + (m - 4647) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_180 (m : ℕ) (h1 : 4660 ≤ m) (h2 : m < 4673) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_180 (m - 4660) (List.mem_range.2 (by omega))
  rw [show 4660 + (m - 4660) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_181 (m : ℕ) (h1 : 4673 ≤ m) (h2 : m < 4686) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_181 (m - 4673) (List.mem_range.2 (by omega))
  rw [show 4673 + (m - 4673) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_182 (m : ℕ) (h1 : 4686 ≤ m) (h2 : m < 4699) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_182 (m - 4686) (List.mem_range.2 (by omega))
  rw [show 4686 + (m - 4686) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_183 (m : ℕ) (h1 : 4699 ≤ m) (h2 : m < 4712) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_183 (m - 4699) (List.mem_range.2 (by omega))
  rw [show 4699 + (m - 4699) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_184 (m : ℕ) (h1 : 4712 ≤ m) (h2 : m < 4725) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_184 (m - 4712) (List.mem_range.2 (by omega))
  rw [show 4712 + (m - 4712) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_185 (m : ℕ) (h1 : 4725 ≤ m) (h2 : m < 4738) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_185 (m - 4725) (List.mem_range.2 (by omega))
  rw [show 4725 + (m - 4725) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_186 (m : ℕ) (h1 : 4738 ≤ m) (h2 : m < 4751) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_186 (m - 4738) (List.mem_range.2 (by omega))
  rw [show 4738 + (m - 4738) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_187 (m : ℕ) (h1 : 4751 ≤ m) (h2 : m < 4764) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_187 (m - 4751) (List.mem_range.2 (by omega))
  rw [show 4751 + (m - 4751) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_188 (m : ℕ) (h1 : 4764 ≤ m) (h2 : m < 4777) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_188 (m - 4764) (List.mem_range.2 (by omega))
  rw [show 4764 + (m - 4764) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_189 (m : ℕ) (h1 : 4777 ≤ m) (h2 : m < 4790) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_189 (m - 4777) (List.mem_range.2 (by omega))
  rw [show 4777 + (m - 4777) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_190 (m : ℕ) (h1 : 4790 ≤ m) (h2 : m < 4803) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_190 (m - 4790) (List.mem_range.2 (by omega))
  rw [show 4790 + (m - 4790) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_191 (m : ℕ) (h1 : 4803 ≤ m) (h2 : m < 4816) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_191 (m - 4803) (List.mem_range.2 (by omega))
  rw [show 4803 + (m - 4803) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_192 (m : ℕ) (h1 : 4816 ≤ m) (h2 : m < 4829) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_192 (m - 4816) (List.mem_range.2 (by omega))
  rw [show 4816 + (m - 4816) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_193 (m : ℕ) (h1 : 4829 ≤ m) (h2 : m < 4842) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_193 (m - 4829) (List.mem_range.2 (by omega))
  rw [show 4829 + (m - 4829) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_194 (m : ℕ) (h1 : 4842 ≤ m) (h2 : m < 4855) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_194 (m - 4842) (List.mem_range.2 (by omega))
  rw [show 4842 + (m - 4842) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_195 (m : ℕ) (h1 : 4855 ≤ m) (h2 : m < 4868) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_195 (m - 4855) (List.mem_range.2 (by omega))
  rw [show 4855 + (m - 4855) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_196 (m : ℕ) (h1 : 4868 ≤ m) (h2 : m < 4881) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_196 (m - 4868) (List.mem_range.2 (by omega))
  rw [show 4868 + (m - 4868) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_197 (m : ℕ) (h1 : 4881 ≤ m) (h2 : m < 4894) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_197 (m - 4881) (List.mem_range.2 (by omega))
  rw [show 4881 + (m - 4881) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_198 (m : ℕ) (h1 : 4894 ≤ m) (h2 : m < 4907) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_198 (m - 4894) (List.mem_range.2 (by omega))
  rw [show 4894 + (m - 4894) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_199 (m : ℕ) (h1 : 4907 ≤ m) (h2 : m < 4920) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_199 (m - 4907) (List.mem_range.2 (by omega))
  rw [show 4907 + (m - 4907) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_200 (m : ℕ) (h1 : 4920 ≤ m) (h2 : m < 4933) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_200 (m - 4920) (List.mem_range.2 (by omega))
  rw [show 4920 + (m - 4920) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_201 (m : ℕ) (h1 : 4933 ≤ m) (h2 : m < 4946) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_201 (m - 4933) (List.mem_range.2 (by omega))
  rw [show 4933 + (m - 4933) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_202 (m : ℕ) (h1 : 4946 ≤ m) (h2 : m < 4958) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_202 (m - 4946) (List.mem_range.2 (by omega))
  rw [show 4946 + (m - 4946) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_203 (m : ℕ) (h1 : 4958 ≤ m) (h2 : m < 4970) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_203 (m - 4958) (List.mem_range.2 (by omega))
  rw [show 4958 + (m - 4958) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_204 (m : ℕ) (h1 : 4970 ≤ m) (h2 : m < 4982) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_204 (m - 4970) (List.mem_range.2 (by omega))
  rw [show 4970 + (m - 4970) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_205 (m : ℕ) (h1 : 4982 ≤ m) (h2 : m < 4994) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_205 (m - 4982) (List.mem_range.2 (by omega))
  rw [show 4982 + (m - 4982) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_206 (m : ℕ) (h1 : 4994 ≤ m) (h2 : m < 5006) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_206 (m - 4994) (List.mem_range.2 (by omega))
  rw [show 4994 + (m - 4994) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_207 (m : ℕ) (h1 : 5006 ≤ m) (h2 : m < 5018) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_207 (m - 5006) (List.mem_range.2 (by omega))
  rw [show 5006 + (m - 5006) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_208 (m : ℕ) (h1 : 5018 ≤ m) (h2 : m < 5030) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_208 (m - 5018) (List.mem_range.2 (by omega))
  rw [show 5018 + (m - 5018) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_209 (m : ℕ) (h1 : 5030 ≤ m) (h2 : m < 5042) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_209 (m - 5030) (List.mem_range.2 (by omega))
  rw [show 5030 + (m - 5030) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_210 (m : ℕ) (h1 : 5042 ≤ m) (h2 : m < 5054) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_210 (m - 5042) (List.mem_range.2 (by omega))
  rw [show 5042 + (m - 5042) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_211 (m : ℕ) (h1 : 5054 ≤ m) (h2 : m < 5066) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_211 (m - 5054) (List.mem_range.2 (by omega))
  rw [show 5054 + (m - 5054) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_212 (m : ℕ) (h1 : 5066 ≤ m) (h2 : m < 5078) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_212 (m - 5066) (List.mem_range.2 (by omega))
  rw [show 5066 + (m - 5066) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_213 (m : ℕ) (h1 : 5078 ≤ m) (h2 : m < 5090) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_213 (m - 5078) (List.mem_range.2 (by omega))
  rw [show 5078 + (m - 5078) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_214 (m : ℕ) (h1 : 5090 ≤ m) (h2 : m < 5102) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_214 (m - 5090) (List.mem_range.2 (by omega))
  rw [show 5090 + (m - 5090) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_215 (m : ℕ) (h1 : 5102 ≤ m) (h2 : m < 5114) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_215 (m - 5102) (List.mem_range.2 (by omega))
  rw [show 5102 + (m - 5102) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_216 (m : ℕ) (h1 : 5114 ≤ m) (h2 : m < 5126) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_216 (m - 5114) (List.mem_range.2 (by omega))
  rw [show 5114 + (m - 5114) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_217 (m : ℕ) (h1 : 5126 ≤ m) (h2 : m < 5138) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_217 (m - 5126) (List.mem_range.2 (by omega))
  rw [show 5126 + (m - 5126) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_218 (m : ℕ) (h1 : 5138 ≤ m) (h2 : m < 5150) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_218 (m - 5138) (List.mem_range.2 (by omega))
  rw [show 5138 + (m - 5138) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_219 (m : ℕ) (h1 : 5150 ≤ m) (h2 : m < 5162) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_219 (m - 5150) (List.mem_range.2 (by omega))
  rw [show 5150 + (m - 5150) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_220 (m : ℕ) (h1 : 5162 ≤ m) (h2 : m < 5174) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_220 (m - 5162) (List.mem_range.2 (by omega))
  rw [show 5162 + (m - 5162) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_221 (m : ℕ) (h1 : 5174 ≤ m) (h2 : m < 5186) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_221 (m - 5174) (List.mem_range.2 (by omega))
  rw [show 5174 + (m - 5174) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_222 (m : ℕ) (h1 : 5186 ≤ m) (h2 : m < 5198) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_222 (m - 5186) (List.mem_range.2 (by omega))
  rw [show 5186 + (m - 5186) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_223 (m : ℕ) (h1 : 5198 ≤ m) (h2 : m < 5210) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_223 (m - 5198) (List.mem_range.2 (by omega))
  rw [show 5198 + (m - 5198) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_224 (m : ℕ) (h1 : 5210 ≤ m) (h2 : m < 5222) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_224 (m - 5210) (List.mem_range.2 (by omega))
  rw [show 5210 + (m - 5210) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_225 (m : ℕ) (h1 : 5222 ≤ m) (h2 : m < 5234) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_225 (m - 5222) (List.mem_range.2 (by omega))
  rw [show 5222 + (m - 5222) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_226 (m : ℕ) (h1 : 5234 ≤ m) (h2 : m < 5246) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_226 (m - 5234) (List.mem_range.2 (by omega))
  rw [show 5234 + (m - 5234) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_227 (m : ℕ) (h1 : 5246 ≤ m) (h2 : m < 5258) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_227 (m - 5246) (List.mem_range.2 (by omega))
  rw [show 5246 + (m - 5246) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_228 (m : ℕ) (h1 : 5258 ≤ m) (h2 : m < 5270) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_228 (m - 5258) (List.mem_range.2 (by omega))
  rw [show 5258 + (m - 5258) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_229 (m : ℕ) (h1 : 5270 ≤ m) (h2 : m < 5282) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_229 (m - 5270) (List.mem_range.2 (by omega))
  rw [show 5270 + (m - 5270) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_230 (m : ℕ) (h1 : 5282 ≤ m) (h2 : m < 5294) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_230 (m - 5282) (List.mem_range.2 (by omega))
  rw [show 5282 + (m - 5282) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_231 (m : ℕ) (h1 : 5294 ≤ m) (h2 : m < 5306) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_231 (m - 5294) (List.mem_range.2 (by omega))
  rw [show 5294 + (m - 5294) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_232 (m : ℕ) (h1 : 5306 ≤ m) (h2 : m < 5318) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_232 (m - 5306) (List.mem_range.2 (by omega))
  rw [show 5306 + (m - 5306) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_233 (m : ℕ) (h1 : 5318 ≤ m) (h2 : m < 5330) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_233 (m - 5318) (List.mem_range.2 (by omega))
  rw [show 5318 + (m - 5318) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_234 (m : ℕ) (h1 : 5330 ≤ m) (h2 : m < 5342) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_234 (m - 5330) (List.mem_range.2 (by omega))
  rw [show 5330 + (m - 5330) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_235 (m : ℕ) (h1 : 5342 ≤ m) (h2 : m < 5354) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_235 (m - 5342) (List.mem_range.2 (by omega))
  rw [show 5342 + (m - 5342) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_236 (m : ℕ) (h1 : 5354 ≤ m) (h2 : m < 5366) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_236 (m - 5354) (List.mem_range.2 (by omega))
  rw [show 5354 + (m - 5354) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_237 (m : ℕ) (h1 : 5366 ≤ m) (h2 : m < 5378) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_237 (m - 5366) (List.mem_range.2 (by omega))
  rw [show 5366 + (m - 5366) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_238 (m : ℕ) (h1 : 5378 ≤ m) (h2 : m < 5390) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_238 (m - 5378) (List.mem_range.2 (by omega))
  rw [show 5378 + (m - 5378) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_239 (m : ℕ) (h1 : 5390 ≤ m) (h2 : m < 5402) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_239 (m - 5390) (List.mem_range.2 (by omega))
  rw [show 5390 + (m - 5390) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_240 (m : ℕ) (h1 : 5402 ≤ m) (h2 : m < 5413) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_240 (m - 5402) (List.mem_range.2 (by omega))
  rw [show 5402 + (m - 5402) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_241 (m : ℕ) (h1 : 5413 ≤ m) (h2 : m < 5424) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_241 (m - 5413) (List.mem_range.2 (by omega))
  rw [show 5413 + (m - 5413) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_242 (m : ℕ) (h1 : 5424 ≤ m) (h2 : m < 5435) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_242 (m - 5424) (List.mem_range.2 (by omega))
  rw [show 5424 + (m - 5424) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_243 (m : ℕ) (h1 : 5435 ≤ m) (h2 : m < 5446) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_243 (m - 5435) (List.mem_range.2 (by omega))
  rw [show 5435 + (m - 5435) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_244 (m : ℕ) (h1 : 5446 ≤ m) (h2 : m < 5457) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_244 (m - 5446) (List.mem_range.2 (by omega))
  rw [show 5446 + (m - 5446) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_245 (m : ℕ) (h1 : 5457 ≤ m) (h2 : m < 5468) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_245 (m - 5457) (List.mem_range.2 (by omega))
  rw [show 5457 + (m - 5457) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_246 (m : ℕ) (h1 : 5468 ≤ m) (h2 : m < 5479) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_246 (m - 5468) (List.mem_range.2 (by omega))
  rw [show 5468 + (m - 5468) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_247 (m : ℕ) (h1 : 5479 ≤ m) (h2 : m < 5490) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_247 (m - 5479) (List.mem_range.2 (by omega))
  rw [show 5479 + (m - 5479) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_248 (m : ℕ) (h1 : 5490 ≤ m) (h2 : m < 5501) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_248 (m - 5490) (List.mem_range.2 (by omega))
  rw [show 5490 + (m - 5490) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_249 (m : ℕ) (h1 : 5501 ≤ m) (h2 : m < 5512) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_249 (m - 5501) (List.mem_range.2 (by omega))
  rw [show 5501 + (m - 5501) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_250 (m : ℕ) (h1 : 5512 ≤ m) (h2 : m < 5523) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_250 (m - 5512) (List.mem_range.2 (by omega))
  rw [show 5512 + (m - 5512) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_251 (m : ℕ) (h1 : 5523 ≤ m) (h2 : m < 5534) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_251 (m - 5523) (List.mem_range.2 (by omega))
  rw [show 5523 + (m - 5523) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_252 (m : ℕ) (h1 : 5534 ≤ m) (h2 : m < 5545) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_252 (m - 5534) (List.mem_range.2 (by omega))
  rw [show 5534 + (m - 5534) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_253 (m : ℕ) (h1 : 5545 ≤ m) (h2 : m < 5556) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_253 (m - 5545) (List.mem_range.2 (by omega))
  rw [show 5545 + (m - 5545) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_254 (m : ℕ) (h1 : 5556 ≤ m) (h2 : m < 5567) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_254 (m - 5556) (List.mem_range.2 (by omega))
  rw [show 5556 + (m - 5556) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_255 (m : ℕ) (h1 : 5567 ≤ m) (h2 : m < 5578) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_255 (m - 5567) (List.mem_range.2 (by omega))
  rw [show 5567 + (m - 5567) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_256 (m : ℕ) (h1 : 5578 ≤ m) (h2 : m < 5589) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_256 (m - 5578) (List.mem_range.2 (by omega))
  rw [show 5578 + (m - 5578) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_257 (m : ℕ) (h1 : 5589 ≤ m) (h2 : m < 5600) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_257 (m - 5589) (List.mem_range.2 (by omega))
  rw [show 5589 + (m - 5589) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_258 (m : ℕ) (h1 : 5600 ≤ m) (h2 : m < 5611) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_258 (m - 5600) (List.mem_range.2 (by omega))
  rw [show 5600 + (m - 5600) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_259 (m : ℕ) (h1 : 5611 ≤ m) (h2 : m < 5622) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_259 (m - 5611) (List.mem_range.2 (by omega))
  rw [show 5611 + (m - 5611) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_260 (m : ℕ) (h1 : 5622 ≤ m) (h2 : m < 5633) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_260 (m - 5622) (List.mem_range.2 (by omega))
  rw [show 5622 + (m - 5622) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_261 (m : ℕ) (h1 : 5633 ≤ m) (h2 : m < 5644) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_261 (m - 5633) (List.mem_range.2 (by omega))
  rw [show 5633 + (m - 5633) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_262 (m : ℕ) (h1 : 5644 ≤ m) (h2 : m < 5655) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_262 (m - 5644) (List.mem_range.2 (by omega))
  rw [show 5644 + (m - 5644) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_263 (m : ℕ) (h1 : 5655 ≤ m) (h2 : m < 5666) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_263 (m - 5655) (List.mem_range.2 (by omega))
  rw [show 5655 + (m - 5655) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_264 (m : ℕ) (h1 : 5666 ≤ m) (h2 : m < 5677) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_264 (m - 5666) (List.mem_range.2 (by omega))
  rw [show 5666 + (m - 5666) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_265 (m : ℕ) (h1 : 5677 ≤ m) (h2 : m < 5688) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_265 (m - 5677) (List.mem_range.2 (by omega))
  rw [show 5677 + (m - 5677) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_266 (m : ℕ) (h1 : 5688 ≤ m) (h2 : m < 5699) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_266 (m - 5688) (List.mem_range.2 (by omega))
  rw [show 5688 + (m - 5688) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_267 (m : ℕ) (h1 : 5699 ≤ m) (h2 : m < 5710) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_267 (m - 5699) (List.mem_range.2 (by omega))
  rw [show 5699 + (m - 5699) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_268 (m : ℕ) (h1 : 5710 ≤ m) (h2 : m < 5721) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_268 (m - 5710) (List.mem_range.2 (by omega))
  rw [show 5710 + (m - 5710) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_269 (m : ℕ) (h1 : 5721 ≤ m) (h2 : m < 5732) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_269 (m - 5721) (List.mem_range.2 (by omega))
  rw [show 5721 + (m - 5721) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_270 (m : ℕ) (h1 : 5732 ≤ m) (h2 : m < 5743) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_270 (m - 5732) (List.mem_range.2 (by omega))
  rw [show 5732 + (m - 5732) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_271 (m : ℕ) (h1 : 5743 ≤ m) (h2 : m < 5754) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_271 (m - 5743) (List.mem_range.2 (by omega))
  rw [show 5743 + (m - 5743) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_272 (m : ℕ) (h1 : 5754 ≤ m) (h2 : m < 5765) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_272 (m - 5754) (List.mem_range.2 (by omega))
  rw [show 5754 + (m - 5754) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_273 (m : ℕ) (h1 : 5765 ≤ m) (h2 : m < 5776) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_273 (m - 5765) (List.mem_range.2 (by omega))
  rw [show 5765 + (m - 5765) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_274 (m : ℕ) (h1 : 5776 ≤ m) (h2 : m < 5787) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_274 (m - 5776) (List.mem_range.2 (by omega))
  rw [show 5776 + (m - 5776) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_275 (m : ℕ) (h1 : 5787 ≤ m) (h2 : m < 5798) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_275 (m - 5787) (List.mem_range.2 (by omega))
  rw [show 5787 + (m - 5787) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_276 (m : ℕ) (h1 : 5798 ≤ m) (h2 : m < 5809) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_276 (m - 5798) (List.mem_range.2 (by omega))
  rw [show 5798 + (m - 5798) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_277 (m : ℕ) (h1 : 5809 ≤ m) (h2 : m < 5820) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_277 (m - 5809) (List.mem_range.2 (by omega))
  rw [show 5809 + (m - 5809) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_278 (m : ℕ) (h1 : 5820 ≤ m) (h2 : m < 5831) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_278 (m - 5820) (List.mem_range.2 (by omega))
  rw [show 5820 + (m - 5820) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_279 (m : ℕ) (h1 : 5831 ≤ m) (h2 : m < 5842) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_279 (m - 5831) (List.mem_range.2 (by omega))
  rw [show 5831 + (m - 5831) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_280 (m : ℕ) (h1 : 5842 ≤ m) (h2 : m < 5853) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_280 (m - 5842) (List.mem_range.2 (by omega))
  rw [show 5842 + (m - 5842) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_281 (m : ℕ) (h1 : 5853 ≤ m) (h2 : m < 5864) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_281 (m - 5853) (List.mem_range.2 (by omega))
  rw [show 5853 + (m - 5853) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_282 (m : ℕ) (h1 : 5864 ≤ m) (h2 : m < 5875) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_282 (m - 5864) (List.mem_range.2 (by omega))
  rw [show 5864 + (m - 5864) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_283 (m : ℕ) (h1 : 5875 ≤ m) (h2 : m < 5886) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_283 (m - 5875) (List.mem_range.2 (by omega))
  rw [show 5875 + (m - 5875) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_284 (m : ℕ) (h1 : 5886 ≤ m) (h2 : m < 5897) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_284 (m - 5886) (List.mem_range.2 (by omega))
  rw [show 5886 + (m - 5886) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_285 (m : ℕ) (h1 : 5897 ≤ m) (h2 : m < 5908) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_285 (m - 5897) (List.mem_range.2 (by omega))
  rw [show 5897 + (m - 5897) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_286 (m : ℕ) (h1 : 5908 ≤ m) (h2 : m < 5919) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_286 (m - 5908) (List.mem_range.2 (by omega))
  rw [show 5908 + (m - 5908) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_287 (m : ℕ) (h1 : 5919 ≤ m) (h2 : m < 5930) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_287 (m - 5919) (List.mem_range.2 (by omega))
  rw [show 5919 + (m - 5919) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_288 (m : ℕ) (h1 : 5930 ≤ m) (h2 : m < 5941) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_288 (m - 5930) (List.mem_range.2 (by omega))
  rw [show 5930 + (m - 5930) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_289 (m : ℕ) (h1 : 5941 ≤ m) (h2 : m < 5952) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_289 (m - 5941) (List.mem_range.2 (by omega))
  rw [show 5941 + (m - 5941) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_290 (m : ℕ) (h1 : 5952 ≤ m) (h2 : m < 5962) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_290 (m - 5952) (List.mem_range.2 (by omega))
  rw [show 5952 + (m - 5952) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_291 (m : ℕ) (h1 : 5962 ≤ m) (h2 : m < 5972) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_291 (m - 5962) (List.mem_range.2 (by omega))
  rw [show 5962 + (m - 5962) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_292 (m : ℕ) (h1 : 5972 ≤ m) (h2 : m < 5982) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_292 (m - 5972) (List.mem_range.2 (by omega))
  rw [show 5972 + (m - 5972) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_293 (m : ℕ) (h1 : 5982 ≤ m) (h2 : m < 5992) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_293 (m - 5982) (List.mem_range.2 (by omega))
  rw [show 5982 + (m - 5982) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_294 (m : ℕ) (h1 : 5992 ≤ m) (h2 : m < 6002) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_294 (m - 5992) (List.mem_range.2 (by omega))
  rw [show 5992 + (m - 5992) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_295 (m : ℕ) (h1 : 6002 ≤ m) (h2 : m < 6012) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_295 (m - 6002) (List.mem_range.2 (by omega))
  rw [show 6002 + (m - 6002) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_296 (m : ℕ) (h1 : 6012 ≤ m) (h2 : m < 6022) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_296 (m - 6012) (List.mem_range.2 (by omega))
  rw [show 6012 + (m - 6012) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_297 (m : ℕ) (h1 : 6022 ≤ m) (h2 : m < 6032) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_297 (m - 6022) (List.mem_range.2 (by omega))
  rw [show 6022 + (m - 6022) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_298 (m : ℕ) (h1 : 6032 ≤ m) (h2 : m < 6042) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_298 (m - 6032) (List.mem_range.2 (by omega))
  rw [show 6032 + (m - 6032) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_299 (m : ℕ) (h1 : 6042 ≤ m) (h2 : m < 6052) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_299 (m - 6042) (List.mem_range.2 (by omega))
  rw [show 6042 + (m - 6042) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_300 (m : ℕ) (h1 : 6052 ≤ m) (h2 : m < 6062) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_300 (m - 6052) (List.mem_range.2 (by omega))
  rw [show 6052 + (m - 6052) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_301 (m : ℕ) (h1 : 6062 ≤ m) (h2 : m < 6072) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_301 (m - 6062) (List.mem_range.2 (by omega))
  rw [show 6062 + (m - 6062) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_302 (m : ℕ) (h1 : 6072 ≤ m) (h2 : m < 6082) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_302 (m - 6072) (List.mem_range.2 (by omega))
  rw [show 6072 + (m - 6072) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_303 (m : ℕ) (h1 : 6082 ≤ m) (h2 : m < 6092) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_303 (m - 6082) (List.mem_range.2 (by omega))
  rw [show 6082 + (m - 6082) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_304 (m : ℕ) (h1 : 6092 ≤ m) (h2 : m < 6102) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_304 (m - 6092) (List.mem_range.2 (by omega))
  rw [show 6092 + (m - 6092) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_305 (m : ℕ) (h1 : 6102 ≤ m) (h2 : m < 6112) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_305 (m - 6102) (List.mem_range.2 (by omega))
  rw [show 6102 + (m - 6102) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_306 (m : ℕ) (h1 : 6112 ≤ m) (h2 : m < 6122) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_306 (m - 6112) (List.mem_range.2 (by omega))
  rw [show 6112 + (m - 6112) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_307 (m : ℕ) (h1 : 6122 ≤ m) (h2 : m < 6132) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_307 (m - 6122) (List.mem_range.2 (by omega))
  rw [show 6122 + (m - 6122) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_308 (m : ℕ) (h1 : 6132 ≤ m) (h2 : m < 6142) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_308 (m - 6132) (List.mem_range.2 (by omega))
  rw [show 6132 + (m - 6132) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_309 (m : ℕ) (h1 : 6142 ≤ m) (h2 : m < 6152) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_309 (m - 6142) (List.mem_range.2 (by omega))
  rw [show 6142 + (m - 6142) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_310 (m : ℕ) (h1 : 6152 ≤ m) (h2 : m < 6162) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_310 (m - 6152) (List.mem_range.2 (by omega))
  rw [show 6152 + (m - 6152) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_311 (m : ℕ) (h1 : 6162 ≤ m) (h2 : m < 6172) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_311 (m - 6162) (List.mem_range.2 (by omega))
  rw [show 6162 + (m - 6162) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_312 (m : ℕ) (h1 : 6172 ≤ m) (h2 : m < 6182) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_312 (m - 6172) (List.mem_range.2 (by omega))
  rw [show 6172 + (m - 6172) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_313 (m : ℕ) (h1 : 6182 ≤ m) (h2 : m < 6192) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_313 (m - 6182) (List.mem_range.2 (by omega))
  rw [show 6182 + (m - 6182) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_314 (m : ℕ) (h1 : 6192 ≤ m) (h2 : m < 6202) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_314 (m - 6192) (List.mem_range.2 (by omega))
  rw [show 6192 + (m - 6192) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_315 (m : ℕ) (h1 : 6202 ≤ m) (h2 : m < 6212) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_315 (m - 6202) (List.mem_range.2 (by omega))
  rw [show 6202 + (m - 6202) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_316 (m : ℕ) (h1 : 6212 ≤ m) (h2 : m < 6222) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_316 (m - 6212) (List.mem_range.2 (by omega))
  rw [show 6212 + (m - 6212) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_317 (m : ℕ) (h1 : 6222 ≤ m) (h2 : m < 6232) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_317 (m - 6222) (List.mem_range.2 (by omega))
  rw [show 6222 + (m - 6222) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_318 (m : ℕ) (h1 : 6232 ≤ m) (h2 : m < 6242) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_318 (m - 6232) (List.mem_range.2 (by omega))
  rw [show 6232 + (m - 6232) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_319 (m : ℕ) (h1 : 6242 ≤ m) (h2 : m < 6252) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_319 (m - 6242) (List.mem_range.2 (by omega))
  rw [show 6242 + (m - 6242) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_320 (m : ℕ) (h1 : 6252 ≤ m) (h2 : m < 6262) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_320 (m - 6252) (List.mem_range.2 (by omega))
  rw [show 6252 + (m - 6252) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_321 (m : ℕ) (h1 : 6262 ≤ m) (h2 : m < 6272) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_321 (m - 6262) (List.mem_range.2 (by omega))
  rw [show 6262 + (m - 6262) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_322 (m : ℕ) (h1 : 6272 ≤ m) (h2 : m < 6282) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_322 (m - 6272) (List.mem_range.2 (by omega))
  rw [show 6272 + (m - 6272) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_323 (m : ℕ) (h1 : 6282 ≤ m) (h2 : m < 6292) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_323 (m - 6282) (List.mem_range.2 (by omega))
  rw [show 6282 + (m - 6282) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_324 (m : ℕ) (h1 : 6292 ≤ m) (h2 : m < 6302) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_324 (m - 6292) (List.mem_range.2 (by omega))
  rw [show 6292 + (m - 6292) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_325 (m : ℕ) (h1 : 6302 ≤ m) (h2 : m < 6312) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_325 (m - 6302) (List.mem_range.2 (by omega))
  rw [show 6302 + (m - 6302) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_326 (m : ℕ) (h1 : 6312 ≤ m) (h2 : m < 6322) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_326 (m - 6312) (List.mem_range.2 (by omega))
  rw [show 6312 + (m - 6312) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_327 (m : ℕ) (h1 : 6322 ≤ m) (h2 : m < 6332) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_327 (m - 6322) (List.mem_range.2 (by omega))
  rw [show 6322 + (m - 6322) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_328 (m : ℕ) (h1 : 6332 ≤ m) (h2 : m < 6342) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_328 (m - 6332) (List.mem_range.2 (by omega))
  rw [show 6332 + (m - 6332) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_329 (m : ℕ) (h1 : 6342 ≤ m) (h2 : m < 6352) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_329 (m - 6342) (List.mem_range.2 (by omega))
  rw [show 6342 + (m - 6342) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_330 (m : ℕ) (h1 : 6352 ≤ m) (h2 : m < 6362) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_330 (m - 6352) (List.mem_range.2 (by omega))
  rw [show 6352 + (m - 6352) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_331 (m : ℕ) (h1 : 6362 ≤ m) (h2 : m < 6372) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_331 (m - 6362) (List.mem_range.2 (by omega))
  rw [show 6362 + (m - 6362) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_332 (m : ℕ) (h1 : 6372 ≤ m) (h2 : m < 6382) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_332 (m - 6372) (List.mem_range.2 (by omega))
  rw [show 6372 + (m - 6372) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_333 (m : ℕ) (h1 : 6382 ≤ m) (h2 : m < 6392) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_333 (m - 6382) (List.mem_range.2 (by omega))
  rw [show 6382 + (m - 6382) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_334 (m : ℕ) (h1 : 6392 ≤ m) (h2 : m < 6402) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_334 (m - 6392) (List.mem_range.2 (by omega))
  rw [show 6392 + (m - 6392) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_335 (m : ℕ) (h1 : 6402 ≤ m) (h2 : m < 6412) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_335 (m - 6402) (List.mem_range.2 (by omega))
  rw [show 6402 + (m - 6402) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_336 (m : ℕ) (h1 : 6412 ≤ m) (h2 : m < 6422) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_336 (m - 6412) (List.mem_range.2 (by omega))
  rw [show 6412 + (m - 6412) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_337 (m : ℕ) (h1 : 6422 ≤ m) (h2 : m < 6432) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_337 (m - 6422) (List.mem_range.2 (by omega))
  rw [show 6422 + (m - 6422) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_338 (m : ℕ) (h1 : 6432 ≤ m) (h2 : m < 6442) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_338 (m - 6432) (List.mem_range.2 (by omega))
  rw [show 6432 + (m - 6432) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_339 (m : ℕ) (h1 : 6442 ≤ m) (h2 : m < 6452) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_339 (m - 6442) (List.mem_range.2 (by omega))
  rw [show 6442 + (m - 6442) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_340 (m : ℕ) (h1 : 6452 ≤ m) (h2 : m < 6462) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_340 (m - 6452) (List.mem_range.2 (by omega))
  rw [show 6452 + (m - 6452) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_341 (m : ℕ) (h1 : 6462 ≤ m) (h2 : m < 6472) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_341 (m - 6462) (List.mem_range.2 (by omega))
  rw [show 6462 + (m - 6462) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_342 (m : ℕ) (h1 : 6472 ≤ m) (h2 : m < 6482) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_342 (m - 6472) (List.mem_range.2 (by omega))
  rw [show 6472 + (m - 6472) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_343 (m : ℕ) (h1 : 6482 ≤ m) (h2 : m < 6492) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_343 (m - 6482) (List.mem_range.2 (by omega))
  rw [show 6482 + (m - 6482) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_344 (m : ℕ) (h1 : 6492 ≤ m) (h2 : m < 6502) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_344 (m - 6492) (List.mem_range.2 (by omega))
  rw [show 6492 + (m - 6492) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_345 (m : ℕ) (h1 : 6502 ≤ m) (h2 : m < 6512) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_345 (m - 6502) (List.mem_range.2 (by omega))
  rw [show 6502 + (m - 6502) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_346 (m : ℕ) (h1 : 6512 ≤ m) (h2 : m < 6522) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_346 (m - 6512) (List.mem_range.2 (by omega))
  rw [show 6512 + (m - 6512) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_347 (m : ℕ) (h1 : 6522 ≤ m) (h2 : m < 6532) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_347 (m - 6522) (List.mem_range.2 (by omega))
  rw [show 6522 + (m - 6522) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_348 (m : ℕ) (h1 : 6532 ≤ m) (h2 : m < 6542) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_348 (m - 6532) (List.mem_range.2 (by omega))
  rw [show 6532 + (m - 6532) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_349 (m : ℕ) (h1 : 6542 ≤ m) (h2 : m < 6552) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_349 (m - 6542) (List.mem_range.2 (by omega))
  rw [show 6542 + (m - 6542) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_350 (m : ℕ) (h1 : 6552 ≤ m) (h2 : m < 6562) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_350 (m - 6552) (List.mem_range.2 (by omega))
  rw [show 6552 + (m - 6552) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_351 (m : ℕ) (h1 : 6562 ≤ m) (h2 : m < 6572) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_351 (m - 6562) (List.mem_range.2 (by omega))
  rw [show 6562 + (m - 6562) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_352 (m : ℕ) (h1 : 6572 ≤ m) (h2 : m < 6582) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_352 (m - 6572) (List.mem_range.2 (by omega))
  rw [show 6572 + (m - 6572) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_353 (m : ℕ) (h1 : 6582 ≤ m) (h2 : m < 6592) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_353 (m - 6582) (List.mem_range.2 (by omega))
  rw [show 6582 + (m - 6582) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_354 (m : ℕ) (h1 : 6592 ≤ m) (h2 : m < 6602) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_354 (m - 6592) (List.mem_range.2 (by omega))
  rw [show 6592 + (m - 6592) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_355 (m : ℕ) (h1 : 6602 ≤ m) (h2 : m < 6612) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_355 (m - 6602) (List.mem_range.2 (by omega))
  rw [show 6602 + (m - 6602) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_356 (m : ℕ) (h1 : 6612 ≤ m) (h2 : m < 6622) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_356 (m - 6612) (List.mem_range.2 (by omega))
  rw [show 6612 + (m - 6612) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_357 (m : ℕ) (h1 : 6622 ≤ m) (h2 : m < 6631) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_357 (m - 6622) (List.mem_range.2 (by omega))
  rw [show 6622 + (m - 6622) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_358 (m : ℕ) (h1 : 6631 ≤ m) (h2 : m < 6640) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_358 (m - 6631) (List.mem_range.2 (by omega))
  rw [show 6631 + (m - 6631) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_359 (m : ℕ) (h1 : 6640 ≤ m) (h2 : m < 6649) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_359 (m - 6640) (List.mem_range.2 (by omega))
  rw [show 6640 + (m - 6640) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_360 (m : ℕ) (h1 : 6649 ≤ m) (h2 : m < 6658) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_360 (m - 6649) (List.mem_range.2 (by omega))
  rw [show 6649 + (m - 6649) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_361 (m : ℕ) (h1 : 6658 ≤ m) (h2 : m < 6667) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_361 (m - 6658) (List.mem_range.2 (by omega))
  rw [show 6658 + (m - 6658) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_362 (m : ℕ) (h1 : 6667 ≤ m) (h2 : m < 6676) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_362 (m - 6667) (List.mem_range.2 (by omega))
  rw [show 6667 + (m - 6667) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_363 (m : ℕ) (h1 : 6676 ≤ m) (h2 : m < 6685) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_363 (m - 6676) (List.mem_range.2 (by omega))
  rw [show 6676 + (m - 6676) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_364 (m : ℕ) (h1 : 6685 ≤ m) (h2 : m < 6694) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_364 (m - 6685) (List.mem_range.2 (by omega))
  rw [show 6685 + (m - 6685) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_365 (m : ℕ) (h1 : 6694 ≤ m) (h2 : m < 6703) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_365 (m - 6694) (List.mem_range.2 (by omega))
  rw [show 6694 + (m - 6694) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_366 (m : ℕ) (h1 : 6703 ≤ m) (h2 : m < 6712) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_366 (m - 6703) (List.mem_range.2 (by omega))
  rw [show 6703 + (m - 6703) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_367 (m : ℕ) (h1 : 6712 ≤ m) (h2 : m < 6721) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_367 (m - 6712) (List.mem_range.2 (by omega))
  rw [show 6712 + (m - 6712) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_368 (m : ℕ) (h1 : 6721 ≤ m) (h2 : m < 6730) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_368 (m - 6721) (List.mem_range.2 (by omega))
  rw [show 6721 + (m - 6721) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_369 (m : ℕ) (h1 : 6730 ≤ m) (h2 : m < 6739) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_369 (m - 6730) (List.mem_range.2 (by omega))
  rw [show 6730 + (m - 6730) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_370 (m : ℕ) (h1 : 6739 ≤ m) (h2 : m < 6748) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_370 (m - 6739) (List.mem_range.2 (by omega))
  rw [show 6739 + (m - 6739) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_371 (m : ℕ) (h1 : 6748 ≤ m) (h2 : m < 6757) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_371 (m - 6748) (List.mem_range.2 (by omega))
  rw [show 6748 + (m - 6748) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_372 (m : ℕ) (h1 : 6757 ≤ m) (h2 : m < 6766) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_372 (m - 6757) (List.mem_range.2 (by omega))
  rw [show 6757 + (m - 6757) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_373 (m : ℕ) (h1 : 6766 ≤ m) (h2 : m < 6775) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_373 (m - 6766) (List.mem_range.2 (by omega))
  rw [show 6766 + (m - 6766) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_374 (m : ℕ) (h1 : 6775 ≤ m) (h2 : m < 6784) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_374 (m - 6775) (List.mem_range.2 (by omega))
  rw [show 6775 + (m - 6775) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_375 (m : ℕ) (h1 : 6784 ≤ m) (h2 : m < 6793) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_375 (m - 6784) (List.mem_range.2 (by omega))
  rw [show 6784 + (m - 6784) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_376 (m : ℕ) (h1 : 6793 ≤ m) (h2 : m < 6802) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_376 (m - 6793) (List.mem_range.2 (by omega))
  rw [show 6793 + (m - 6793) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_377 (m : ℕ) (h1 : 6802 ≤ m) (h2 : m < 6811) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_377 (m - 6802) (List.mem_range.2 (by omega))
  rw [show 6802 + (m - 6802) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_378 (m : ℕ) (h1 : 6811 ≤ m) (h2 : m < 6820) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_378 (m - 6811) (List.mem_range.2 (by omega))
  rw [show 6811 + (m - 6811) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_379 (m : ℕ) (h1 : 6820 ≤ m) (h2 : m < 6829) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_379 (m - 6820) (List.mem_range.2 (by omega))
  rw [show 6820 + (m - 6820) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_380 (m : ℕ) (h1 : 6829 ≤ m) (h2 : m < 6838) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_380 (m - 6829) (List.mem_range.2 (by omega))
  rw [show 6829 + (m - 6829) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_381 (m : ℕ) (h1 : 6838 ≤ m) (h2 : m < 6847) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_381 (m - 6838) (List.mem_range.2 (by omega))
  rw [show 6838 + (m - 6838) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_382 (m : ℕ) (h1 : 6847 ≤ m) (h2 : m < 6856) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_382 (m - 6847) (List.mem_range.2 (by omega))
  rw [show 6847 + (m - 6847) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_383 (m : ℕ) (h1 : 6856 ≤ m) (h2 : m < 6865) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_383 (m - 6856) (List.mem_range.2 (by omega))
  rw [show 6856 + (m - 6856) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_384 (m : ℕ) (h1 : 6865 ≤ m) (h2 : m < 6874) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_384 (m - 6865) (List.mem_range.2 (by omega))
  rw [show 6865 + (m - 6865) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_385 (m : ℕ) (h1 : 6874 ≤ m) (h2 : m < 6883) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_385 (m - 6874) (List.mem_range.2 (by omega))
  rw [show 6874 + (m - 6874) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_386 (m : ℕ) (h1 : 6883 ≤ m) (h2 : m < 6892) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_386 (m - 6883) (List.mem_range.2 (by omega))
  rw [show 6883 + (m - 6883) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_387 (m : ℕ) (h1 : 6892 ≤ m) (h2 : m < 6901) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_387 (m - 6892) (List.mem_range.2 (by omega))
  rw [show 6892 + (m - 6892) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_388 (m : ℕ) (h1 : 6901 ≤ m) (h2 : m < 6910) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_388 (m - 6901) (List.mem_range.2 (by omega))
  rw [show 6901 + (m - 6901) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_389 (m : ℕ) (h1 : 6910 ≤ m) (h2 : m < 6919) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_389 (m - 6910) (List.mem_range.2 (by omega))
  rw [show 6910 + (m - 6910) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_390 (m : ℕ) (h1 : 6919 ≤ m) (h2 : m < 6928) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_390 (m - 6919) (List.mem_range.2 (by omega))
  rw [show 6919 + (m - 6919) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_391 (m : ℕ) (h1 : 6928 ≤ m) (h2 : m < 6937) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_391 (m - 6928) (List.mem_range.2 (by omega))
  rw [show 6928 + (m - 6928) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_392 (m : ℕ) (h1 : 6937 ≤ m) (h2 : m < 6946) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_392 (m - 6937) (List.mem_range.2 (by omega))
  rw [show 6937 + (m - 6937) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_393 (m : ℕ) (h1 : 6946 ≤ m) (h2 : m < 6955) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_393 (m - 6946) (List.mem_range.2 (by omega))
  rw [show 6946 + (m - 6946) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_394 (m : ℕ) (h1 : 6955 ≤ m) (h2 : m < 6964) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_394 (m - 6955) (List.mem_range.2 (by omega))
  rw [show 6955 + (m - 6955) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_395 (m : ℕ) (h1 : 6964 ≤ m) (h2 : m < 6973) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_395 (m - 6964) (List.mem_range.2 (by omega))
  rw [show 6964 + (m - 6964) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_396 (m : ℕ) (h1 : 6973 ≤ m) (h2 : m < 6982) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_396 (m - 6973) (List.mem_range.2 (by omega))
  rw [show 6973 + (m - 6973) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_397 (m : ℕ) (h1 : 6982 ≤ m) (h2 : m < 6991) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_397 (m - 6982) (List.mem_range.2 (by omega))
  rw [show 6982 + (m - 6982) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_398 (m : ℕ) (h1 : 6991 ≤ m) (h2 : m < 7000) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_398 (m - 6991) (List.mem_range.2 (by omega))
  rw [show 6991 + (m - 6991) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_399 (m : ℕ) (h1 : 7000 ≤ m) (h2 : m < 7009) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_399 (m - 7000) (List.mem_range.2 (by omega))
  rw [show 7000 + (m - 7000) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_400 (m : ℕ) (h1 : 7009 ≤ m) (h2 : m < 7018) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_400 (m - 7009) (List.mem_range.2 (by omega))
  rw [show 7009 + (m - 7009) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_401 (m : ℕ) (h1 : 7018 ≤ m) (h2 : m < 7027) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_401 (m - 7018) (List.mem_range.2 (by omega))
  rw [show 7018 + (m - 7018) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_402 (m : ℕ) (h1 : 7027 ≤ m) (h2 : m < 7036) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_402 (m - 7027) (List.mem_range.2 (by omega))
  rw [show 7027 + (m - 7027) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_403 (m : ℕ) (h1 : 7036 ≤ m) (h2 : m < 7045) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_403 (m - 7036) (List.mem_range.2 (by omega))
  rw [show 7036 + (m - 7036) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_404 (m : ℕ) (h1 : 7045 ≤ m) (h2 : m < 7054) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_404 (m - 7045) (List.mem_range.2 (by omega))
  rw [show 7045 + (m - 7045) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_405 (m : ℕ) (h1 : 7054 ≤ m) (h2 : m < 7063) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_405 (m - 7054) (List.mem_range.2 (by omega))
  rw [show 7054 + (m - 7054) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_406 (m : ℕ) (h1 : 7063 ≤ m) (h2 : m < 7072) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_406 (m - 7063) (List.mem_range.2 (by omega))
  rw [show 7063 + (m - 7063) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_407 (m : ℕ) (h1 : 7072 ≤ m) (h2 : m < 7081) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_407 (m - 7072) (List.mem_range.2 (by omega))
  rw [show 7072 + (m - 7072) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_408 (m : ℕ) (h1 : 7081 ≤ m) (h2 : m < 7090) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_408 (m - 7081) (List.mem_range.2 (by omega))
  rw [show 7081 + (m - 7081) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_409 (m : ℕ) (h1 : 7090 ≤ m) (h2 : m < 7099) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_409 (m - 7090) (List.mem_range.2 (by omega))
  rw [show 7090 + (m - 7090) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_410 (m : ℕ) (h1 : 7099 ≤ m) (h2 : m < 7108) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_410 (m - 7099) (List.mem_range.2 (by omega))
  rw [show 7099 + (m - 7099) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_411 (m : ℕ) (h1 : 7108 ≤ m) (h2 : m < 7117) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_411 (m - 7108) (List.mem_range.2 (by omega))
  rw [show 7108 + (m - 7108) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_412 (m : ℕ) (h1 : 7117 ≤ m) (h2 : m < 7126) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_412 (m - 7117) (List.mem_range.2 (by omega))
  rw [show 7117 + (m - 7117) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_413 (m : ℕ) (h1 : 7126 ≤ m) (h2 : m < 7135) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_413 (m - 7126) (List.mem_range.2 (by omega))
  rw [show 7126 + (m - 7126) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_414 (m : ℕ) (h1 : 7135 ≤ m) (h2 : m < 7144) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_414 (m - 7135) (List.mem_range.2 (by omega))
  rw [show 7135 + (m - 7135) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_415 (m : ℕ) (h1 : 7144 ≤ m) (h2 : m < 7153) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_415 (m - 7144) (List.mem_range.2 (by omega))
  rw [show 7144 + (m - 7144) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_416 (m : ℕ) (h1 : 7153 ≤ m) (h2 : m < 7162) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_416 (m - 7153) (List.mem_range.2 (by omega))
  rw [show 7153 + (m - 7153) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_417 (m : ℕ) (h1 : 7162 ≤ m) (h2 : m < 7171) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_417 (m - 7162) (List.mem_range.2 (by omega))
  rw [show 7162 + (m - 7162) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_418 (m : ℕ) (h1 : 7171 ≤ m) (h2 : m < 7180) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_418 (m - 7171) (List.mem_range.2 (by omega))
  rw [show 7171 + (m - 7171) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_419 (m : ℕ) (h1 : 7180 ≤ m) (h2 : m < 7189) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_419 (m - 7180) (List.mem_range.2 (by omega))
  rw [show 7180 + (m - 7180) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_420 (m : ℕ) (h1 : 7189 ≤ m) (h2 : m < 7198) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_420 (m - 7189) (List.mem_range.2 (by omega))
  rw [show 7189 + (m - 7189) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_421 (m : ℕ) (h1 : 7198 ≤ m) (h2 : m < 7207) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_421 (m - 7198) (List.mem_range.2 (by omega))
  rw [show 7198 + (m - 7198) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_422 (m : ℕ) (h1 : 7207 ≤ m) (h2 : m < 7216) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_422 (m - 7207) (List.mem_range.2 (by omega))
  rw [show 7207 + (m - 7207) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_423 (m : ℕ) (h1 : 7216 ≤ m) (h2 : m < 7225) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_423 (m - 7216) (List.mem_range.2 (by omega))
  rw [show 7216 + (m - 7216) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_424 (m : ℕ) (h1 : 7225 ≤ m) (h2 : m < 7234) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_424 (m - 7225) (List.mem_range.2 (by omega))
  rw [show 7225 + (m - 7225) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_425 (m : ℕ) (h1 : 7234 ≤ m) (h2 : m < 7243) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_425 (m - 7234) (List.mem_range.2 (by omega))
  rw [show 7234 + (m - 7234) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_426 (m : ℕ) (h1 : 7243 ≤ m) (h2 : m < 7252) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_426 (m - 7243) (List.mem_range.2 (by omega))
  rw [show 7243 + (m - 7243) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_427 (m : ℕ) (h1 : 7252 ≤ m) (h2 : m < 7261) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_427 (m - 7252) (List.mem_range.2 (by omega))
  rw [show 7252 + (m - 7252) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_428 (m : ℕ) (h1 : 7261 ≤ m) (h2 : m < 7270) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_428 (m - 7261) (List.mem_range.2 (by omega))
  rw [show 7261 + (m - 7261) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_429 (m : ℕ) (h1 : 7270 ≤ m) (h2 : m < 7279) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_429 (m - 7270) (List.mem_range.2 (by omega))
  rw [show 7270 + (m - 7270) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_430 (m : ℕ) (h1 : 7279 ≤ m) (h2 : m < 7288) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_430 (m - 7279) (List.mem_range.2 (by omega))
  rw [show 7279 + (m - 7279) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_431 (m : ℕ) (h1 : 7288 ≤ m) (h2 : m < 7297) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_431 (m - 7288) (List.mem_range.2 (by omega))
  rw [show 7288 + (m - 7288) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_432 (m : ℕ) (h1 : 7297 ≤ m) (h2 : m < 7306) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_432 (m - 7297) (List.mem_range.2 (by omega))
  rw [show 7297 + (m - 7297) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_433 (m : ℕ) (h1 : 7306 ≤ m) (h2 : m < 7315) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_433 (m - 7306) (List.mem_range.2 (by omega))
  rw [show 7306 + (m - 7306) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_434 (m : ℕ) (h1 : 7315 ≤ m) (h2 : m < 7324) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_434 (m - 7315) (List.mem_range.2 (by omega))
  rw [show 7315 + (m - 7315) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_435 (m : ℕ) (h1 : 7324 ≤ m) (h2 : m < 7333) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_435 (m - 7324) (List.mem_range.2 (by omega))
  rw [show 7324 + (m - 7324) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_436 (m : ℕ) (h1 : 7333 ≤ m) (h2 : m < 7342) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_436 (m - 7333) (List.mem_range.2 (by omega))
  rw [show 7333 + (m - 7333) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_437 (m : ℕ) (h1 : 7342 ≤ m) (h2 : m < 7351) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_437 (m - 7342) (List.mem_range.2 (by omega))
  rw [show 7342 + (m - 7342) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_438 (m : ℕ) (h1 : 7351 ≤ m) (h2 : m < 7360) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_438 (m - 7351) (List.mem_range.2 (by omega))
  rw [show 7351 + (m - 7351) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_439 (m : ℕ) (h1 : 7360 ≤ m) (h2 : m < 7369) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_439 (m - 7360) (List.mem_range.2 (by omega))
  rw [show 7360 + (m - 7360) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_440 (m : ℕ) (h1 : 7369 ≤ m) (h2 : m < 7378) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_440 (m - 7369) (List.mem_range.2 (by omega))
  rw [show 7369 + (m - 7369) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_441 (m : ℕ) (h1 : 7378 ≤ m) (h2 : m < 7387) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_441 (m - 7378) (List.mem_range.2 (by omega))
  rw [show 7378 + (m - 7378) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_442 (m : ℕ) (h1 : 7387 ≤ m) (h2 : m < 7396) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_442 (m - 7387) (List.mem_range.2 (by omega))
  rw [show 7387 + (m - 7387) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_443 (m : ℕ) (h1 : 7396 ≤ m) (h2 : m < 7405) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_443 (m - 7396) (List.mem_range.2 (by omega))
  rw [show 7396 + (m - 7396) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_444 (m : ℕ) (h1 : 7405 ≤ m) (h2 : m < 7414) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_444 (m - 7405) (List.mem_range.2 (by omega))
  rw [show 7405 + (m - 7405) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_445 (m : ℕ) (h1 : 7414 ≤ m) (h2 : m < 7423) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_445 (m - 7414) (List.mem_range.2 (by omega))
  rw [show 7414 + (m - 7414) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_446 (m : ℕ) (h1 : 7423 ≤ m) (h2 : m < 7432) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_446 (m - 7423) (List.mem_range.2 (by omega))
  rw [show 7423 + (m - 7423) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_447 (m : ℕ) (h1 : 7432 ≤ m) (h2 : m < 7441) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_447 (m - 7432) (List.mem_range.2 (by omega))
  rw [show 7432 + (m - 7432) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_448 (m : ℕ) (h1 : 7441 ≤ m) (h2 : m < 7450) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_448 (m - 7441) (List.mem_range.2 (by omega))
  rw [show 7441 + (m - 7441) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_449 (m : ℕ) (h1 : 7450 ≤ m) (h2 : m < 7458) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_449 (m - 7450) (List.mem_range.2 (by omega))
  rw [show 7450 + (m - 7450) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_450 (m : ℕ) (h1 : 7458 ≤ m) (h2 : m < 7466) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_450 (m - 7458) (List.mem_range.2 (by omega))
  rw [show 7458 + (m - 7458) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_451 (m : ℕ) (h1 : 7466 ≤ m) (h2 : m < 7474) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_451 (m - 7466) (List.mem_range.2 (by omega))
  rw [show 7466 + (m - 7466) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_452 (m : ℕ) (h1 : 7474 ≤ m) (h2 : m < 7482) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_452 (m - 7474) (List.mem_range.2 (by omega))
  rw [show 7474 + (m - 7474) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_453 (m : ℕ) (h1 : 7482 ≤ m) (h2 : m < 7490) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_453 (m - 7482) (List.mem_range.2 (by omega))
  rw [show 7482 + (m - 7482) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_454 (m : ℕ) (h1 : 7490 ≤ m) (h2 : m < 7498) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_454 (m - 7490) (List.mem_range.2 (by omega))
  rw [show 7490 + (m - 7490) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_455 (m : ℕ) (h1 : 7498 ≤ m) (h2 : m < 7506) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_455 (m - 7498) (List.mem_range.2 (by omega))
  rw [show 7498 + (m - 7498) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_456 (m : ℕ) (h1 : 7506 ≤ m) (h2 : m < 7514) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_456 (m - 7506) (List.mem_range.2 (by omega))
  rw [show 7506 + (m - 7506) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_457 (m : ℕ) (h1 : 7514 ≤ m) (h2 : m < 7522) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_457 (m - 7514) (List.mem_range.2 (by omega))
  rw [show 7514 + (m - 7514) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_458 (m : ℕ) (h1 : 7522 ≤ m) (h2 : m < 7530) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_458 (m - 7522) (List.mem_range.2 (by omega))
  rw [show 7522 + (m - 7522) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_459 (m : ℕ) (h1 : 7530 ≤ m) (h2 : m < 7538) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_459 (m - 7530) (List.mem_range.2 (by omega))
  rw [show 7530 + (m - 7530) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_460 (m : ℕ) (h1 : 7538 ≤ m) (h2 : m < 7546) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_460 (m - 7538) (List.mem_range.2 (by omega))
  rw [show 7538 + (m - 7538) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_461 (m : ℕ) (h1 : 7546 ≤ m) (h2 : m < 7554) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_461 (m - 7546) (List.mem_range.2 (by omega))
  rw [show 7546 + (m - 7546) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_462 (m : ℕ) (h1 : 7554 ≤ m) (h2 : m < 7562) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_462 (m - 7554) (List.mem_range.2 (by omega))
  rw [show 7554 + (m - 7554) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_463 (m : ℕ) (h1 : 7562 ≤ m) (h2 : m < 7570) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_463 (m - 7562) (List.mem_range.2 (by omega))
  rw [show 7562 + (m - 7562) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_464 (m : ℕ) (h1 : 7570 ≤ m) (h2 : m < 7578) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_464 (m - 7570) (List.mem_range.2 (by omega))
  rw [show 7570 + (m - 7570) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_465 (m : ℕ) (h1 : 7578 ≤ m) (h2 : m < 7586) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_465 (m - 7578) (List.mem_range.2 (by omega))
  rw [show 7578 + (m - 7578) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_0_466 (m : ℕ) (h1 : 7586 ≤ m) (h2 : m < 7588) : phiT m = phiK m := by
  have h := List.all_eq_true.1 phiChk_466 (m - 7586) (List.mem_range.2 (by omega))
  rw [show 7586 + (m - 7586) = m by omega] at h
  exact beq_iff_eq.1 h

theorem phiEq_1_0 (m : ℕ) (h1 : 0 ≤ m) (h2 : m < 1342) : phiT m = phiK m := by
  by_cases h : m < 301
  · exact phiEq_0_0 m (by omega) h
  by_cases h : m < 444
  · exact phiEq_0_1 m (by omega) h
  by_cases h : m < 554
  · exact phiEq_0_2 m (by omega) h
  by_cases h : m < 647
  · exact phiEq_0_3 m (by omega) h
  by_cases h : m < 729
  · exact phiEq_0_4 m (by omega) h
  by_cases h : m < 803
  · exact phiEq_0_5 m (by omega) h
  by_cases h : m < 871
  · exact phiEq_0_6 m (by omega) h
  by_cases h : m < 935
  · exact phiEq_0_7 m (by omega) h
  by_cases h : m < 995
  · exact phiEq_0_8 m (by omega) h
  by_cases h : m < 1051
  · exact phiEq_0_9 m (by omega) h
  by_cases h : m < 1105
  · exact phiEq_0_10 m (by omega) h
  by_cases h : m < 1156
  · exact phiEq_0_11 m (by omega) h
  by_cases h : m < 1205
  · exact phiEq_0_12 m (by omega) h
  by_cases h : m < 1252
  · exact phiEq_0_13 m (by omega) h
  by_cases h : m < 1298
  · exact phiEq_0_14 m (by omega) h
  exact phiEq_0_15 m (by omega) h2

theorem phiEq_1_1 (m : ℕ) (h1 : 1342 ≤ m) (h2 : m < 1923) : phiT m = phiK m := by
  by_cases h : m < 1385
  · exact phiEq_0_16 m (by omega) h
  by_cases h : m < 1427
  · exact phiEq_0_17 m (by omega) h
  by_cases h : m < 1468
  · exact phiEq_0_18 m (by omega) h
  by_cases h : m < 1508
  · exact phiEq_0_19 m (by omega) h
  by_cases h : m < 1547
  · exact phiEq_0_20 m (by omega) h
  by_cases h : m < 1585
  · exact phiEq_0_21 m (by omega) h
  by_cases h : m < 1622
  · exact phiEq_0_22 m (by omega) h
  by_cases h : m < 1658
  · exact phiEq_0_23 m (by omega) h
  by_cases h : m < 1693
  · exact phiEq_0_24 m (by omega) h
  by_cases h : m < 1728
  · exact phiEq_0_25 m (by omega) h
  by_cases h : m < 1762
  · exact phiEq_0_26 m (by omega) h
  by_cases h : m < 1795
  · exact phiEq_0_27 m (by omega) h
  by_cases h : m < 1828
  · exact phiEq_0_28 m (by omega) h
  by_cases h : m < 1860
  · exact phiEq_0_29 m (by omega) h
  by_cases h : m < 1892
  · exact phiEq_0_30 m (by omega) h
  exact phiEq_0_31 m (by omega) h2

theorem phiEq_1_2 (m : ℕ) (h1 : 1923 ≤ m) (h2 : m < 2369) : phiT m = phiK m := by
  by_cases h : m < 1954
  · exact phiEq_0_32 m (by omega) h
  by_cases h : m < 1984
  · exact phiEq_0_33 m (by omega) h
  by_cases h : m < 2014
  · exact phiEq_0_34 m (by omega) h
  by_cases h : m < 2043
  · exact phiEq_0_35 m (by omega) h
  by_cases h : m < 2072
  · exact phiEq_0_36 m (by omega) h
  by_cases h : m < 2101
  · exact phiEq_0_37 m (by omega) h
  by_cases h : m < 2129
  · exact phiEq_0_38 m (by omega) h
  by_cases h : m < 2157
  · exact phiEq_0_39 m (by omega) h
  by_cases h : m < 2185
  · exact phiEq_0_40 m (by omega) h
  by_cases h : m < 2212
  · exact phiEq_0_41 m (by omega) h
  by_cases h : m < 2239
  · exact phiEq_0_42 m (by omega) h
  by_cases h : m < 2266
  · exact phiEq_0_43 m (by omega) h
  by_cases h : m < 2292
  · exact phiEq_0_44 m (by omega) h
  by_cases h : m < 2318
  · exact phiEq_0_45 m (by omega) h
  by_cases h : m < 2344
  · exact phiEq_0_46 m (by omega) h
  exact phiEq_0_47 m (by omega) h2

theorem phiEq_1_3 (m : ℕ) (h1 : 2369 ≤ m) (h2 : m < 2745) : phiT m = phiK m := by
  by_cases h : m < 2394
  · exact phiEq_0_48 m (by omega) h
  by_cases h : m < 2419
  · exact phiEq_0_49 m (by omega) h
  by_cases h : m < 2444
  · exact phiEq_0_50 m (by omega) h
  by_cases h : m < 2468
  · exact phiEq_0_51 m (by omega) h
  by_cases h : m < 2492
  · exact phiEq_0_52 m (by omega) h
  by_cases h : m < 2516
  · exact phiEq_0_53 m (by omega) h
  by_cases h : m < 2540
  · exact phiEq_0_54 m (by omega) h
  by_cases h : m < 2564
  · exact phiEq_0_55 m (by omega) h
  by_cases h : m < 2587
  · exact phiEq_0_56 m (by omega) h
  by_cases h : m < 2610
  · exact phiEq_0_57 m (by omega) h
  by_cases h : m < 2633
  · exact phiEq_0_58 m (by omega) h
  by_cases h : m < 2656
  · exact phiEq_0_59 m (by omega) h
  by_cases h : m < 2679
  · exact phiEq_0_60 m (by omega) h
  by_cases h : m < 2701
  · exact phiEq_0_61 m (by omega) h
  by_cases h : m < 2723
  · exact phiEq_0_62 m (by omega) h
  exact phiEq_0_63 m (by omega) h2

theorem phiEq_1_4 (m : ℕ) (h1 : 2745 ≤ m) (h2 : m < 3078) : phiT m = phiK m := by
  by_cases h : m < 2767
  · exact phiEq_0_64 m (by omega) h
  by_cases h : m < 2789
  · exact phiEq_0_65 m (by omega) h
  by_cases h : m < 2811
  · exact phiEq_0_66 m (by omega) h
  by_cases h : m < 2832
  · exact phiEq_0_67 m (by omega) h
  by_cases h : m < 2853
  · exact phiEq_0_68 m (by omega) h
  by_cases h : m < 2874
  · exact phiEq_0_69 m (by omega) h
  by_cases h : m < 2895
  · exact phiEq_0_70 m (by omega) h
  by_cases h : m < 2916
  · exact phiEq_0_71 m (by omega) h
  by_cases h : m < 2937
  · exact phiEq_0_72 m (by omega) h
  by_cases h : m < 2958
  · exact phiEq_0_73 m (by omega) h
  by_cases h : m < 2978
  · exact phiEq_0_74 m (by omega) h
  by_cases h : m < 2998
  · exact phiEq_0_75 m (by omega) h
  by_cases h : m < 3018
  · exact phiEq_0_76 m (by omega) h
  by_cases h : m < 3038
  · exact phiEq_0_77 m (by omega) h
  by_cases h : m < 3058
  · exact phiEq_0_78 m (by omega) h
  exact phiEq_0_79 m (by omega) h2

theorem phiEq_1_5 (m : ℕ) (h1 : 3078 ≤ m) (h2 : m < 3379) : phiT m = phiK m := by
  by_cases h : m < 3098
  · exact phiEq_0_80 m (by omega) h
  by_cases h : m < 3118
  · exact phiEq_0_81 m (by omega) h
  by_cases h : m < 3137
  · exact phiEq_0_82 m (by omega) h
  by_cases h : m < 3156
  · exact phiEq_0_83 m (by omega) h
  by_cases h : m < 3175
  · exact phiEq_0_84 m (by omega) h
  by_cases h : m < 3194
  · exact phiEq_0_85 m (by omega) h
  by_cases h : m < 3213
  · exact phiEq_0_86 m (by omega) h
  by_cases h : m < 3232
  · exact phiEq_0_87 m (by omega) h
  by_cases h : m < 3251
  · exact phiEq_0_88 m (by omega) h
  by_cases h : m < 3270
  · exact phiEq_0_89 m (by omega) h
  by_cases h : m < 3289
  · exact phiEq_0_90 m (by omega) h
  by_cases h : m < 3307
  · exact phiEq_0_91 m (by omega) h
  by_cases h : m < 3325
  · exact phiEq_0_92 m (by omega) h
  by_cases h : m < 3343
  · exact phiEq_0_93 m (by omega) h
  by_cases h : m < 3361
  · exact phiEq_0_94 m (by omega) h
  exact phiEq_0_95 m (by omega) h2

theorem phiEq_1_6 (m : ℕ) (h1 : 3379 ≤ m) (h2 : m < 3657) : phiT m = phiK m := by
  by_cases h : m < 3397
  · exact phiEq_0_96 m (by omega) h
  by_cases h : m < 3415
  · exact phiEq_0_97 m (by omega) h
  by_cases h : m < 3433
  · exact phiEq_0_98 m (by omega) h
  by_cases h : m < 3451
  · exact phiEq_0_99 m (by omega) h
  by_cases h : m < 3469
  · exact phiEq_0_100 m (by omega) h
  by_cases h : m < 3487
  · exact phiEq_0_101 m (by omega) h
  by_cases h : m < 3504
  · exact phiEq_0_102 m (by omega) h
  by_cases h : m < 3521
  · exact phiEq_0_103 m (by omega) h
  by_cases h : m < 3538
  · exact phiEq_0_104 m (by omega) h
  by_cases h : m < 3555
  · exact phiEq_0_105 m (by omega) h
  by_cases h : m < 3572
  · exact phiEq_0_106 m (by omega) h
  by_cases h : m < 3589
  · exact phiEq_0_107 m (by omega) h
  by_cases h : m < 3606
  · exact phiEq_0_108 m (by omega) h
  by_cases h : m < 3623
  · exact phiEq_0_109 m (by omega) h
  by_cases h : m < 3640
  · exact phiEq_0_110 m (by omega) h
  exact phiEq_0_111 m (by omega) h2

theorem phiEq_1_7 (m : ℕ) (h1 : 3657 ≤ m) (h2 : m < 3916) : phiT m = phiK m := by
  by_cases h : m < 3674
  · exact phiEq_0_112 m (by omega) h
  by_cases h : m < 3691
  · exact phiEq_0_113 m (by omega) h
  by_cases h : m < 3708
  · exact phiEq_0_114 m (by omega) h
  by_cases h : m < 3724
  · exact phiEq_0_115 m (by omega) h
  by_cases h : m < 3740
  · exact phiEq_0_116 m (by omega) h
  by_cases h : m < 3756
  · exact phiEq_0_117 m (by omega) h
  by_cases h : m < 3772
  · exact phiEq_0_118 m (by omega) h
  by_cases h : m < 3788
  · exact phiEq_0_119 m (by omega) h
  by_cases h : m < 3804
  · exact phiEq_0_120 m (by omega) h
  by_cases h : m < 3820
  · exact phiEq_0_121 m (by omega) h
  by_cases h : m < 3836
  · exact phiEq_0_122 m (by omega) h
  by_cases h : m < 3852
  · exact phiEq_0_123 m (by omega) h
  by_cases h : m < 3868
  · exact phiEq_0_124 m (by omega) h
  by_cases h : m < 3884
  · exact phiEq_0_125 m (by omega) h
  by_cases h : m < 3900
  · exact phiEq_0_126 m (by omega) h
  exact phiEq_0_127 m (by omega) h2

theorem phiEq_1_8 (m : ℕ) (h1 : 3916 ≤ m) (h2 : m < 4158) : phiT m = phiK m := by
  by_cases h : m < 3932
  · exact phiEq_0_128 m (by omega) h
  by_cases h : m < 3948
  · exact phiEq_0_129 m (by omega) h
  by_cases h : m < 3963
  · exact phiEq_0_130 m (by omega) h
  by_cases h : m < 3978
  · exact phiEq_0_131 m (by omega) h
  by_cases h : m < 3993
  · exact phiEq_0_132 m (by omega) h
  by_cases h : m < 4008
  · exact phiEq_0_133 m (by omega) h
  by_cases h : m < 4023
  · exact phiEq_0_134 m (by omega) h
  by_cases h : m < 4038
  · exact phiEq_0_135 m (by omega) h
  by_cases h : m < 4053
  · exact phiEq_0_136 m (by omega) h
  by_cases h : m < 4068
  · exact phiEq_0_137 m (by omega) h
  by_cases h : m < 4083
  · exact phiEq_0_138 m (by omega) h
  by_cases h : m < 4098
  · exact phiEq_0_139 m (by omega) h
  by_cases h : m < 4113
  · exact phiEq_0_140 m (by omega) h
  by_cases h : m < 4128
  · exact phiEq_0_141 m (by omega) h
  by_cases h : m < 4143
  · exact phiEq_0_142 m (by omega) h
  exact phiEq_0_143 m (by omega) h2

theorem phiEq_1_9 (m : ℕ) (h1 : 4158 ≤ m) (h2 : m < 4387) : phiT m = phiK m := by
  by_cases h : m < 4173
  · exact phiEq_0_144 m (by omega) h
  by_cases h : m < 4188
  · exact phiEq_0_145 m (by omega) h
  by_cases h : m < 4203
  · exact phiEq_0_146 m (by omega) h
  by_cases h : m < 4218
  · exact phiEq_0_147 m (by omega) h
  by_cases h : m < 4233
  · exact phiEq_0_148 m (by omega) h
  by_cases h : m < 4247
  · exact phiEq_0_149 m (by omega) h
  by_cases h : m < 4261
  · exact phiEq_0_150 m (by omega) h
  by_cases h : m < 4275
  · exact phiEq_0_151 m (by omega) h
  by_cases h : m < 4289
  · exact phiEq_0_152 m (by omega) h
  by_cases h : m < 4303
  · exact phiEq_0_153 m (by omega) h
  by_cases h : m < 4317
  · exact phiEq_0_154 m (by omega) h
  by_cases h : m < 4331
  · exact phiEq_0_155 m (by omega) h
  by_cases h : m < 4345
  · exact phiEq_0_156 m (by omega) h
  by_cases h : m < 4359
  · exact phiEq_0_157 m (by omega) h
  by_cases h : m < 4373
  · exact phiEq_0_158 m (by omega) h
  exact phiEq_0_159 m (by omega) h2

theorem phiEq_1_10 (m : ℕ) (h1 : 4387 ≤ m) (h2 : m < 4608) : phiT m = phiK m := by
  by_cases h : m < 4401
  · exact phiEq_0_160 m (by omega) h
  by_cases h : m < 4415
  · exact phiEq_0_161 m (by omega) h
  by_cases h : m < 4429
  · exact phiEq_0_162 m (by omega) h
  by_cases h : m < 4443
  · exact phiEq_0_163 m (by omega) h
  by_cases h : m < 4457
  · exact phiEq_0_164 m (by omega) h
  by_cases h : m < 4471
  · exact phiEq_0_165 m (by omega) h
  by_cases h : m < 4485
  · exact phiEq_0_166 m (by omega) h
  by_cases h : m < 4499
  · exact phiEq_0_167 m (by omega) h
  by_cases h : m < 4513
  · exact phiEq_0_168 m (by omega) h
  by_cases h : m < 4527
  · exact phiEq_0_169 m (by omega) h
  by_cases h : m < 4541
  · exact phiEq_0_170 m (by omega) h
  by_cases h : m < 4555
  · exact phiEq_0_171 m (by omega) h
  by_cases h : m < 4569
  · exact phiEq_0_172 m (by omega) h
  by_cases h : m < 4582
  · exact phiEq_0_173 m (by omega) h
  by_cases h : m < 4595
  · exact phiEq_0_174 m (by omega) h
  exact phiEq_0_175 m (by omega) h2

theorem phiEq_1_11 (m : ℕ) (h1 : 4608 ≤ m) (h2 : m < 4816) : phiT m = phiK m := by
  by_cases h : m < 4621
  · exact phiEq_0_176 m (by omega) h
  by_cases h : m < 4634
  · exact phiEq_0_177 m (by omega) h
  by_cases h : m < 4647
  · exact phiEq_0_178 m (by omega) h
  by_cases h : m < 4660
  · exact phiEq_0_179 m (by omega) h
  by_cases h : m < 4673
  · exact phiEq_0_180 m (by omega) h
  by_cases h : m < 4686
  · exact phiEq_0_181 m (by omega) h
  by_cases h : m < 4699
  · exact phiEq_0_182 m (by omega) h
  by_cases h : m < 4712
  · exact phiEq_0_183 m (by omega) h
  by_cases h : m < 4725
  · exact phiEq_0_184 m (by omega) h
  by_cases h : m < 4738
  · exact phiEq_0_185 m (by omega) h
  by_cases h : m < 4751
  · exact phiEq_0_186 m (by omega) h
  by_cases h : m < 4764
  · exact phiEq_0_187 m (by omega) h
  by_cases h : m < 4777
  · exact phiEq_0_188 m (by omega) h
  by_cases h : m < 4790
  · exact phiEq_0_189 m (by omega) h
  by_cases h : m < 4803
  · exact phiEq_0_190 m (by omega) h
  exact phiEq_0_191 m (by omega) h2

theorem phiEq_1_12 (m : ℕ) (h1 : 4816 ≤ m) (h2 : m < 5018) : phiT m = phiK m := by
  by_cases h : m < 4829
  · exact phiEq_0_192 m (by omega) h
  by_cases h : m < 4842
  · exact phiEq_0_193 m (by omega) h
  by_cases h : m < 4855
  · exact phiEq_0_194 m (by omega) h
  by_cases h : m < 4868
  · exact phiEq_0_195 m (by omega) h
  by_cases h : m < 4881
  · exact phiEq_0_196 m (by omega) h
  by_cases h : m < 4894
  · exact phiEq_0_197 m (by omega) h
  by_cases h : m < 4907
  · exact phiEq_0_198 m (by omega) h
  by_cases h : m < 4920
  · exact phiEq_0_199 m (by omega) h
  by_cases h : m < 4933
  · exact phiEq_0_200 m (by omega) h
  by_cases h : m < 4946
  · exact phiEq_0_201 m (by omega) h
  by_cases h : m < 4958
  · exact phiEq_0_202 m (by omega) h
  by_cases h : m < 4970
  · exact phiEq_0_203 m (by omega) h
  by_cases h : m < 4982
  · exact phiEq_0_204 m (by omega) h
  by_cases h : m < 4994
  · exact phiEq_0_205 m (by omega) h
  by_cases h : m < 5006
  · exact phiEq_0_206 m (by omega) h
  exact phiEq_0_207 m (by omega) h2

theorem phiEq_1_13 (m : ℕ) (h1 : 5018 ≤ m) (h2 : m < 5210) : phiT m = phiK m := by
  by_cases h : m < 5030
  · exact phiEq_0_208 m (by omega) h
  by_cases h : m < 5042
  · exact phiEq_0_209 m (by omega) h
  by_cases h : m < 5054
  · exact phiEq_0_210 m (by omega) h
  by_cases h : m < 5066
  · exact phiEq_0_211 m (by omega) h
  by_cases h : m < 5078
  · exact phiEq_0_212 m (by omega) h
  by_cases h : m < 5090
  · exact phiEq_0_213 m (by omega) h
  by_cases h : m < 5102
  · exact phiEq_0_214 m (by omega) h
  by_cases h : m < 5114
  · exact phiEq_0_215 m (by omega) h
  by_cases h : m < 5126
  · exact phiEq_0_216 m (by omega) h
  by_cases h : m < 5138
  · exact phiEq_0_217 m (by omega) h
  by_cases h : m < 5150
  · exact phiEq_0_218 m (by omega) h
  by_cases h : m < 5162
  · exact phiEq_0_219 m (by omega) h
  by_cases h : m < 5174
  · exact phiEq_0_220 m (by omega) h
  by_cases h : m < 5186
  · exact phiEq_0_221 m (by omega) h
  by_cases h : m < 5198
  · exact phiEq_0_222 m (by omega) h
  exact phiEq_0_223 m (by omega) h2

theorem phiEq_1_14 (m : ℕ) (h1 : 5210 ≤ m) (h2 : m < 5402) : phiT m = phiK m := by
  by_cases h : m < 5222
  · exact phiEq_0_224 m (by omega) h
  by_cases h : m < 5234
  · exact phiEq_0_225 m (by omega) h
  by_cases h : m < 5246
  · exact phiEq_0_226 m (by omega) h
  by_cases h : m < 5258
  · exact phiEq_0_227 m (by omega) h
  by_cases h : m < 5270
  · exact phiEq_0_228 m (by omega) h
  by_cases h : m < 5282
  · exact phiEq_0_229 m (by omega) h
  by_cases h : m < 5294
  · exact phiEq_0_230 m (by omega) h
  by_cases h : m < 5306
  · exact phiEq_0_231 m (by omega) h
  by_cases h : m < 5318
  · exact phiEq_0_232 m (by omega) h
  by_cases h : m < 5330
  · exact phiEq_0_233 m (by omega) h
  by_cases h : m < 5342
  · exact phiEq_0_234 m (by omega) h
  by_cases h : m < 5354
  · exact phiEq_0_235 m (by omega) h
  by_cases h : m < 5366
  · exact phiEq_0_236 m (by omega) h
  by_cases h : m < 5378
  · exact phiEq_0_237 m (by omega) h
  by_cases h : m < 5390
  · exact phiEq_0_238 m (by omega) h
  exact phiEq_0_239 m (by omega) h2

theorem phiEq_1_15 (m : ℕ) (h1 : 5402 ≤ m) (h2 : m < 5578) : phiT m = phiK m := by
  by_cases h : m < 5413
  · exact phiEq_0_240 m (by omega) h
  by_cases h : m < 5424
  · exact phiEq_0_241 m (by omega) h
  by_cases h : m < 5435
  · exact phiEq_0_242 m (by omega) h
  by_cases h : m < 5446
  · exact phiEq_0_243 m (by omega) h
  by_cases h : m < 5457
  · exact phiEq_0_244 m (by omega) h
  by_cases h : m < 5468
  · exact phiEq_0_245 m (by omega) h
  by_cases h : m < 5479
  · exact phiEq_0_246 m (by omega) h
  by_cases h : m < 5490
  · exact phiEq_0_247 m (by omega) h
  by_cases h : m < 5501
  · exact phiEq_0_248 m (by omega) h
  by_cases h : m < 5512
  · exact phiEq_0_249 m (by omega) h
  by_cases h : m < 5523
  · exact phiEq_0_250 m (by omega) h
  by_cases h : m < 5534
  · exact phiEq_0_251 m (by omega) h
  by_cases h : m < 5545
  · exact phiEq_0_252 m (by omega) h
  by_cases h : m < 5556
  · exact phiEq_0_253 m (by omega) h
  by_cases h : m < 5567
  · exact phiEq_0_254 m (by omega) h
  exact phiEq_0_255 m (by omega) h2

theorem phiEq_1_16 (m : ℕ) (h1 : 5578 ≤ m) (h2 : m < 5754) : phiT m = phiK m := by
  by_cases h : m < 5589
  · exact phiEq_0_256 m (by omega) h
  by_cases h : m < 5600
  · exact phiEq_0_257 m (by omega) h
  by_cases h : m < 5611
  · exact phiEq_0_258 m (by omega) h
  by_cases h : m < 5622
  · exact phiEq_0_259 m (by omega) h
  by_cases h : m < 5633
  · exact phiEq_0_260 m (by omega) h
  by_cases h : m < 5644
  · exact phiEq_0_261 m (by omega) h
  by_cases h : m < 5655
  · exact phiEq_0_262 m (by omega) h
  by_cases h : m < 5666
  · exact phiEq_0_263 m (by omega) h
  by_cases h : m < 5677
  · exact phiEq_0_264 m (by omega) h
  by_cases h : m < 5688
  · exact phiEq_0_265 m (by omega) h
  by_cases h : m < 5699
  · exact phiEq_0_266 m (by omega) h
  by_cases h : m < 5710
  · exact phiEq_0_267 m (by omega) h
  by_cases h : m < 5721
  · exact phiEq_0_268 m (by omega) h
  by_cases h : m < 5732
  · exact phiEq_0_269 m (by omega) h
  by_cases h : m < 5743
  · exact phiEq_0_270 m (by omega) h
  exact phiEq_0_271 m (by omega) h2

theorem phiEq_1_17 (m : ℕ) (h1 : 5754 ≤ m) (h2 : m < 5930) : phiT m = phiK m := by
  by_cases h : m < 5765
  · exact phiEq_0_272 m (by omega) h
  by_cases h : m < 5776
  · exact phiEq_0_273 m (by omega) h
  by_cases h : m < 5787
  · exact phiEq_0_274 m (by omega) h
  by_cases h : m < 5798
  · exact phiEq_0_275 m (by omega) h
  by_cases h : m < 5809
  · exact phiEq_0_276 m (by omega) h
  by_cases h : m < 5820
  · exact phiEq_0_277 m (by omega) h
  by_cases h : m < 5831
  · exact phiEq_0_278 m (by omega) h
  by_cases h : m < 5842
  · exact phiEq_0_279 m (by omega) h
  by_cases h : m < 5853
  · exact phiEq_0_280 m (by omega) h
  by_cases h : m < 5864
  · exact phiEq_0_281 m (by omega) h
  by_cases h : m < 5875
  · exact phiEq_0_282 m (by omega) h
  by_cases h : m < 5886
  · exact phiEq_0_283 m (by omega) h
  by_cases h : m < 5897
  · exact phiEq_0_284 m (by omega) h
  by_cases h : m < 5908
  · exact phiEq_0_285 m (by omega) h
  by_cases h : m < 5919
  · exact phiEq_0_286 m (by omega) h
  exact phiEq_0_287 m (by omega) h2

theorem phiEq_1_18 (m : ℕ) (h1 : 5930 ≤ m) (h2 : m < 6092) : phiT m = phiK m := by
  by_cases h : m < 5941
  · exact phiEq_0_288 m (by omega) h
  by_cases h : m < 5952
  · exact phiEq_0_289 m (by omega) h
  by_cases h : m < 5962
  · exact phiEq_0_290 m (by omega) h
  by_cases h : m < 5972
  · exact phiEq_0_291 m (by omega) h
  by_cases h : m < 5982
  · exact phiEq_0_292 m (by omega) h
  by_cases h : m < 5992
  · exact phiEq_0_293 m (by omega) h
  by_cases h : m < 6002
  · exact phiEq_0_294 m (by omega) h
  by_cases h : m < 6012
  · exact phiEq_0_295 m (by omega) h
  by_cases h : m < 6022
  · exact phiEq_0_296 m (by omega) h
  by_cases h : m < 6032
  · exact phiEq_0_297 m (by omega) h
  by_cases h : m < 6042
  · exact phiEq_0_298 m (by omega) h
  by_cases h : m < 6052
  · exact phiEq_0_299 m (by omega) h
  by_cases h : m < 6062
  · exact phiEq_0_300 m (by omega) h
  by_cases h : m < 6072
  · exact phiEq_0_301 m (by omega) h
  by_cases h : m < 6082
  · exact phiEq_0_302 m (by omega) h
  exact phiEq_0_303 m (by omega) h2

theorem phiEq_1_19 (m : ℕ) (h1 : 6092 ≤ m) (h2 : m < 6252) : phiT m = phiK m := by
  by_cases h : m < 6102
  · exact phiEq_0_304 m (by omega) h
  by_cases h : m < 6112
  · exact phiEq_0_305 m (by omega) h
  by_cases h : m < 6122
  · exact phiEq_0_306 m (by omega) h
  by_cases h : m < 6132
  · exact phiEq_0_307 m (by omega) h
  by_cases h : m < 6142
  · exact phiEq_0_308 m (by omega) h
  by_cases h : m < 6152
  · exact phiEq_0_309 m (by omega) h
  by_cases h : m < 6162
  · exact phiEq_0_310 m (by omega) h
  by_cases h : m < 6172
  · exact phiEq_0_311 m (by omega) h
  by_cases h : m < 6182
  · exact phiEq_0_312 m (by omega) h
  by_cases h : m < 6192
  · exact phiEq_0_313 m (by omega) h
  by_cases h : m < 6202
  · exact phiEq_0_314 m (by omega) h
  by_cases h : m < 6212
  · exact phiEq_0_315 m (by omega) h
  by_cases h : m < 6222
  · exact phiEq_0_316 m (by omega) h
  by_cases h : m < 6232
  · exact phiEq_0_317 m (by omega) h
  by_cases h : m < 6242
  · exact phiEq_0_318 m (by omega) h
  exact phiEq_0_319 m (by omega) h2

theorem phiEq_1_20 (m : ℕ) (h1 : 6252 ≤ m) (h2 : m < 6412) : phiT m = phiK m := by
  by_cases h : m < 6262
  · exact phiEq_0_320 m (by omega) h
  by_cases h : m < 6272
  · exact phiEq_0_321 m (by omega) h
  by_cases h : m < 6282
  · exact phiEq_0_322 m (by omega) h
  by_cases h : m < 6292
  · exact phiEq_0_323 m (by omega) h
  by_cases h : m < 6302
  · exact phiEq_0_324 m (by omega) h
  by_cases h : m < 6312
  · exact phiEq_0_325 m (by omega) h
  by_cases h : m < 6322
  · exact phiEq_0_326 m (by omega) h
  by_cases h : m < 6332
  · exact phiEq_0_327 m (by omega) h
  by_cases h : m < 6342
  · exact phiEq_0_328 m (by omega) h
  by_cases h : m < 6352
  · exact phiEq_0_329 m (by omega) h
  by_cases h : m < 6362
  · exact phiEq_0_330 m (by omega) h
  by_cases h : m < 6372
  · exact phiEq_0_331 m (by omega) h
  by_cases h : m < 6382
  · exact phiEq_0_332 m (by omega) h
  by_cases h : m < 6392
  · exact phiEq_0_333 m (by omega) h
  by_cases h : m < 6402
  · exact phiEq_0_334 m (by omega) h
  exact phiEq_0_335 m (by omega) h2

theorem phiEq_1_21 (m : ℕ) (h1 : 6412 ≤ m) (h2 : m < 6572) : phiT m = phiK m := by
  by_cases h : m < 6422
  · exact phiEq_0_336 m (by omega) h
  by_cases h : m < 6432
  · exact phiEq_0_337 m (by omega) h
  by_cases h : m < 6442
  · exact phiEq_0_338 m (by omega) h
  by_cases h : m < 6452
  · exact phiEq_0_339 m (by omega) h
  by_cases h : m < 6462
  · exact phiEq_0_340 m (by omega) h
  by_cases h : m < 6472
  · exact phiEq_0_341 m (by omega) h
  by_cases h : m < 6482
  · exact phiEq_0_342 m (by omega) h
  by_cases h : m < 6492
  · exact phiEq_0_343 m (by omega) h
  by_cases h : m < 6502
  · exact phiEq_0_344 m (by omega) h
  by_cases h : m < 6512
  · exact phiEq_0_345 m (by omega) h
  by_cases h : m < 6522
  · exact phiEq_0_346 m (by omega) h
  by_cases h : m < 6532
  · exact phiEq_0_347 m (by omega) h
  by_cases h : m < 6542
  · exact phiEq_0_348 m (by omega) h
  by_cases h : m < 6552
  · exact phiEq_0_349 m (by omega) h
  by_cases h : m < 6562
  · exact phiEq_0_350 m (by omega) h
  exact phiEq_0_351 m (by omega) h2

theorem phiEq_1_22 (m : ℕ) (h1 : 6572 ≤ m) (h2 : m < 6721) : phiT m = phiK m := by
  by_cases h : m < 6582
  · exact phiEq_0_352 m (by omega) h
  by_cases h : m < 6592
  · exact phiEq_0_353 m (by omega) h
  by_cases h : m < 6602
  · exact phiEq_0_354 m (by omega) h
  by_cases h : m < 6612
  · exact phiEq_0_355 m (by omega) h
  by_cases h : m < 6622
  · exact phiEq_0_356 m (by omega) h
  by_cases h : m < 6631
  · exact phiEq_0_357 m (by omega) h
  by_cases h : m < 6640
  · exact phiEq_0_358 m (by omega) h
  by_cases h : m < 6649
  · exact phiEq_0_359 m (by omega) h
  by_cases h : m < 6658
  · exact phiEq_0_360 m (by omega) h
  by_cases h : m < 6667
  · exact phiEq_0_361 m (by omega) h
  by_cases h : m < 6676
  · exact phiEq_0_362 m (by omega) h
  by_cases h : m < 6685
  · exact phiEq_0_363 m (by omega) h
  by_cases h : m < 6694
  · exact phiEq_0_364 m (by omega) h
  by_cases h : m < 6703
  · exact phiEq_0_365 m (by omega) h
  by_cases h : m < 6712
  · exact phiEq_0_366 m (by omega) h
  exact phiEq_0_367 m (by omega) h2

theorem phiEq_1_23 (m : ℕ) (h1 : 6721 ≤ m) (h2 : m < 6865) : phiT m = phiK m := by
  by_cases h : m < 6730
  · exact phiEq_0_368 m (by omega) h
  by_cases h : m < 6739
  · exact phiEq_0_369 m (by omega) h
  by_cases h : m < 6748
  · exact phiEq_0_370 m (by omega) h
  by_cases h : m < 6757
  · exact phiEq_0_371 m (by omega) h
  by_cases h : m < 6766
  · exact phiEq_0_372 m (by omega) h
  by_cases h : m < 6775
  · exact phiEq_0_373 m (by omega) h
  by_cases h : m < 6784
  · exact phiEq_0_374 m (by omega) h
  by_cases h : m < 6793
  · exact phiEq_0_375 m (by omega) h
  by_cases h : m < 6802
  · exact phiEq_0_376 m (by omega) h
  by_cases h : m < 6811
  · exact phiEq_0_377 m (by omega) h
  by_cases h : m < 6820
  · exact phiEq_0_378 m (by omega) h
  by_cases h : m < 6829
  · exact phiEq_0_379 m (by omega) h
  by_cases h : m < 6838
  · exact phiEq_0_380 m (by omega) h
  by_cases h : m < 6847
  · exact phiEq_0_381 m (by omega) h
  by_cases h : m < 6856
  · exact phiEq_0_382 m (by omega) h
  exact phiEq_0_383 m (by omega) h2

theorem phiEq_1_24 (m : ℕ) (h1 : 6865 ≤ m) (h2 : m < 7009) : phiT m = phiK m := by
  by_cases h : m < 6874
  · exact phiEq_0_384 m (by omega) h
  by_cases h : m < 6883
  · exact phiEq_0_385 m (by omega) h
  by_cases h : m < 6892
  · exact phiEq_0_386 m (by omega) h
  by_cases h : m < 6901
  · exact phiEq_0_387 m (by omega) h
  by_cases h : m < 6910
  · exact phiEq_0_388 m (by omega) h
  by_cases h : m < 6919
  · exact phiEq_0_389 m (by omega) h
  by_cases h : m < 6928
  · exact phiEq_0_390 m (by omega) h
  by_cases h : m < 6937
  · exact phiEq_0_391 m (by omega) h
  by_cases h : m < 6946
  · exact phiEq_0_392 m (by omega) h
  by_cases h : m < 6955
  · exact phiEq_0_393 m (by omega) h
  by_cases h : m < 6964
  · exact phiEq_0_394 m (by omega) h
  by_cases h : m < 6973
  · exact phiEq_0_395 m (by omega) h
  by_cases h : m < 6982
  · exact phiEq_0_396 m (by omega) h
  by_cases h : m < 6991
  · exact phiEq_0_397 m (by omega) h
  by_cases h : m < 7000
  · exact phiEq_0_398 m (by omega) h
  exact phiEq_0_399 m (by omega) h2

theorem phiEq_1_25 (m : ℕ) (h1 : 7009 ≤ m) (h2 : m < 7153) : phiT m = phiK m := by
  by_cases h : m < 7018
  · exact phiEq_0_400 m (by omega) h
  by_cases h : m < 7027
  · exact phiEq_0_401 m (by omega) h
  by_cases h : m < 7036
  · exact phiEq_0_402 m (by omega) h
  by_cases h : m < 7045
  · exact phiEq_0_403 m (by omega) h
  by_cases h : m < 7054
  · exact phiEq_0_404 m (by omega) h
  by_cases h : m < 7063
  · exact phiEq_0_405 m (by omega) h
  by_cases h : m < 7072
  · exact phiEq_0_406 m (by omega) h
  by_cases h : m < 7081
  · exact phiEq_0_407 m (by omega) h
  by_cases h : m < 7090
  · exact phiEq_0_408 m (by omega) h
  by_cases h : m < 7099
  · exact phiEq_0_409 m (by omega) h
  by_cases h : m < 7108
  · exact phiEq_0_410 m (by omega) h
  by_cases h : m < 7117
  · exact phiEq_0_411 m (by omega) h
  by_cases h : m < 7126
  · exact phiEq_0_412 m (by omega) h
  by_cases h : m < 7135
  · exact phiEq_0_413 m (by omega) h
  by_cases h : m < 7144
  · exact phiEq_0_414 m (by omega) h
  exact phiEq_0_415 m (by omega) h2

theorem phiEq_1_26 (m : ℕ) (h1 : 7153 ≤ m) (h2 : m < 7297) : phiT m = phiK m := by
  by_cases h : m < 7162
  · exact phiEq_0_416 m (by omega) h
  by_cases h : m < 7171
  · exact phiEq_0_417 m (by omega) h
  by_cases h : m < 7180
  · exact phiEq_0_418 m (by omega) h
  by_cases h : m < 7189
  · exact phiEq_0_419 m (by omega) h
  by_cases h : m < 7198
  · exact phiEq_0_420 m (by omega) h
  by_cases h : m < 7207
  · exact phiEq_0_421 m (by omega) h
  by_cases h : m < 7216
  · exact phiEq_0_422 m (by omega) h
  by_cases h : m < 7225
  · exact phiEq_0_423 m (by omega) h
  by_cases h : m < 7234
  · exact phiEq_0_424 m (by omega) h
  by_cases h : m < 7243
  · exact phiEq_0_425 m (by omega) h
  by_cases h : m < 7252
  · exact phiEq_0_426 m (by omega) h
  by_cases h : m < 7261
  · exact phiEq_0_427 m (by omega) h
  by_cases h : m < 7270
  · exact phiEq_0_428 m (by omega) h
  by_cases h : m < 7279
  · exact phiEq_0_429 m (by omega) h
  by_cases h : m < 7288
  · exact phiEq_0_430 m (by omega) h
  exact phiEq_0_431 m (by omega) h2

theorem phiEq_1_27 (m : ℕ) (h1 : 7297 ≤ m) (h2 : m < 7441) : phiT m = phiK m := by
  by_cases h : m < 7306
  · exact phiEq_0_432 m (by omega) h
  by_cases h : m < 7315
  · exact phiEq_0_433 m (by omega) h
  by_cases h : m < 7324
  · exact phiEq_0_434 m (by omega) h
  by_cases h : m < 7333
  · exact phiEq_0_435 m (by omega) h
  by_cases h : m < 7342
  · exact phiEq_0_436 m (by omega) h
  by_cases h : m < 7351
  · exact phiEq_0_437 m (by omega) h
  by_cases h : m < 7360
  · exact phiEq_0_438 m (by omega) h
  by_cases h : m < 7369
  · exact phiEq_0_439 m (by omega) h
  by_cases h : m < 7378
  · exact phiEq_0_440 m (by omega) h
  by_cases h : m < 7387
  · exact phiEq_0_441 m (by omega) h
  by_cases h : m < 7396
  · exact phiEq_0_442 m (by omega) h
  by_cases h : m < 7405
  · exact phiEq_0_443 m (by omega) h
  by_cases h : m < 7414
  · exact phiEq_0_444 m (by omega) h
  by_cases h : m < 7423
  · exact phiEq_0_445 m (by omega) h
  by_cases h : m < 7432
  · exact phiEq_0_446 m (by omega) h
  exact phiEq_0_447 m (by omega) h2

theorem phiEq_1_28 (m : ℕ) (h1 : 7441 ≤ m) (h2 : m < 7570) : phiT m = phiK m := by
  by_cases h : m < 7450
  · exact phiEq_0_448 m (by omega) h
  by_cases h : m < 7458
  · exact phiEq_0_449 m (by omega) h
  by_cases h : m < 7466
  · exact phiEq_0_450 m (by omega) h
  by_cases h : m < 7474
  · exact phiEq_0_451 m (by omega) h
  by_cases h : m < 7482
  · exact phiEq_0_452 m (by omega) h
  by_cases h : m < 7490
  · exact phiEq_0_453 m (by omega) h
  by_cases h : m < 7498
  · exact phiEq_0_454 m (by omega) h
  by_cases h : m < 7506
  · exact phiEq_0_455 m (by omega) h
  by_cases h : m < 7514
  · exact phiEq_0_456 m (by omega) h
  by_cases h : m < 7522
  · exact phiEq_0_457 m (by omega) h
  by_cases h : m < 7530
  · exact phiEq_0_458 m (by omega) h
  by_cases h : m < 7538
  · exact phiEq_0_459 m (by omega) h
  by_cases h : m < 7546
  · exact phiEq_0_460 m (by omega) h
  by_cases h : m < 7554
  · exact phiEq_0_461 m (by omega) h
  by_cases h : m < 7562
  · exact phiEq_0_462 m (by omega) h
  exact phiEq_0_463 m (by omega) h2

theorem phiEq_1_29 (m : ℕ) (h1 : 7570 ≤ m) (h2 : m < 7588) : phiT m = phiK m := by
  by_cases h : m < 7578
  · exact phiEq_0_464 m (by omega) h
  by_cases h : m < 7586
  · exact phiEq_0_465 m (by omega) h
  exact phiEq_0_466 m (by omega) h2

theorem phiEq_2_0 (m : ℕ) (h1 : 0 ≤ m) (h2 : m < 5578) : phiT m = phiK m := by
  by_cases h : m < 1342
  · exact phiEq_1_0 m (by omega) h
  by_cases h : m < 1923
  · exact phiEq_1_1 m (by omega) h
  by_cases h : m < 2369
  · exact phiEq_1_2 m (by omega) h
  by_cases h : m < 2745
  · exact phiEq_1_3 m (by omega) h
  by_cases h : m < 3078
  · exact phiEq_1_4 m (by omega) h
  by_cases h : m < 3379
  · exact phiEq_1_5 m (by omega) h
  by_cases h : m < 3657
  · exact phiEq_1_6 m (by omega) h
  by_cases h : m < 3916
  · exact phiEq_1_7 m (by omega) h
  by_cases h : m < 4158
  · exact phiEq_1_8 m (by omega) h
  by_cases h : m < 4387
  · exact phiEq_1_9 m (by omega) h
  by_cases h : m < 4608
  · exact phiEq_1_10 m (by omega) h
  by_cases h : m < 4816
  · exact phiEq_1_11 m (by omega) h
  by_cases h : m < 5018
  · exact phiEq_1_12 m (by omega) h
  by_cases h : m < 5210
  · exact phiEq_1_13 m (by omega) h
  by_cases h : m < 5402
  · exact phiEq_1_14 m (by omega) h
  exact phiEq_1_15 m (by omega) h2

theorem phiEq_2_1 (m : ℕ) (h1 : 5578 ≤ m) (h2 : m < 7588) : phiT m = phiK m := by
  by_cases h : m < 5754
  · exact phiEq_1_16 m (by omega) h
  by_cases h : m < 5930
  · exact phiEq_1_17 m (by omega) h
  by_cases h : m < 6092
  · exact phiEq_1_18 m (by omega) h
  by_cases h : m < 6252
  · exact phiEq_1_19 m (by omega) h
  by_cases h : m < 6412
  · exact phiEq_1_20 m (by omega) h
  by_cases h : m < 6572
  · exact phiEq_1_21 m (by omega) h
  by_cases h : m < 6721
  · exact phiEq_1_22 m (by omega) h
  by_cases h : m < 6865
  · exact phiEq_1_23 m (by omega) h
  by_cases h : m < 7009
  · exact phiEq_1_24 m (by omega) h
  by_cases h : m < 7153
  · exact phiEq_1_25 m (by omega) h
  by_cases h : m < 7297
  · exact phiEq_1_26 m (by omega) h
  by_cases h : m < 7441
  · exact phiEq_1_27 m (by omega) h
  by_cases h : m < 7570
  · exact phiEq_1_28 m (by omega) h
  exact phiEq_1_29 m (by omega) h2

theorem phiEq_3_0 (m : ℕ) (h1 : 0 ≤ m) (h2 : m < 7588) : phiT m = phiK m := by
  by_cases h : m < 5578
  · exact phiEq_2_0 m (by omega) h
  exact phiEq_2_1 m (by omega) h2

/-- The table is Euler's totient. -/
theorem phiT_eq (m : ℕ) (h : m < 7588) : phiT m = m.totient := by
  rw [phiEq_3_0 m (Nat.zero_le _) h, phiK_eq]

end OeisA234360
