module
public import FormalProof4FHE.TFHE.PBSLevelSevenRows0
public import FormalProof4FHE.TFHE.PBSLevelSevenRows1
public import FormalProof4FHE.TFHE.PBSLevelSevenRows2
public import FormalProof4FHE.TFHE.PBSLevelSevenRows3
public import FormalProof4FHE.TFHE.PBSLevelSevenRows4
public import FormalProof4FHE.TFHE.PBSLevelSevenRows5
public import FormalProof4FHE.TFHE.PBSLevelSevenRows6
public import FormalProof4FHE.TFHE.PBSLevelSevenRows7
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic

theorem checkRows_sound {start len : ℕ} (hok : checkRows start len = true)
    (b c : Fin 65) (hb1 : start ≤ b.val) (hb2 : b.val < start + len) (hbc : b.val ≤ c.val) :
    (good65_1 b c = true →
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 ≤ M1_cap) ∧
    (good65_2 b c = true →
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 ≤ M2_cap) := by
  have h1 := List.all_eq_true.mp hok (b.val - start) (List.mem_range.mpr (by omega))
  simp only [show start + (b.val - start) = b.val by omega] at h1
  have h2 := List.all_eq_true.mp h1 (c.val - b.val) (List.mem_range.mpr (by omega))
  simp only [show b.val + (c.val - b.val) = c.val by omega] at h2
  change (if !(good65_1 b c || good65_2 b c) then true
    else (!good65_1 b c || decide (eval3Chunk ((1 <<< 48) - 1) (rowsToChunks8 (convRows b.val)) half8 c.val ≤ M1_cap)) &&
         (!good65_2 b c || decide (eval3Chunk ((1 <<< 48) - 1) (rowsToChunks8 (convRows b.val)) half8 c.val ≤ M2_cap))) = true at h2
  rw [exact_eval3 b c] at h2
  refine ⟨fun hg1 => ?_, fun hg2 => ?_⟩
  · simp only [hg1, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1
  · cases hg1 : good65_1 b c
    · simp only [hg1, hg2, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.true_or, Bool.true_and, decide_eq_true_eq] at h2
      exact h2
    · simp only [hg1, hg2, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact h2.2

theorem all_rows_le (b c : Fin 65) (hbc : b.val ≤ c.val) :
    (good65_1 b c = true →
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 ≤ M1_cap) ∧
    (good65_2 b c = true →
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 ≤ M2_cap) := by
  by_cases h0 : b.val < 4
  · exact checkRows_sound rows_ok_0 b c (by omega) (by omega) hbc
  by_cases h1 : b.val < 9
  · exact checkRows_sound rows_ok_1 b c (by omega) (by omega) hbc
  by_cases h2 : b.val < 14
  · exact checkRows_sound rows_ok_2 b c (by omega) (by omega) hbc
  by_cases h3 : b.val < 20
  · exact checkRows_sound rows_ok_3 b c (by omega) (by omega) hbc
  by_cases h4 : b.val < 26
  · exact checkRows_sound rows_ok_4 b c (by omega) (by omega) hbc
  by_cases h5 : b.val < 34
  · exact checkRows_sound rows_ok_5 b c (by omega) (by omega) hbc
  by_cases h6 : b.val < 44
  · exact checkRows_sound rows_ok_6 b c (by omega) (by omega) hbc
  exact checkRows_sound rows_ok_7 b c (by omega) (by omega) hbc

theorem good65_bounds (b c : Fin 65) :
    (good65_1 b c = true →
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 ≤ M1_cap) ∧
    (good65_2 b c = true →
      paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 ≤ M2_cap) := by
  by_cases hbc : b.val ≤ c.val
  · exact all_rows_le b c hbc
  · have hcb : c.val ≤ b.val := by omega
    obtain ⟨h1, h2⟩ := all_rows_le c b hcb
    refine ⟨fun hg1 => ?_, fun hg2 => ?_⟩
    · rw [paths_comm65]
      exact h1 ((good65_1_symm c b).trans hg1)
    · rw [paths_comm65]
      exact h2 ((good65_2_symm c b).trans hg2)

theorem good1_bound (b c : C) (h : good1 b c = true) :
    paths (row 4 1 ++ row 8 b ++ row 8 c) 0 ≤ M1_cap := by
  rw [paths_fold]
  exact (good65_bounds (fold b) (fold c)).1 h

theorem good2_bound (b c : C) (h : good2 b c = true) :
    paths (row 4 1 ++ row 8 b ++ row 8 c) 0 ≤ M2_cap := by
  rw [paths_fold]
  exact (good65_bounds (fold b) (fold c)).2 h
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
