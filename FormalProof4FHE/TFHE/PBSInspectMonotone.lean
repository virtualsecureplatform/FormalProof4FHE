module
public import FormalProof4FHE.TFHE.PBSInspectScopes
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Inspect
open Double Triple.Dormant
variable {d : ℕ} (Q : Margin.Quote d)

theorem price_mono : Monotone (Estimate.each Q) := by
  intro l m h
  rw [Estimate.each,Estimate.each]
  refine add_le_add le_rfl ?_
  have hh : Estimate.exponent m ≤ Estimate.exponent l := Nat.div_le_div_right (Nat.sub_le_sub_left h 2471)
  rcases hh.eq_or_lt with he|he
  · have hi : Estimate.offset m ≤ Estimate.offset l := by unfold Estimate.exponent at he;unfold Estimate.offset;omega
    rw [←he]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hi 8)) (by positivity)
  have hl : 8-Estimate.offset l ≤ 8 := Nat.sub_le _ _
  have hm : 4 ≤ 8-Estimate.offset m := by unfold Estimate.offset;omega
  have hd := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^(Estimate.exponent m+1))
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he)
  refine (mul_le_mul (Nat.cast_le.mpr hl) hd (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
  rw [pow_succ]
  push_cast
  exact le_of_eq (by ring)

theorem cost_mono : Monotone (Estimate.cost Q) := by
  intro l m h
  exact mul_le_mul (Nat.cast_le.mpr h) (price_mono Q h) (Estimate.pos Q l) (by positivity)

theorem covers {m L B : ℕ} (h : globalFit Q m B) (hg : L ≤ m) : globalFit Q L B := by
  simp only [globalFit,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨hg.trans h.1,(cost_mono Q hg).trans h.2⟩

theorem gate86 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2285) : checkProgram (n+1) 86 g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,valid,equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  rw [passes,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨by decide +kernel,Or.inl ?_⟩
  simp only [test,Bool.or_eq_true]
  refine Or.inl (Or.inl (Or.inl ?_))
  rw [globalFit,Bool.and_eq_true,Program.length_program,Estimate.cost]
  exact ⟨decide_eq_true (by omega),decide_eq_true (enough _ _
    ((price_mono _ h).trans (by decide +kernel)) le_rfl)⟩
end Circuit.Inspect
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
