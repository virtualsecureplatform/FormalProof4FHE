module
public import FormalProof4FHE.TFHE.PBSAcceptCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Accept
open Double Triple.Dormant
variable {d : ℕ} (Q : Margin.Quote d)

theorem price_mono : Monotone (Narrow.each Q) := by
  intro l m h
  rw [Narrow.each,Narrow.each]
  refine add_le_add le_rfl ?_
  have hh : Narrow.exponent m ≤ Narrow.exponent l := Nat.div_le_div_right (Nat.sub_le_sub_left h 2638)
  rcases hh.eq_or_lt with he|he
  · have hi : Narrow.offset m ≤ Narrow.offset l := by unfold Narrow.exponent at he;unfold Narrow.offset;omega
    rw [←he]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hi 8)) (by positivity)
  have hl : 8-Narrow.offset l ≤ 8 := Nat.sub_le _ _
  have hm : 4 ≤ 8-Narrow.offset m := by unfold Narrow.offset;omega
  have hd := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^(Narrow.exponent m+1))
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he)
  refine (mul_le_mul (Nat.cast_le.mpr hl) hd (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
  rw [pow_succ]
  push_cast
  exact le_of_eq (by ring)

theorem cost_mono : Monotone (Narrow.cost Q) := by
  intro l m h
  exact mul_le_mul (Nat.cast_le.mpr h) (price_mono Q h) (Narrow.pos Q l) (by positivity)

theorem at_radius {n d m : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ m) (hc : 42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧
       55 ≤ (Compensated.request d).1 ∧ m ≤ 2529)
    (hs : Strata.each (Compensated.request d).2 m ≤ 1/2^40) :
    checkProgram (n+1) d g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Inspect.valid,
    Inspect.equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true,Program.length_program]
  refine Or.inl (Or.inl (Or.inl ?_))
  rw [whole,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,Strata.cost]
  exact Or.inl (Or.inr ⟨decide_eq_true ⟨hc.1,hc.2.1,hc.2.2.1,h.trans hc.2.2.2⟩,
    decide_eq_true (Inspect.enough _ _ ((Strata.price_mono _ h).trans hs) le_rfl)⟩)

theorem gate86 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2496) : checkProgram (n+1) 86 g.length g :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate84 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2505) : checkProgram (n+1) 84 g.length g :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate80 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2505) : checkProgram (n+1) 80 g.length g :=
  at_radius g hv h (by decide) (by decide +kernel)

theorem gate79 {n : ℕ} (g : List Op) (hv : Program.valid (n+1) g)
    (h : g.length ≤ 2506) : checkProgram (n+1) 79 g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Inspect.valid,
    Inspect.equivalent]
  refine Or.inl ⟨⟨decide_eq_true (by omega),hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true,Program.length_program]
  refine Or.inl (Or.inl (Or.inl ?_))
  rw [whole,Bool.or_eq_true,Bool.or_eq_true]
  exact Or.inl (Or.inl (decide_eq_true ⟨by decide,by decide,h,le_rfl⟩))
end Circuit.Accept
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
