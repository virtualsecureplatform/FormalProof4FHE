module
public import FormalProof4FHE.TFHE.PBSArcSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (gain scale)
open Rotor (C point)
variable {n : ℕ}
set_option exponentiation.threshold 26000
open Letters (places)
open Rotor (rich times odd)
variable (q : Tuple n) (a : C) (v : Fin n → C)

def out (b : C) : ℕ := if 2 ≤ b.val ∧ b.val ≤ 30 then 1 else 0

def rest := ∑ j, out (v j)

theorem small (h : ¬ rich q) (ha : odd a) (hc : 31 ≤ (places q (point a)).card)
    (hv : ∀ j, q j = point (a * v j)) : rest v ≤ 264 := by
  have he (b : C) : ∑ j ∈ Finset.univ.filter (fun i => v i = b), out (v j) ≤
      (times b - 1) * out b := by
    rw [Finset.sum_congr rfl (g := fun _ => out b)
      (fun i hi => congrArg out ((Finset.mem_filter.mp hi).2)),Finset.sum_const,smul_eq_mul]
    by_cases hb : 2 ≤ b.val ∧ b.val ≤ 30
    · have hh : (places q (point (a*b))).card < times b :=
        Nat.lt_of_not_ge fun hx => h ⟨a,b,ha,hc,hb.1,hb.2,hx⟩
      have hs : Finset.univ.filter (fun i => v i = b) ⊆ places q (point (a*b)) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hv i).trans (by rw [(Finset.mem_filter.mp hi).2])⟩
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans (by omega))
    simp [out,hb]
  rw [rest,← Finset.sum_fiberwise Finset.univ v]
  exact (Finset.sum_le_sum fun b _ => he b).trans (by decide +kernel)

def signCost (b : C) : ℚ := (1/160)^out b

theorem sign_total : ∑ b, signCost b = (509/160:ℚ) := by decide +kernel

theorem total_cost (n : ℕ) :
    (∑ v : Fin n → C, (1/160:ℚ)^rest v) = (509/160:ℚ)^n := by
  have he := Fintype.prod_sum (fun (_ : Fin n) => signCost)
  simp only [sign_total,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  simp only [rest,← Finset.prod_pow_eq_pow_sum]
  exact he.symm
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
