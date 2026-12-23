module
public import FormalProof4FHE.TFHE.PBSWindowWeights
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

/-- Zero for no first hit. For a first hit at distance i < g, the
multiplicity is g-1-i. -/
def ramp (d g : ℕ) (k : Key) (z : Frame) :=
  ∑ j ∈ Finset.range g, visits t d j k z

theorem no_hit (d g : ℕ) (k : Key) (z : Frame) (h : ¬Backward.danger t d g k z) :
    ramp t d g k z = 0 := by
  unfold ramp
  refine Finset.sum_eq_zero fun j hj => flag_false fun hu => h ?_
  obtain ⟨i,hi,he⟩ := (Backward.hit _ _ _ k z j).mp hu
  exact (Backward.hit _ _ _ k z g).mpr ⟨i,hi.trans (Finset.mem_range.mp hj),he⟩

def weighted (d i g : ℕ) :=
  ∑ k, (μ).real {k} * ∑ z, mass rows t b d i k z * ramp t d g k z

theorem ramp_eq (d i g : ℕ) :
    weighted rows t b d i g = ∑ j ∈ Finset.range g, fromMass rows t b d i j := by
  simp only [weighted,ramp,weight_eq,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range g)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_comm

def discrepancy (d h g : ℕ) :=
  ∑ k, (μ).real {k} * ∑ z, (mass rows t b d h k z - mass rows t b d 0 k z) * ramp t d g k z

theorem signed (d h g : ℕ) :
    discrepancy rows t b d h g =
      weighted rows t b d h g - weighted rows t b d 0 g := by
  simp only [discrepancy,weighted,sub_mul,Finset.sum_sub_distrib,mul_sub]
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
