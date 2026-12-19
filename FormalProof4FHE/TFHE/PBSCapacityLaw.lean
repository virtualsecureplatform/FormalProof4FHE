module
public import FormalProof4FHE.TFHE.PBSCapacityMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

variable {X Y : Type} [MeasurableSpace X] [Fintype X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem finite_law (b k a : ℕ) (fs : List (X → Y)) (hc : Fintype.card X ≤ 2^k) :
    μ.real {x | k + a ≤ b * low μ b x fs} ≤ 1/2^a := by
  classical
  let s := fun x : X => {y | y = x ∧ k + a ≤ b * low μ b y fs}
  have hh (x : X) : μ.real (s x) ≤ 1/2^(k+a) := by
    by_cases h : k+a ≤ b * low μ b x fs
    · refine (measureReal_mono ?_).trans (atom_bound μ b x fs _ h)
      exact fun _ hy => hy.1
    have he : s x = ∅ := Set.eq_empty_of_forall_notMem fun _ hy => h (hy.1 ▸ hy.2)
    rw [he,measureReal_empty]
    positivity
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le Finset.univ s).trans
    ((Finset.sum_le_sum fun x _ => hh x).trans ?_))
  · exact fun x hx => Set.mem_iUnion₂.mpr ⟨x,Finset.mem_univ _,rfl,hx⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_add]
  have h : (Fintype.card X:ℝ) ≤ 2^k := by exact_mod_cast hc
  field_simp
  exact h

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)

def observedAngles (os : List Op) (o : Op) (v : Batch (n+1)) : RoundIdx → ℤ :=
  angles (secret v.1) t (Circuit.inputs bits v.1 v.2.1) v.2.2.1 v.2.2.2.2 os o v.2.2.2.1

def views : List Op → List (Batch (n+1) → RoundIdx → ℤ)
  | [] => []
  | o::os => observedAngles bits t os o :: views os

theorem full_law (b a : ℕ) (os : List Op) :
    (stockLaw rows (n+1)).real {v | 303417034 + 32800*(n+1) + a ≤
      b * low (stockLaw rows (n+1)) b v (views bits t os)} ≤ 1/2^a :=
  finite_law _ b _ a _ (batch_size _)

theorem self (b : Fin 1 → Bool) (m : ℕ) :
    (stockLaw rows 1).real {v |
      43794 < low (stockLaw rows 1) 6929 v (views b t (chain m))} ≤ 1/2^80 := by
  refine (measureReal_mono ?_).trans (full_law b t rows 6929 80 (chain m))
  intro v h
  change 43794 < low (stockLaw rows 1) 6929 v (views b t (chain m)) at h
  change 303417034 + 32800*1 + 80 ≤ 6929 * low (stockLaw rows 1) 6929 v (views b t (chain m))
  omega

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
