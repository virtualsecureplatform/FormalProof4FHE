module
public import FormalProof4FHE.TFHE.PBSPivotJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber

open Circuit.Radius (missed)
set_option exponentiation.threshold 8192
variable {n d k c f : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem local66 (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 66 bits t os o)) ≤ 1/2^40 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hu := linked_local bits rows t (Tilt.priced Tilt.check66).1 os o h hn
  have hp : ((o::os).length:ℝ) ≤ 4933 := by exact_mod_cast (show (o::os).length ≤ 4933 from hn)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hu).trans ?_))
  · exact fun _ hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  rw [Nat.cast_ofNat]
  linarith

theorem chain_local (b : Fin 1 → Bool) (m : ℕ) (hm : m < 4933) :
    (stockLaw rows 1).real (Set.ofPred (FourStep.miss 66 b t (chain m) (0,0))) ≤ 1/2^40 := by
  have h := Fiber.self_linked (m+1)
  rw [chain_step] at h
  exact local66 b rows t (chain m) (0,0) h (by simpa [chain] using hm)

theorem used (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c f) (u : ℕ)
    (hz : 1/2^44 + 1/2^630 + 1/2^79 + 1/2^57 + (c:ℝ)/2^50 ≤ 1/2^u)
    (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤ os.length * (1/2^u) := by
  by_cases he : os = []
  · simp [he,Radius.missed]
  refine (joint_bound bits rows t h₀ hd (Tilt.priced hc).1 os h hn).trans ?_
  have hl : (1:ℝ) ≤ os.length := by exact_mod_cast List.length_pos_of_ne_nil he
  linarith only [hl,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) os.length)]

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
