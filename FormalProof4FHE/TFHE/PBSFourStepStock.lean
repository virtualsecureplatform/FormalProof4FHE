module
public import FormalProof4FHE.TFHE.PBSFourStepJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

open Circuit
open Circuit.Radius (missed base)
set_option exponentiation.threshold 8192
variable {n : ℕ} {d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem local55 (os : List Op) (o : Op) (h : Fiber.linked (o::os)) (hn : os.length < 2502) :
    (stockLaw rows (n+1)).real (Set.ofPred (miss 55 bits t os o)) ≤ 1/2^40 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hu := linked_local bits rows t rate55 os o h
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (o::os).length ≤ 2502 from hn)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hu).trans ?_))
  · exact fun _ hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  rw [Nat.cast_ofNat]
  linarith

theorem linked55 (os : List Op) (h : Fiber.linked os) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤
      1/2^44 + 1/2^630 + os.length * (1/2^79) + 1/2^80 +
        2^os.length/2^2543 + os.length * 113/2^50 := by
  simpa only [Nat.cast_ofNat] using joint bits rows t (by decide) (by decide) rate55 os h

theorem used42 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2511) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ os.length * (1/2^42) := by
  by_cases he : os = []
  · simp [he,Radius.missed]
  have hl : (1:ℝ) ≤ os.length := by exact_mod_cast List.length_pos_of_ne_nil he
  refine (linked55 bits rows t os h).trans ?_
  by_cases hh : os.length ≤ 2499
  · have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh
    linarith
  have hr : (2499:ℝ) < os.length := by exact_mod_cast lt_of_not_ge hh
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  linarith

theorem used40 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2514) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ os.length * (1/2^40) := by
  by_cases hh : os.length ≤ 2511
  · exact (used42 bits rows t os h hh).trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have hr : (2511:ℝ) < os.length := by exact_mod_cast lt_of_not_ge hh
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  refine (linked55 bits rows t os h).trans ?_
  linarith

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
