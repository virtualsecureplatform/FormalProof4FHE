module
public import FormalProof4FHE.TFHE.PBSVerifiedAny
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verified
open Double Triple.Dormant Fiber Slide

open Circuit.Radius (missed base)
open Branch (atGate measured gap novel split_gate priced)
set_option exponentiation.threshold 8192
variable {n d k c a : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
variable (f : Route.Score)

theorem renewal (hf : priced n d f) (os : List Op) (o : Op) (h : f os o ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss d bits t os o)) ≤ 1/2^40 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hh := hf bits rows t os o (by omega)
  have hl : (f os o:ℝ) ≤ 959 := by exact_mod_cast h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hh).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  linarith

/-- Price in units of 2⁻⁷⁹. The exceptional secret is paid once. -/
def amount (os : List Op) : ℕ :=
  2^35 + 1 + os.length + Route.total f os * 2^29

theorem amount_bound (limit : ℕ) (hl : limit < 4096)
    (os : List Op) (h : Route.accepts f limit os) : price f c os ≤ (amount f os:ℝ)/2^79 := by
  rw [price,sum_eq f c limit hl os h,amount]
  push_cast
  linarith

theorem sum_bound (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (hf : priced n d f) (limit : ℕ) (hl : limit < 4096) (os : List Op) (h : Route.accepts f limit os) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤ (amount f os:ℝ)/2^79 := by
  refine (certified bits rows t f h₀ hd hc hf limit hl os h).trans (amount_bound f _ hl _ h)

theorem amount_le (limit : ℕ) (hl : limit ≤ 959) (os : List Op)
    (hn : 0 < os.length) (h : Route.accepts f limit os) :
    amount f os ≤ os.length * 2^39 := by
  have hp := (Route.total_le f limit os h).trans (Nat.mul_le_mul_left _ hl)
  unfold amount
  omega

theorem used (h₀ : 55 ≤ d) (hd : d ≤ 256) (hc : Tilt.check d k c a)
    (hf : priced n d f) (limit : ℕ) (hl : limit ≤ 959) (os : List Op) (h : Route.accepts f limit os) :
    (stockLaw rows (n+1)).real {v | missed bits t d v os} ≤ os.length * (1/2^40) := by
  by_cases he : os = []
  · simp [he,Radius.missed]
  refine (sum_bound bits rows t f h₀ hd hc hf _ (by omega) os h).trans ?_
  have hh : (amount f os:ℝ) ≤ (os.length:ℝ) * 2^39 := by
    exact_mod_cast amount_le f limit hl os (List.length_pos_of_ne_nil he) h
  linarith
end Circuit.Verified
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
