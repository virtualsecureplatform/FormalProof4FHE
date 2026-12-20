module
public import FormalProof4FHE.TFHE.PBSEstimatePrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Estimate
open Double Triple.Dormant
variable {d n : ℕ} (Q : Margin.Quote d)
  (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "D" => Cone.distinct n os

variable {g k K e m b r : ℕ}

theorem residual (hg : g ≤ 4130) : Leaf.balance g ≤ 1/2^192 := by
  have h : 209/28*((2:ℚ)^40*(181/209)^(5516-(4130-1))) ≤ 1/2^192 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact (Leaf.monotone hg).trans hr

def tree (K e : ℕ) := Charge.rate Q + (K * (1/2^e) + 1/2^192)

theorem tree_pos : 0 ≤ tree Q K e :=
  add_nonneg (Charge.nonnegative Q) (by positivity)

theorem branches (hd : 55 ≤ d) (hc : Balanced.fits g k K e m b r)
    (hn : Balanced.bounds n g os) (hg : g ≤ 4130) :
    F ≤ os.length * (tree Q K e:ℝ) := by
  refine (Balanced.bound_failureWith bits t d os rows (Charge.quote Q hd) hc hn).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold tree
  push_cast
  exact add_le_add le_rfl (add_le_add le_rfl (residual hg))

theorem compact (hd : 55 ≤ d) (hc : Balanced.fits g k K e m b r)
    (hn : Balanced.bounds n g os) (hg : g ≤ 4130) :
    F ≤ (D).length * (tree Q K e:ℝ) :=
  (measureReal_mono (Profile.compact bits t (by omega : 42 ≤ d) os)).trans
    (branches Q bits t rows _ hd hc (Balanced.reduce os hn) hg)

def slice (g : ℕ) := Charge.rate Q + g * (1/2^(exponent g))

theorem slices (hd : 55 ≤ d) (hc : Rooted.fits n g os) (hg : g ≤ 2471) :
    F ≤ os.length * (slice Q g:ℝ) := by
  have he : g + 4*exponent g ≤ 2471 := by unfold exponent;omega
  unfold slice
  push_cast
  exact Rooted.ancestorsWith bits t d rows os (Charge.quote Q hd) DoubleView.plan hc he
end Circuit.Estimate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
