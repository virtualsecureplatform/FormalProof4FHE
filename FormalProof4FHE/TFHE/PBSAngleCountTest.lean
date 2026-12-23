module
public import FormalProof4FHE.TFHE.PBSAngleCountAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
/-- A set of mask differences with a one-block counting estimate. -/
structure Test (A : Poly → Prop) (c : ℝ) : Prop where
  respects : ∀ x y : Poly, (∀ j, x j ≡ y j [ZMOD 2^32]) → A x → A y
  spread : ∀ f : Block → Poly, Spreads f → (𝔼 W, flag (A (f W))) ≤ c
  nonneg : 0 ≤ c

variable {A : Poly → Prop} {c : ℝ} (ha : Test A c)
variable (p q : Trial) (k : RoundIdx)

def apart (A : Poly → Prop) (R : RingTape) :=
  ¬equalDigits p q k (p.state R k.val) (q.state R k.val) ∧ A (diffMask p q R (k.val+1))

include ha
theorem separated : (𝔼 R, flag (apart p q k A R)) ≤ c := by
  rw [refresh _ k]
  apply Finset.expect_le Finset.univ_nonempty
  intro R _
  simp only [apart,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q k (p.state R k.val) (q.state R k.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    exact ha.nonneg
  simp only [h,not_false_eq_true,true_and]
  exact ha.spread _ (difference_spread p q k _ _ h)

theorem back (R : RingTape) (hc : Common p q)
    (h : A (diffMask p q R (k.val+1))) (he : ¬apart p q k A R) :
    A (diffMask p q R k.val) ∧ equalDigits p q k (p.state R k.val) (q.state R k.val) := by
  have hd : equalDigits p q k (p.state R k.val) (q.state R k.val) :=
    Classical.byContradiction fun hn => he ⟨hn,h⟩
  refine ⟨ha.respects _ _ ?_ h,hd⟩
  intro j
  unfold diffMask
  rw [p.state_step R k,q.state_step R k]
  exact exact_difference p q hc k _ _ hd _ _ _

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
