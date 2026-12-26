module
public import FormalProof4FHE.TFHE.PBSTwoStepDistinct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)

def history (b : Frame) := refTrial S t r (representative b.2) b.1

def clean (b : Frame) :=
  ¬Coincide.periodic (history t k r b) R ∧
    ∀ c, ¬∃ i, Coincide.arrives (history t k r b) (history t k r c) i R

theorem card : Fintype.card Frame ≤ 2^6942 := by
  simp only [Frame,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin]
  decide +kernel

/-- Remove only frames with a periodic state or a near collision after
different gadget rows. Charge the removed mass directly to failure. -/
theorem unclean :
    (𝔼 A, flag (¬clean t k r A b)) ≤ 1/2^1239 := by
  let p := history t k r b
  let P := fun c A => ∃ i, Coincide.arrives p (history t k r c) i A
  have hs := Four.sum_bound P (fun c => Coincide.arrives_bound p (history t k r c))
  have hn : (Fintype.card Frame:ℝ) ≤ 2^6942 := by exact_mod_cast card
  refine le_trans ?_ ((add_le_add (Coincide.periodic_bound p)
    (hs.trans (mul_le_mul_of_nonneg_right hn (by positivity)))).trans (by norm_num))
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ => flag_union fun h => ?_
  exact or_iff_not_imp_left.mpr fun hp => by
    by_contra he
    exact h ⟨hp,not_exists.mp he⟩

theorem recover (ha : clean t k r R a)
    (hq : coeff (follow t a k R r) = coeff (follow t b k R r))
    (he : Transport.angles (readout S r R (follow t a k R r) W) =
      Transport.angles (readout S r R (follow t b k R r) W)) :
    identical (history t k r a) (history t k r b) R stock.n := by
  have hm : Signed.marks (follow t a k R r) = Signed.marks (follow t b k R r) := by
    funext d
    rw [Signed.marks,Signed.marks,hq]
  refine Coincide.backwards _ _ (common_ref _ _ _ _ _ _ _) R (ha.2 b) _ le_rfl ?_
  exact Coincide.full (withRing S R) r W ((history t k r a).state R stock.n)
    ((history t k r b).state R stock.n) hm he
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
