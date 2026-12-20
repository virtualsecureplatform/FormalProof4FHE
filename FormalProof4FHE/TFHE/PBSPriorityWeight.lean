module
public import FormalProof4FHE.TFHE.PBSPriorityCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Signed (nudge shiftPerm mobile marksAt onList)
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords) (R : RingTape)
variable {b : ℝ} {P : List Cipher → Cipher → Prop} (hp : Covered b P)

def reuse (g : Op) := decide (g.1+g.2 = 0)

include hp
theorem per_table (h : readsLast o) (hb : 0 ≤ b) (W : SwitchMasks) :
    (𝔼 u, flag (fires s t input os p o P
      (nudge s t input os p (R,W,r) (Stride.coarse u)))) ≤ rate s t r (reuse o) b R := by
  refine le_trans ?_ (local_rate s t r _ (Fiber.side s t input os o r W)
    (selection s t input os p r hp W) R hb)
  let F := fun v => flag (selected s t input os p o r hp W R v)
  let E := Equiv.addLeft (Stride.floor4 (seen s t input os p (R,W,r)))
  refine le_trans ?_ (Fintype.expect_equiv E (fun u => F (E u)) F (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  have ht := remains s t input os p o r R hp W _ _
    (Stride.aligned (seen s t input os p (R,W,r)) u)
  change _ ≤ flag (selected s t input os p o r hp W R
    (Stride.floor4 (seen s t input os p (R,W,r)) + u))
  rw [← ht]
  exact monoFlag (nudged s t input os p o r R hp h W (Stride.coarse u))

/-- The weight is allowed to depend on the entire list of prior
requests. Every term uses the same ring tape and the same row errors. -/
theorem weighted (h : readsLast o) (hb : 0 ≤ b)
    (f : List Cipher → ℝ) (hf : ∀ cs, 0 ≤ f cs) :
    (𝔼 W, f (prior s t input (R,W,r) (p::os)) * flag (fires s t input os p o P (R,W,r))) ≤
      (𝔼 W, f (prior s t input (R,W,r) (p::os))) * rate s t r (reuse o) b R := by
  rw [average_shift (fun u => shiftPerm s t input os p R r (Stride.coarse u)),Finset.expect_mul]
  apply Finset.expect_le_expect
  intro W _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (per_table s t input os p o r R hp h hb W) (hf _))
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro u _
  let w := nudge s t input os p (R,W,r) (Stride.coarse u)
  change f (prior s t input w (p::os)) * flag (fires s t input os p o P w) ≤ _
  unfold w
  rw [frozen]

theorem unweighted (h : readsLast o) (hb : 0 ≤ b) :
    (𝔼 W, flag (fires s t input os p o P (R,W,r))) ≤ rate s t r (reuse o) b R := by
  simpa only [one_mul,Fintype.expect_const] using
    weighted s t input os p o r R hp h hb (fun _ => 1) (fun _ => zero_le_one)

theorem squared (h : readsLast o) (hb : 0 ≤ b) :
    (𝔼 R, 𝔼 W, flag (fires s t input os p o P (R,W,r))) ^ 2 ≤ expense b := by
  refine le_trans (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ =>
    Finset.expect_nonneg (fun _ _ => flag_nonneg _)))
    (Finset.expect_le_expect (fun R _ => unweighted s t input os p o r R hp h hb)) 2) ?_
  exact (Smooth.square _).trans (mean_rate s t r _ hb)
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
