module
public import FormalProof4FHE.TFHE.PBSTaperLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
open Cascade (route stall)
local notation "C" => fun W => prior s t input (R,W,r)
open Signed (nudge shiftPerm)
variable (os : List Op) (p o : Op)
local notation "N" => (p::os)
local notation "M" => (os.length+1)

theorem bound (hl : os.length < a ∨ readsLast o)
    (f : List Cipher → ℝ) (hf : ∀ cs, 0 ≤ f cs) :
    (𝔼 W, f ((C) W os) * term a k s t input os o (R,W,r)) ≤
      (𝔼 W, f ((C) W os)) * Cascade.fee k s t r R os.length o := by
  have hn := mul_nonneg (Finset.expect_nonneg (s:=Finset.univ) fun W _ => hf ((C) W os))
    (Cascade.fee_nn k s t r R os.length o)
  cases os with
  | nil =>
    have he (W : SwitchMasks) : ¬Priority.ready ((C) W []) := fun h => h
    simp only [term,add,he,false_and,and_false,flag_false not_false,mul_zero,Fintype.expect_const]
    exact hn
  | cons p os =>
    rcases hl with h|h
    · have he (W : SwitchMasks) : ¬a ≤ ((C) W (p::os)).length := by rw [prior_length];omega
      simp only [term,add,he,false_and,flag_false not_false,mul_zero,Fintype.expect_const]
      exact hn
    rw [average_shift (fun u => shiftPerm s t input os p R r (Stride.coarse u)),Finset.expect_mul]
    apply Finset.expect_le_expect
    intro W _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (local_bound a k s t input r R os p o h W) (hf _))
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro u _
    let w := nudge s t input os p (R,W,r) (Stride.coarse u)
    change f (prior s t input w (p::os)) * term a k s t input (p::os) o w ≤ _
    unfold w
    rw [Priority.frozen]
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
