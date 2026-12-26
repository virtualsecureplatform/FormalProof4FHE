module
public import FormalProof4FHE.TFHE.PBSTaperPotential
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
open Cascade (shrink)
variable {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
open scoped Classical
open Signed (nudge shiftPerm)
variable (os : List Op) (p o : Op) (w : Sample)
local notation "N" => (p::os)
local notation "M" => (os.length+1)

def nextShare (b : ℝ) := (29/41) * b
def perStep (b : ℝ) (x : ℝ) := (41/(36*b)) * x^2

include hb in
theorem positive : 0 < nextShare b := by unfold nextShare; positivity

include hu in
theorem small : nextShare b ≤ 1 := by unfold nextShare; linarith

include hb in
theorem step_nn (x : ℝ) : 0 ≤ perStep b x := by unfold perStep; positivity

include hb in
theorem debit (h : ℕ) (hh : k+1 ≤ h) (x : ℝ) :
    cap k b h + Real.sqrt (shrink (k+1) h) * x ≤
      cap k (nextShare b) h + perStep b x := by
  have hx : 0 ≤ shrink (k+1) h := by unfold shrink; positivity
  have he := div_mul_cancel₀ (41:ℝ) (ne_of_gt (by positivity : 0 < 36*b))
  have hu := sq_nonneg (18*b*Real.sqrt (shrink (k+1) h) - 41*x)
  simp only [cap,ite_eq_right (show ¬h ≤ k by omega),nextShare,perStep]
  apply le_of_mul_le_mul_left _ hb
  rw [sub_sq,mul_pow (18*b),Real.sq_sqrt hx] at hu
  linarith only [hu,congrArg (fun z => z*x^2) he]

include hb hu in
theorem advance (h : Signed.clear t s input w os) (hh : k+1 ≤ height (prior s t input w os)) :
    potential k s t input (o::os) b w ≤ cap k b (height (prior s t input w os)) +
      flag (Cascade.stops (k+1) s t input os o w) := by
  by_cases he : Signed.mobile s t input os o w
  · rw [potential,ite_eq_left (show Signed.clear t s input w (o::os) from ⟨he,h⟩),prior]
    exact (cap_mono k hb hu (Priority.grow _ _)).trans (le_add_of_nonneg_right (flag_nonneg _))
  rw [flag_true (show Cascade.stops (k+1) s t input os o w from ⟨h,hh,he⟩)]
  exact (upper _ _ _ _ hb hu _ _).trans (le_add_of_nonneg_left (cap_nn _ hu _))
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
