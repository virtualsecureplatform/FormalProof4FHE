module
public import FormalProof4FHE.TFHE.PBSPreciseSpread
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
/-- The two signed component errors now cost at most 26 in a
difference. The old coarser estimate still suffices at the initial update. -/
def unitPrice : ℝ := 119501 / 1000000000
def exponent (w : Poly) : ℝ := (∑ j, |(w j:ℝ)|) * unitPrice

theorem exponent_nonneg (w : Poly) : 0 ≤ exponent w := by unfold exponent unitPrice; positivity

variable {I : Type*} [Fintype I] [Nonempty I] {f : I → Poly}

theorem mgf (h : Spreads f 8 26) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((27/64)*Primitive.score w (f a))) ≤ Real.exp (exponent w) :=
  (Tilt.grid h _ hw).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by norm_num [unitPrice]) (by positivity)))

theorem coarse (h : Spreads f) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((27/64)*Primitive.score w (f a))) ≤ Real.exp (exponent w + 1/2) := by
  have hf : Spreads f 8 98 := by
    obtain ⟨g,hg⟩ := h
    refine ⟨g, fun z => ?_⟩
    obtain ⟨e,he⟩ := hg (fun j => (z j+8)/16)
    refine ⟨e, fun a i => ?_⟩
    obtain ⟨δ,hd,hv⟩ := he a i
    refine ⟨128*((z i+8)/16) + δ - 8*z i, ?_, ?_⟩
    · rw [abs_le] at hd ⊢; omega
    · convert hv using 1; ring
  have hs : (∑ i, |(w i:ℝ)|) ≤ 1024 := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => by exact_mod_cast hw i)).trans ?_
    simp [Index]
  refine (Tilt.grid hf w hw).trans (Real.exp_le_exp.mpr ?_)
  unfold exponent unitPrice
  push_cast
  linarith
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
