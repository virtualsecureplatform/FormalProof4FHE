module
public import FormalProof4FHE.TFHE.PBSSmoothWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
open Signed (Fingerprint marks)

theorem residual (x : ℤ) :
    ∃ e : ℤ, -131072 ≤ e ∧ e < 131072 ∧ x - expandedWord x 2 7 ≡ e [ZMOD 2^32] := by
  obtain ⟨k,hk⟩ := decomposition x 2 7 18
  change x - expandedWord x 2 7 = roundingError x 18 + 2^32*k at hk
  refine ⟨roundingError x 18,?_,?_,(Int.modEq_iff_add_fac.mpr ⟨k,hk⟩).symm⟩ <;>
    norm_num [roundingError,halfStep] <;> omega

def representative (p : Fingerprint) : Cipher := by
  classical
  exact if h : ∃ c, marks c = p then h.choose else 0

theorem represented (x : Cipher) (p : Fingerprint) (h : marks x = p) (i : Suffix) :
    expandedWord (Five.word i x) 2 7 = expandedWord (Five.word i (representative p)) 2 7 := by
  have hp : ∃ c, marks c = p := ⟨x,h⟩
  have he : marks x = marks (representative p) := by
    rw [representative,dite_eq_left hp]
    exact h.trans hp.choose_spec.symm
  rw [←signedDigit_sum,←signedDigit_sum]
  exact Finset.sum_congr rfl fun r _ =>
    congrArg (· * Words.gadget 2 7 r) (Signed.same_digit _ _ he i r)

theorem plus_word (x : Space) (d : Offset) (i : Suffix) :
    (((x + widen d) i).val:ℤ) ≡ (x i).val + ((d i).val:ℤ) [ZMOD 2^32] := by
  simp only [Pi.add_apply,widen,Fin.val_add,Int.natCast_emod,Int.natCast_add]
  norm_num [Int.ModEq]

def location (reuse : Bool) (a : Cipher) (p : Fingerprint) (i : Suffix) :=
  175616 - (if reuse then 0 else Five.word (rearAt i) a) -
    expandedWord (Five.word (rearAt i) (representative p)) 2 7

theorem contain (reuse : Bool) (x a : Cipher) (p : Fingerprint)
    (h : marks (History.combine reuse x a) = p) (d : Offset) :
    window reuse (location reuse a p) (suffix x + widen d) := by
  intro i
  let j := rearAt i
  let c := History.combine reuse x a
  obtain ⟨e,he,hh,hu⟩ := residual (Five.word j c)
  rw [represented _ _ h] at hu
  refine ⟨e+175616-factor reuse*(d i).val,?_,?_,?_⟩
  · unfold factor; split <;> omega
  · unfold factor; split <;> omega
  have hv : Five.word j c ≡ -((suffix x i).val:ℤ) -
      (if reuse then ((suffix x i).val:ℤ) else Five.word j a) [ZMOD 2^32] := by
    cases reuse <;> exact Layer.entry_nand _ _ _
  refine ((plus_word (suffix x) d i).mul_left (factor reuse) |>.sub_left _).trans ?_
  refine Int.ModEq.trans ?_ (((hv.symm.sub_right _).trans hu).add_right 175616 |>.sub_right _)
  apply congrArg (fun z : ℤ => z % 2^32)
  unfold location j
  cases reuse <;> norm_num [factor] <;> ring
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
