module
public import FormalProof4FHE.TFHE.PBSDistanceStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

def prev := List.ofFn (fun i : Fin j.val => cs ⟨i.val,i.isLt.trans j.isLt⟩)

def step := Free ⟨prev cs j,cs j⟩

def full (p : ℕ) := ∀ j : Fin n, j.val < p → step cs j

theorem size : (prev cs j).length = j.val := by rw [prev,List.length_ofFn]

theorem mem (i : Fin n) (hi : i < j) : cs i ∈ prev cs j := by
  apply List.mem_ofFn.mpr
  exact ⟨⟨i.val,hi⟩,rfl⟩

theorem stable {ds : Fin n → Cipher} (h : ∀ i, i < j → cs i = ds i) :
    prev cs j = prev ds j := by
  apply congrArg List.ofFn
  exact funext fun i => h _ i.isLt

theorem first (hz : j.val = 0) (ha : active (cs j)) : step cs j := by
  refine ⟨Response.pivot (cs j),?_,Response.unit _ ha⟩
  have he := List.eq_nil_of_length_eq_zero ((size cs j).trans hz)
  simp [he]
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
