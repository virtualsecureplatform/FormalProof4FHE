module
public import FormalProof4FHE.TFHE.PBSRectangleCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
def idx (x : ℤ) (r : Fin 7) : Fin 4 :=
  ⟨(signedDigit 2 7 x r + 2).toNat,by have := digit_interval x r;omega⟩

theorem val_idx (x : ℤ) (r : Fin 7) : val (idx x r) = signedDigit 2 7 x r := by
  have := digit_interval x r
  unfold val idx
  simp only
  omega

def pack (a b c d : ℤ) (hu : alternating a b c d ≡ 0 [ZMOD 2^32])
    (h : tag a - tag b - tag c + tag d = 0) : Code := fun r =>
  ⟨(idx a r,idx b r,idx c r,idx d r),by
    have h₀ := balanced a b c d hu h r
    unfold diff at h₀
    simpa only [legal,val_idx,decide_eq_true_eq] using
      And.intro h₀ (even_of_tag a b c d h r).2⟩

def reconstruct (t : Code) (p : Quad → Fin 4) :=
  ∑ r, val (p (t r).1) * Words.gadget 2 7 r

theorem rebuild (t : Code) (p : Quad → Fin 4) (x : ℤ)
    (h : ∀ r, p (t r).1 = idx x r) : reconstruct t p = expandedWord x 2 7 := by
  rw [reconstruct,←signedDigit_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [h r,val_idx]

theorem recover (a b c d : ℤ) (hu : alternating a b c d ≡ 0 [ZMOD 2^32])
    (h : tag a - tag b - tag c + tag d = 0) :
    ∃ t : Code, reconstruct t Prod.fst = expandedWord a 2 7 ∧
      reconstruct t (fun q => q.2.1) = expandedWord b 2 7 ∧
      reconstruct t (fun q => q.2.2.1) = expandedWord c 2 7 := by
  refine ⟨pack a b c d hu h,?_,?_,?_⟩ <;> exact rebuild _ _ _ (fun _ => rfl)
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
