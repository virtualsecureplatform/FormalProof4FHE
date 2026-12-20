module
public import FormalProof4FHE.TFHE.PBSMinorBill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber
open Mosaic (base around near)
variable (s : Setup stock) (r : RowWords) (R : RingTape)
variable (x y z w : Cipher) (W : SwitchMasks)

def target (a b : Z) (p : Vector) : Mosaic.Stamp :=
  (fun d => a * coeff x d + b * coeff y d, p)

def entry (c : Cipher) : Mosaic.Stamp := (2 * coeff c, 2 * base s r R c)

/-- Compare the constant terms and the signed requests at once.
The two readouts are evaluated at the same table as the previous pair. -/
theorem test (a b : Z) (l m p : Vector) (h : relation x y z w a b)
    (he : meet s r R (z,w) W)
    (hp : ∀ i, l i - (m i + p i) =
      a * change s r R x W i + b * change s r R y W i) :
    Mosaic.fits 64 (entry s r R z + Mosaic.put l -
      (entry s r R w + Mosaic.put m + target x y a b p)) := by
  constructor
  · funext d
    simp only [entry,Mosaic.put,target,Prod.fst_sub,Prod.fst_add,
      Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.ofNat_apply]
    rw [←h d]
    ring
  intro i
  simp only [entry,Mosaic.put,target,Prod.snd_sub,Prod.snd_add,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.ofNat_apply]
  have ht : 2*base s r R z i+l i-(2*base s r R w i+m i+p i) =
      2*(readout s r R z W i-readout s r R w W i) := by
    have hu := (hp i).trans (combine s r R x y z w W h i).symm
    simp only [change,Pi.sub_apply] at hu
    linear_combination hu
  rw [ht]
  obtain ⟨e,h₁,h₂⟩ := distance he i
  refine ⟨2*e,?_,?_⟩
  · rw [abs_le] at h₁ ⊢
    omega
  rw [h₂,Int.cast_mul,Int.cast_ofNat]
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
