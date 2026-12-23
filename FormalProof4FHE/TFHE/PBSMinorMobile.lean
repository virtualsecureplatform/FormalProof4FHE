module
public import FormalProof4FHE.TFHE.PBSMinorGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000
open Mosaic (base around near)
variable (s : Setup stock) (r : RowWords) (R : RingTape)
variable (x y z w : Cipher) (W : SwitchMasks)

def free (p : Cipher × Cipher) := Stride.Shiftable ⟨[x,y,p.2],p.1⟩

theorem mobile {d : Direction} (hz : coeff z d = 4) (hw : coeff w d = 0) :
    (𝔼 u, flag (meet s r R (z,w) (W + move d (Stride.coarse u)))) ≤ 1/2^6930 := by
  let a := readout s r R z W
  let b := readout s r R w W
  let P := Signed.tracks (fun i => nearest (b i).val 5)
  refine le_trans ?_ (Signed.tracks_bound (fun i => nearest (b i).val 5))
  rw [← Fintype.expect_equiv (Equiv.addLeft (Stride.floor4 a))
    (fun u => flag (P (Stride.floor4 a + u))) (fun u => flag (P u)) (fun _ => rfl)]
  refine Finset.expect_le_expect fun u _ => monoFlag fun hu => ?_
  have ha : readout s r R z (W + move d (Stride.coarse u)) = a + Stride.floor4 u := by
    funext i
    rw [readout_add,hz]
    rfl
  have hb : readout s r R w (W + move d (Stride.coarse u)) = b := by
    funext i
    rw [readout_add,hw,zero_mul,add_zero]
  apply Coincide.tracks
  rw [←Transport.bin_eq (Stride.aligned a u),←ha,←hb]
  exact hu

variable {f : SwitchMasks → Cipher × Cipher}
theorem mobile_bound (hf : fixed x y f) :
    (𝔼 V, flag (free x y (f V) ∧ meet s r R (f V) V)) ≤ 1/2^6930 := by
  refine le_trans (condition hf _ _ Stride.coarse (1/2^6930) ?_) ?_
  · rintro p ⟨d,hp,ht⟩
    exact ⟨d,hp x (by simp),hp y (by simp),fun V =>
      mobile s r R _ _ V ht (hp p.2 (by simp))⟩
  refine mul_le_of_le_one_right (by positivity) (Finset.expect_le Finset.univ_nonempty ?_)
  intro V _
  unfold flag
  split <;> norm_num
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
