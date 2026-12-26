module
public import FormalProof4FHE.TFHE.PBSEdgeOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 8192
open Coincide (same tracks)
variable (s : Setup stock) (r : RowWords)

theorem one_shift (x y : Cipher) (V : SwitchMasks) (d : Direction)
    (hx : coeff x d = 1) (hy : coeff y d = 0) :
    (𝔼 u, flag (same s r x y (V + move d u))) ≤ 1/2^6930 := by
  let v := mask s (keyErrors r) y V
  let P := Signed.tracks (fun i => nearest (v i).val 5)
  refine le_trans ?_ (Signed.tracks_bound (fun i => nearest (v i).val 5))
  rw [← Fintype.expect_equiv (Equiv.addLeft (mask s (keyErrors r) x V))
    (fun u => flag (P (mask s (keyErrors r) x V + u))) (fun u => flag (P u)) (fun _ => rfl)]
  apply Finset.expect_le_expect
  intro u _
  apply monoFlag
  intro hu
  have hm : mask s (keyErrors r) y (V + move d u) = v := by
    unfold mask
    rw [Direct.unchanged _ _ _ _ _ _ hy]
    rfl
  rw [same,mask_move _ _ _ _ _ _ hx,hm] at hu
  exact tracks hu

theorem one_side (z : Cipher × Cipher) (V : SwitchMasks) :
    (𝔼 u, flag (same s r z.1 z.2 (V + move (select z) u) ∧ Coincide.either z.1 z.2)) ≤
      1/2^6930 := by
  by_cases h : Coincide.either z.1 z.2
  · simp only [h,and_true]
    rcases selected z h with ⟨hx,hy⟩|⟨hy,hx⟩
    · exact one_shift s r z.1 z.2 V _ hx hy
    refine le_trans ?_ (one_shift s r z.2 z.1 V _ hy hx)
    apply Finset.expect_le_expect
    intro u _
    exact monoFlag Eq.symm
  simp only [h,and_false,flag]
  norm_num
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
