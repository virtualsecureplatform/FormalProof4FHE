module
public import FormalProof4FHE.TFHE.PBSPreciseMask
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
theorem shift_mask (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored) (r : Row stock) (q : ℤ)
    (image : ∀ z, ∃ u, Congr (shiftDiff (angle a k) (mulPoly (digits a i old r) u)) (q • z)) :
    Spreads (fun W => difference a k (advance t s x a i old W) false) q 26 := by
  let m := angle a k
  refine ⟨fun W => shiftDiff m (Primitive.ideal a i old W), fun z => ?_⟩
  obtain ⟨u, hu⟩ := image z
  refine ⟨moveRow r u, fun W l => ?_⟩
  obtain ⟨e,he,hc⟩ := advance_mask t s x a i old (moveRow r u W)
  refine ⟨shiftDiff m e l, ?_, ?_⟩
  · rw [shiftDiff_apply, Pi.sub_apply, rot_apply, value]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_sign, one_mul]
    exact (add_le_add (he _) (he _)).trans (by decide)
  · dsimp only
    rw [diff_eq]
    apply (show _ ≡ _ [ZMOD 2^32] from Int.emod_emod _ _).trans
    apply ((hc.shifted m) l).trans
    rw [map_add, Pi.add_apply]
    apply Int.ModEq.add_right
    apply (((move_ideal a i old r u W).shifted m) l).trans
    rw [map_add, Pi.add_apply]
    apply Int.ModEq.add_left
    simpa only [Pi.smul_apply, smul_eq_mul] using hu l

theorem advance_fine (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored)
    (hl : Fine a i old) (hr : angle a k % 2048 ≠ 0) :
    Spreads (fun W => difference a k (advance t s x a i old W) false) 8 26 := by
  obtain ⟨j,hj⟩ := hl
  exact shift_mask t s x a i k old (false, ⟨0,by decide +kernel⟩) 8
    (mask_image_fine _ j hj _ hr)
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
