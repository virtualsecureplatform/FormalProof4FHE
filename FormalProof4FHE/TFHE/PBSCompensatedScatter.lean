module
public import FormalProof4FHE.TFHE.PBSCompensatedAdvance
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def Punctured (z : Row stock → Poly) (f : Block → Poly) (step err : ℤ) : Prop :=
  ∃ g : Block → Poly, ∀ u : Poly, ∃ e : Equiv.Perm Block, ∀ W, ¬large z (e W) →
    ∀ i, ∃ δ : ℤ, |δ| ≤ err ∧ f (e W) i ≡ g W i + step * u i + δ [ZMOD 2^32]

theorem shift_mask (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored) (r : Row stock) (q : ℤ)
    (image : ∀ z, ∃ u, Congr (shiftDiff (angle a k) (mulPoly (digits a i old r) u)) (q • z)) :
    Punctured (Margin.delta a i) (fun W => difference a k (advance t s x a i old W) false) q (span a i old) := by
  let m := angle a k
  refine ⟨fun W => shiftDiff m (Primitive.ideal a i old W), fun z => ?_⟩
  obtain ⟨u, hu⟩ := image z
  refine ⟨moveRow r u, fun W h l => ?_⟩
  obtain ⟨e,he,hc⟩ := advance_mask t s x a i old (moveRow r u W) h
  refine ⟨shiftDiff m e l, ?_, ?_⟩
  · rw [shiftDiff_apply, Pi.sub_apply, rot_apply, value]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_sign, one_mul]
    rw [span,two_mul]
    exact add_le_add (he _) (he _)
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
    Punctured (Margin.delta a i) (fun W => difference a k (advance t s x a i old W) false) 8 (span a i old) := by
  obtain ⟨j,hj⟩ := hl
  exact shift_mask t s x a i k old (false, ⟨0,by decide +kernel⟩) 8
    (mask_image_fine _ j hj _ hr)

theorem coarse_fine (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored)
    (hl : Live a i old) (hr : angle a k % 2048 ≠ 0) :
    Punctured (Margin.delta a i) (fun W => difference a k (advance t s x a i old W) false) 8 (span a i old+64) := by
  obtain ⟨r,j,hj⟩ := hl
  let d := digits a i old r
  have hb : |d j| ≤ 32 := by
    have h := digits_small a i old r j
    rw [show maxDigit stock = 32 by decide +kernel] at h
    exact_mod_cast h
  obtain ⟨g,hg⟩ := shift_mask t s x a i k old r 128
    (mask_image d j hj hb _ hr)
  refine ⟨g,fun z => ?_⟩
  obtain ⟨e,he⟩ := hg (fun l => (z l+8)/16)
  refine ⟨e, fun W h l => ?_⟩
  obtain ⟨v,hd,hv⟩ := he W h l
  refine ⟨128*((z l+8)/16)+v-8*z l,?_,?_⟩
  · rw [abs_le] at hd ⊢
    omega
  convert hv using 1
  ring
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
