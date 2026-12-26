module
public import FormalProof4FHE.TFHE.PBSCoincideSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
theorem cases_of_no_single (x y : Cipher) (he : ¬either x y) :
    pattern x = pattern y ∧ (opposite x y ∨ Signed.marks x = Signed.marks y) := by
  constructor
  · funext i r
    apply ZMod.val_injective
    apply Int.ofNat_inj.mp
    rw [pattern,pattern,slot_bit,slot_bit]
    exact (local_case x y i r he).1
  apply or_iff_not_imp_left.mpr
  intro ho
  have h (i : Suffix) (r : Fin stock.ksRows) :
      ksDigit stock (x (some (rear i))).toNat r = ksDigit stock (y (some (rear i))).toNat r :=
    ((local_case x y i r he).2).resolve_right ho
  funext d
  simp only [Signed.marks,coeff,h]

variable (s : Setup stock) (r : RowWords) (x y : Cipher) (W : SwitchMasks)

theorem tracks {u v : Vector} (he : Transport.angles u = Transport.angles v) :
    Signed.tracks (fun k => nearest (v k).val 5) u := by
  intro k
  rw [Transport.same he k,sub_self]
  rfl

set_option exponentiation.threshold 8192 in
theorem one_mask (h : single x y) :
    (𝔼 V, flag (same s r x y V)) ≤ 1 / 2^6930 := by
  obtain ⟨d,hx,hy⟩ := h
  apply perm_bound _ (fun u => Equiv.addRight (move d u))
  intro V
  let v := mask s (keyErrors r) y V
  let P := Signed.tracks (fun i => nearest (v i).val 5)
  refine le_trans ?_ (Signed.tracks_bound (fun i => nearest (v i).val 5))
  rw [← Fintype.expect_equiv (Equiv.addLeft (mask s (keyErrors r) x V))
    (fun u => flag (P (mask s (keyErrors r) x V + u))) (fun u => flag (P u)) (fun _ => rfl)]
  apply Finset.expect_le_expect
  intro u _
  apply monoFlag
  intro hu
  change same s r x y (V + move d u) at hu
  have hm : mask s (keyErrors r) y (V + move d u) = v := by
    unfold mask
    rw [Direct.unchanged _ _ _ _ _ _ hy]
    rfl
  rw [same,mask_move _ _ _ _ _ _ hx,hm] at hu
  exact tracks hu
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
