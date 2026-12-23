module
public import FormalProof4FHE.TFHE.PBSAddressBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
variable {d n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)

theorem word (hd : 42 ≤ d) (s : Setup stock) (x : Cipher) (b : Bool) :
    Tilt.wordOK d s x b ↔ Aggregate.close s d x b := by
  have hc : (readPhase s x).val ≡ Native.phase s x [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  constructor
  · rintro ⟨_,e,he,hu⟩
    exact ⟨e,hc.symm.trans he,(Tilt.integer (by omega : 0 < d) _).mp hu⟩
  intro h
  refine ⟨decode_ok _ _ _ (Radius.shrink (by decide : 0 < 42) hd h),?_⟩
  obtain ⟨e,he,hu⟩ := h
  exact ⟨e,hc.trans he,(Tilt.integer (by omega) _).mpr hu⟩

theorem missed (hd : 42 ≤ d) (os : List Op) (v : Batch (n+1))
    (h : Tilt.failure bits t d os v) : Radius.missed bits t d v os := by
  obtain ⟨i,hi,hn⟩ := h
  exact not_not.mp fun he => hn ((word hd _ _ _).mpr (Radius.earlier bits t v os he i hi))

theorem compact (hd : 42 ≤ d) (os : List Op) (v : Batch (n+1))
    (hv : Tilt.failure bits t d os v) : Tilt.failure bits t d (Cone.distinct n os) v := by
  obtain ⟨i,hi,hn⟩ := hv
  refine ⟨_,Radius.index_lt n os i hi,fun hg => hn ?_⟩
  exact (word hd _ _ _).mpr ((Radius.accurate_eq (d := d) bits t v os i).mp
    ((word hd _ _ _).mp hg))
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
