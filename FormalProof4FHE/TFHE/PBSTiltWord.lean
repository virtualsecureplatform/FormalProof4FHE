module
public import FormalProof4FHE.TFHE.PBSTiltAudit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit

def limit (d : ℕ) : ℕ := (2^32-1)/d

theorem integer {d : ℕ} (hd : 0 < d) (e : ℤ) :
    e.natAbs ≤ limit d ↔ |(e:ℝ)/2^32| < 1/(d:ℝ) := by
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  rw [limit,Nat.le_div_iff_mul_le hd,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^32),
    div_lt_div_iff₀ (by positivity) hr,one_mul]
  have he : e.natAbs * d < 2^32 ↔ |(e:ℝ)| * d < 2^32 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Iff.rfl
  rw [← he]
  omega

def wordOK (d : ℕ) (s : Setup stock) (x : Cipher) (b : Bool) :=
  decodeWord (readPhase s x) = b ∧
    ∃ e : ℤ, (readPhase s x).val ≡ encodeWord b + e [ZMOD 2^32] ∧ e.natAbs ≤ limit d

theorem word_iff {d : ℕ} (hd : 55 ≤ d) (s : Setup stock) (x : Cipher) (b : Bool) :
    wordOK d s x b ↔ Aggregate.close s d x b := by
  have hc : (readPhase s x).val ≡ Native.phase s x [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  constructor
  · rintro ⟨_,e,he,hu⟩
    exact ⟨e,hc.symm.trans he,(integer (by omega : 0 < d) _).mp hu⟩
  intro h
  refine ⟨decode_ok _ _ _ (Aggregate.weaken s (Radius.shrink (by decide) (by omega) h)),?_⟩
  obtain ⟨e,he,hu⟩ := h
  exact ⟨e,hc.trans he,(integer (by omega) _).mpr hu⟩

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)

def failure (d : ℕ) (os : List Op) (v : Batch (n+1)) :=
  ∃ i < os.length, ¬ wordOK d (secret v.1)
    (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os v.2.2 i)
    (logic (Shared.Circuit.source bits) os i)

theorem missed (hd : 55 ≤ d) (os : List Op) (v : Batch (n+1)) (h : failure bits t d os v) :
    Radius.missed bits t d v os := by
  obtain ⟨i,hi,hn⟩ := h
  exact not_not.mp fun he => hn ((word_iff hd _ _ _).mpr (Radius.earlier bits t v os he i hi))

theorem compact (hd : 55 ≤ d) (os : List Op) (v : Batch (n+1)) (hv : failure bits t d os v) :
    failure bits t d (Cone.distinct n os) v := by
  obtain ⟨i,hi,hn⟩ := hv
  refine ⟨_,Radius.index_lt n os i hi,fun hg => hn ?_⟩
  exact (word_iff hd _ _ _).mpr ((Radius.accurate_eq (d := d) bits t v os i).mp
    ((word_iff hd _ _ _).mp hg))

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
