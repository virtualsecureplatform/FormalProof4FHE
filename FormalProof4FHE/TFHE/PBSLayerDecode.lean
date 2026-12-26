module
public import FormalProof4FHE.TFHE.PBSLayerUsed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

def wordOK (s : Setup stock) (x : Cipher) (b : Bool) :=
  decodeWord (readPhase s x) = b ∧
    ∃ e : ℤ, (readPhase s x).val ≡ encodeWord b + e [ZMOD 2^32] ∧ |e| ≤ 89478485

theorem word_iff (s : Setup stock) (x : Cipher) (b : Bool) :
    wordOK s x b ↔ Aggregate.close s 48 x b := by
  have hc : (readPhase s x).val ≡ Native.phase s x [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  constructor
  · rintro ⟨_,e,he,hu⟩
    refine ⟨e,hc.symm.trans he,?_⟩
    have ht : |(e:ℝ)| ≤ 89478485 := by exact_mod_cast hu
    rw [abs_div]
    norm_num
    linarith
  intro h
  refine ⟨decode_ok _ _ _ (Aggregate.weaken s h),?_⟩
  obtain ⟨e,he,hu⟩ := h
  refine ⟨e,hc.trans he,?_⟩
  rw [abs_div] at hu
  norm_num at hu
  have ht : |(e:ℝ)| < 89478486 := by linarith
  have hh : |e| < 89478486 := by exact_mod_cast ht
  omega

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def outputFailure (os : List Op) (v : Batch (n+1)) :=
  ∃ i < os.length, ¬ wordOK (secret v.1)
    (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os v.2.2 i)
    (logic (Shared.Circuit.source bits) os i)

theorem output_missed (os : List Op) (v : Batch (n+1)) (h : outputFailure bits t os v) :
    missed bits t v os := by
  obtain ⟨i,hi,hn⟩ := h
  exact not_not.mp fun he => hn ((word_iff _ _ _).mpr (earlier bits t v os he i hi))

theorem outputs43 (os : List Op) (h : twoLayers os) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ os.length * (1/2^43) :=
  (measureReal_mono fun v hv => output_missed bits t os v hv).trans (used43 bits rows t os h)

theorem outputs23 (os : List Op) (h : twoLayers os) (hg : os.length ≤ 23) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => output_missed bits t os v hv).trans (used23 bits rows t os h hg)

/-- In chronological order the four primary gates read (a,b), (b,c),
(b,a), (a,a). Six more gates include a shared input, reversed inputs,
an exact repeat and parents reading one computed and one primary wire. -/
def reconvergent : List Op :=
  [(6,5),(6,9),(3,7),(2,2),(4,2),(3,2),(3,3),(3,2),(2,3),(0,1)]

theorem reconvergent_depth : twoLayers reconvergent := by decide +kernel

theorem reconvergent40 (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (outputFailure b t reconvergent)) ≤ 1/2^40 :=
  outputs23 b rows t _ reconvergent_depth (by decide)

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
