module
public import FormalProof4FHE.TFHE.PBSRadiusStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Radius
open Double Triple.Dormant Coupled
def wordOK (s : Setup stock) (x : Cipher) (b : Bool) :=
  decodeWord (readPhase s x) = b ∧
    ∃ e : ℤ, (readPhase s x).val ≡ encodeWord b + e [ZMOD 2^32] ∧ |e| ≤ 78090314

theorem word_iff (s : Setup stock) (x : Cipher) (b : Bool) :
    wordOK s x b ↔ Aggregate.close s 55 x b := by
  have hc : (readPhase s x).val ≡ Native.phase s x [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  constructor
  · rintro ⟨_,e,he,hu⟩
    refine ⟨e,hc.symm.trans he,?_⟩
    have ht : |(e:ℝ)| ≤ 78090314 := by exact_mod_cast hu
    rw [abs_div]
    norm_num
    linarith
  intro h
  refine ⟨decode_ok _ _ _ (Aggregate.weaken s (shrink (by decide) (by decide) h)),?_⟩
  obtain ⟨e,he,hu⟩ := h
  refine ⟨e,hc.trans he,?_⟩
  rw [abs_div] at hu
  norm_num at hu
  have ht : |(e:ℝ)| < 78090315 := by linarith
  have hh : |e| < 78090315 := by exact_mod_cast ht
  omega

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def outputFailure (os : List Op) (v : Batch (n+1)) :=
  ∃ i < os.length, ¬ wordOK (secret v.1)
    (wires (secret v.1) t (Circuit.inputs bits v.1 v.2.1) os v.2.2 i)
    (logic (Shared.Circuit.source bits) os i)

theorem output_missed (os : List Op) (v : Batch (n+1)) (h : outputFailure bits t os v) :
    missed bits t 55 v os := by
  obtain ⟨i,hi,hn⟩ := h
  exact not_not.mp fun he => hn ((word_iff _ _ _).mpr (earlier bits t v os he i hi))


theorem output55 (os : List Op) (hc : Radius.accepts n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ os.length * (1/2^40) :=
  (measureReal_mono fun v hv => output_missed bits t os v hv).trans (cone55 bits rows t os hc)

theorem branching_output (os : List Op) (hc : Slide.check n os) (hn : os.length ≤ 847) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ os.length * (1/2^42) :=
  (measureReal_mono fun v hv => output_missed bits t os v hv).trans (used42 bits rows t os hc hn)

set_option maxRecDepth 4096 in
theorem example_check : Radius.accepts 2 Cone.exampleGates ∧
    total 2 Cone.exampleGates + Cone.exampleGates.length * 84 ≤ 959 := by decide +kernel

theorem example55 (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (outputFailure b t Cone.exampleGates)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => output_missed b t _ v hv).trans
    (single_budget b rows t _ example_check.1 example_check.2)

end Circuit.Radius
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
