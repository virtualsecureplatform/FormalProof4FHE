module
public import FormalProof4FHE.TFHE.PBSVerifierChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verifier
open Triple.Dormant
set_option maxRecDepth 8000
variable (rows : RowLaws stock) (t : Twiddles)

theorem xor_check : check 2 71 1 Program.xorNet := by decide +kernel
theorem adder_check : check 5 70 1 Program.adder := by decide +kernel

theorem xor_truth (b : Fin 2 → Bool) : Program.plaintext b Program.xorNet 5 = (b 0 != b 1) := by
  change Program.halfSum (b 0) (b 1) = _
  cases b 0 <;> cases b 1 <;> rfl

theorem xor71 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real {v |
      decodeWord (readPhase (secret v.1) (Program.ciphertext b t Program.xorNet v 5)) ≠
        (b 0 != b 1) ∨ Program.failure b t 71 Program.xorNet v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (joint b rows t Program.xorNet xor_check)
  intro v h
  rcases h with he|hf
  · refine ⟨5,by decide,by decide,fun hw => he ?_⟩
    exact hw.1.trans (xor_truth b)
  exact hf

theorem adder70 (b : Fin 5 → Bool) :
    (stockLaw rows 5).real {v |
      Program.number (Program.decoded b t v) ≠ Program.intended b ∨
        Program.failure b t 70 Program.adder v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (joint b rows t Program.adder adder_check)
  intro v hv
  rcases hv with he|hf
  · by_contra h
    apply he
    apply Program.correct_sum b t v
    rintro ⟨i,hl,hu,hn⟩
    refine h ⟨i,hl,hu,fun h' => hn ?_⟩
    exact (Tilt.word_iff (by decide) _ _ _).mpr
      (Radius.shrink (by decide) (by decide : 64 ≤ 70) ((Tilt.word_iff (by decide) _ _ _).mp h'))
  exact hf
end Circuit.Verifier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
