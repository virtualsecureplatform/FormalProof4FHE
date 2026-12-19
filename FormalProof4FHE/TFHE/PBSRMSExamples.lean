module
public import FormalProof4FHE.TFHE.PBSRMSChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
set_option maxRecDepth 8000
variable (rows : RowLaws stock) (t : Twiddles)

theorem xor_check : checkProgram 2 75 1 Program.xorNet := by decide +kernel
theorem adder_check : checkProgram 5 74 1 Program.adder := by decide +kernel

theorem xor75 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real {v |
      decodeWord (readPhase (secret v.1) (Program.ciphertext b t Program.xorNet v 5)) ≠
        (b 0 != b 1) ∨ Program.failure b t 75 Program.xorNet v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (single_budget b rows t Program.xorNet xor_check)
  intro v h
  rcases h with he|hf
  · refine ⟨5,by decide,by decide,fun hw => he ?_⟩
    exact hw.1.trans (Verifier.xor_truth b)
  exact hf

theorem adder74 (b : Fin 5 → Bool) :
    (stockLaw rows 5).real {v |
      Program.number (Program.decoded b t v) ≠ Program.intended b ∨
        Program.failure b t 74 Program.adder v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (single_budget b rows t Program.adder adder_check)
  intro v hv
  rcases hv with he|hf
  · by_contra h
    apply he
    apply Program.correct_sum b t v
    rintro ⟨i,hl,hu,hn⟩
    refine h ⟨i,hl,hu,fun h' => hn ?_⟩
    exact (Tilt.word_iff (by decide) _ _ _).mpr
      (Radius.shrink (by decide) (by decide : 64 ≤ 74) ((Tilt.word_iff (by decide) _ _ _).mp h'))
  exact hf

theorem xor_reject : checkProgram 2 76 1 Program.xorNet = false := by decide +kernel
theorem all_self : checkChain 76 4933 4933 41 := by decide +kernel
theorem joint_self : checkChain 70 4933 1 40 := by decide +kernel
theorem reject_joint : checkChain 71 4933 1 40 = false := by decide +kernel
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
