module
public import FormalProof4FHE.TFHE.PBSMarginChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
set_option maxRecDepth 16000
variable (rows : RowLaws stock) (t : Twiddles)

theorem xor_check : checkProgram 2 81 1 Program.xorNet := by decide +kernel
theorem adder_check : checkProgram 5 79 1 Program.adder := by decide +kernel

theorem xor81 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real {v |
      decodeWord (readPhase (secret v.1) (Program.ciphertext b t Program.xorNet v 5)) ≠
        (b 0 != b 1) ∨ Program.failure b t 81 Program.xorNet v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (single_budget b rows t Program.xorNet xor_check)
  intro v h
  rcases h with he|hf
  · refine ⟨5,by decide,by decide,fun hw => he ?_⟩
    exact hw.1.trans (Verifier.xor_truth b)
  exact hf

theorem adder79 (b : Fin 5 → Bool) :
    (stockLaw rows 5).real {v |
      Program.number (Program.decoded b t v) ≠ Program.intended b ∨
        Program.failure b t 79 Program.adder v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (single_budget b rows t Program.adder adder_check)
  intro v hv
  rcases hv with he|hf
  · by_contra h
    apply he
    apply Program.correct_sum b t v
    rintro ⟨i,hl,hu,hn⟩
    refine h ⟨i,hl,hu,fun h' => hn ?_⟩
    exact (Tilt.word_iff (by decide) _ _ _).mpr
      (Radius.shrink (by decide) (by decide : 64 ≤ 79) ((Tilt.word_iff (by decide) _ _ _).mp h'))
  exact hf

theorem xor_reject : checkProgram 2 82 1 Program.xorNet = false := by decide +kernel
theorem self_5171 : checkChain 82 5171 5171 40 := by decide +kernel
theorem stop_5172 : checkChain 82 5172 5172 40 = false := by decide +kernel
theorem self_5175 : checkChain 81 5175 5175 40 := by decide +kernel
theorem once_5117 : checkChain 73 5117 1 40 := by decide +kernel
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
