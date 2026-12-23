module
public import FormalProof4FHE.TFHE.PBSCompensatedChain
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
set_option maxRecDepth 16000
variable (rows : RowLaws stock) (t : Twiddles)

theorem xor_check : checkProgram 2 84 1 Program.xorNet := by decide +kernel
theorem adder_check : checkProgram 5 83 1 Program.adder := by decide +kernel

theorem xor84 (b : Fin 2 → Bool) :
    (stockLaw rows 2).real {v |
      decodeWord (readPhase (secret v.1) (Program.ciphertext b t Program.xorNet v 5)) ≠
        (b 0 != b 1) ∨ Program.failure b t 84 Program.xorNet v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (single_budget b rows t Program.xorNet xor_check)
  intro v h
  rcases h with he|hf
  · refine ⟨5,by decide,by decide,fun hw => he ?_⟩
    exact hw.1.trans (Verifier.xor_truth b)
  exact hf

theorem adder83 (b : Fin 5 → Bool) :
    (stockLaw rows 5).real {v |
      Program.number (Program.decoded b t v) ≠ Program.intended b ∨
        Program.failure b t 83 Program.adder v} ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans (single_budget b rows t Program.adder adder_check)
  intro v hv
  rcases hv with he|hf
  · by_contra h
    apply he
    apply Program.correct_sum b t v
    rintro ⟨i,hl,hu,hn⟩
    refine h ⟨i,hl,hu,fun h' => hn ?_⟩
    exact (Tilt.word_iff (by decide) _ _ _).mpr
      (Radius.shrink (by decide) (by decide : 64 ≤ 83) ((Tilt.word_iff (by decide) _ _ _).mp h'))
  exact hf

theorem xor_reject : checkProgram 2 85 1 Program.xorNet = false := by decide +kernel
theorem self_5161 : checkChain 86 5161 5161 40 := by decide +kernel
theorem stop_5162 : checkChain 86 5162 5162 40 = false := by decide +kernel
theorem self_5174 : checkChain 85 5174 5174 40 := by decide +kernel
theorem self_5176 : checkChain 84 5176 5176 40 := by decide +kernel
theorem stop_5177 : checkChain 84 5177 5177 40 = false := by decide +kernel
theorem half_5170 : checkChain 84 5170 5170 41 := by decide +kernel
theorem once_5117 : checkChain 76 5117 1 40 := by decide +kernel
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
