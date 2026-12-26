module
public import FormalProof4FHE.TFHE.PBSPairedTerminal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
open Merge (Key state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
   (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

set_option maxRecDepth 8000 in
theorem arm_check : Precise.check false 55 (Verifier.power 55) 2 (1/2^62) := by decide +kernel

theorem short (hd : 42 ≤ d) (hu : d ≤ 55) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (1+1)))) ≤ 1/2^62 := by
  have h := Precise.certified b rows t arm_check (chain (1+1))
    ((Chronology.size 0 (chain (1+1))).trans (by simp [chain]))
  rw [Merge.experiment rows _] at h ⊢
  push_cast at h
  refine (measureReal_mono ?_).trans h
  intro w hw
  obtain ⟨i,hi,hg⟩ := (Merge.missed t b hd _ _ _).mp hw
  exact (Merge.missed t b (by decide : 42 ≤ 55) _ _ _).mpr
    ⟨i,hi,fun hm => hg (Radius.shrink (by omega : 0 < d) hu hm)⟩

theorem five42 :
    (λ₀).real (Set.ofPred (failure t b c 1 1 42)) ≤ 1/2^51 :=
  (joint rows t b c 1 1 42 le_rfl two42 (Edge.mass rows t b _) (Edge.mass rows t c _)
    (short rows t b 42 le_rfl (by decide)) (short rows t c 42 le_rfl (by decide))).trans
    (by norm_num)

theorem five44 :
    (λ₀).real (Set.ofPred (failure t b c 1 1 44)) ≤ 1/2^44 :=
  (joint rows t b c 1 1 44 (by decide) two44 (Edge.mass rows t b _) (Edge.mass rows t c _)
    (short rows t b 44 (by decide) (by decide))
    (short rows t c 44 (by decide) (by decide))).trans (by norm_num)
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
