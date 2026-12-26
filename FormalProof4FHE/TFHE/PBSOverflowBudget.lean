module
public import FormalProof4FHE.TFHE.PBSOverflowRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
set_option exponentiation.threshold 1024
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable {d e c : ℕ}

theorem short (hd : 42 ≤ d) (hu : d ≤ 55) (g : ℕ) (hg : g ≤ 4933) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain g))) ≤
      g * (1/2^41) := by
  have he := RMS.linked76 b rows t (chain g) (Fiber.self_linked g) (by simpa [chain] using hg)
  rw [show (chain g).length = g by simp [chain]] at he
  refine (measureReal_mono ?_).trans he
  rintro v ⟨i,hi,hx⟩
  refine ⟨i,hi,fun hw => hx ?_⟩
  exact (Profile.word hd _ _ _).mpr
    (Radius.shrink (by omega) (by omega : d ≤ 76) ((Profile.word (by decide : 42 ≤ 76) _ _ _).mp hw))

theorem sufficient (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e) (he : e = c + 41)
    (g j : ℕ) (hg : g ≤ j+1) (hp : value rows t b j (2^c) ≤ (g+1:ℕ)*(1/2^41)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  refine (joint rows t b hd hu h g j hg (by positivity : (0:ℝ) ≤ 2^c)).trans ?_
  have ht : (2:ℝ)^c * (g * (1/2^e)) = g * (1/2^41) := by
    rw [he,pow_add]
    field_simp
  rw [ht]
  refine (add_le_add le_rfl (add_le_add le_rfl hp)).trans ?_
  rw [Nat.cast_succ]
  refine le_trans (add_le_add (show entry ≤ 1/2^41 by norm_num [entry]) le_rfl) ?_
  exact le_of_eq (by ring)

theorem universal (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e) (he : e = c + 41)
    (g : ℕ) (hp : value rows t b Renewal.horizon (2^c) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hl : g+1 ≤ 4933
  · exact (short rows t b hd hu _ hl).trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  apply sufficient rows t b hd hu h he g Renewal.horizon (by unfold Renewal.horizon;omega)
  rw [mul_one_div]
  exact hp.trans (div_le_div_of_nonneg_right (by exact_mod_cast (show 4934 ≤ g+1 by omega))
    (by positivity))
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
