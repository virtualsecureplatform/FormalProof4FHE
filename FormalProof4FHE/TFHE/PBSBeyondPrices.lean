module
public import FormalProof4FHE.TFHE.PBSBeyondEntry
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Beyond
open Triple.Dormant Backward
open Merge (Key Frame advanceState)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192
set_option maxRecDepth 24000

def quote (g : ℕ) : ℚ := 1/2^630 + 1/2^114 + 2786 * Revisit.early g

theorem prefix_bound {g m : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ m) (hm : m ≤ 5518) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain g))) ≤
      (quote (m-1):ℝ) := by
  have hb : 0 ≤ quote (m-1) := by
    unfold quote Revisit.early
    positivity
  cases g with
  | zero =>
    refine (measureReal_mono (Margin.shrink b t hd hu (chain 0))).trans ?_
    rw [Margin.nil b rows t (by decide : 55 ≤ 55) _ (show (chain 0).length = 0 by rfl)]
    exact Rat.cast_nonneg.mpr hb
  | succ g =>
    refine (actual rows t b hd hu g).trans ?_
    unfold quote
    push_cast
    unfold entry
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Revisit.through rows t hd hu (by omega) (by omega)) (by positivity))

def fitsPrice (m e : ℕ) := decide (m ≤ 5518 ∧ quote (m-1) ≤ 1/2^e)

theorem certificate {g m e : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55)
    (hg : g ≤ m) (hc : fitsPrice m e) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain g))) ≤ 1/2^e := by
  obtain ⟨hm,hp⟩ := of_decide_eq_true hc
  have hp' := Rat.cast_le (K := ℝ) |>.mpr hp
  push_cast at hp'
  exact (prefix_bound rows t b hd hu hg hm).trans hp'

theorem through4873 {g : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 4873) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain g))) ≤ 1/2^81 :=
  certificate rows t b hd hu hg (by decide +kernel)

theorem through4966 {g : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 4966) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain g))) ≤ 1/2^64 :=
  certificate rows t b hd hu hg (by decide +kernel)

theorem through5005 {g : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55) (hg : g ≤ 5005) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain g))) ≤ 1/2^56 :=
  certificate rows t b hd hu hg (by decide +kernel)
end Circuit.Beyond
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
