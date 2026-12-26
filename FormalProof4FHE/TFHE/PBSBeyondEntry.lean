module
public import FormalProof4FHE.TFHE.PBSBeyondStock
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

/-- A single instruction leaves an empty suffix. Its hybrid
correction vanishes for every fixed key and every input. -/
theorem one_gate {n d p q : ℕ} (bits : Fin (n+1) → Bool) (o : Op)
    (H : Hybrid.Budget d p q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d [o])) ≤ 1/2^q := by
  have he : Hybrid.shared t d bits rows [o] = 0 := by
    simp [Hybrid.shared,Hybrid.accumulate,Hybrid.response,Hybrid.mean,Hybrid.correctionAt,
      Hybrid.weight,Hybrid.last]
  simpa only [he,List.length_singleton,Nat.cast_one,one_mul,zero_add] using
    (Hybrid.narrow t d bits rows [o] H (by simp [Hybrid.pairs,Hybrid.count,Hybrid.computed])).2

theorem head (hl : 42 ≤ d) (hd : d ≤ 55) :
    ((Merge.keys rows).prod (inputLaw rows 1)).real
      {w | ¬Merge.good t b d w.1 w.2 0} ≤ 1/2^114 := by
  have h := one_gate rows t b (0,0) Hybrid.budget55
  rw [Merge.experiment rows _] at h
  refine (measureReal_mono ?_).trans h
  intro w hw
  exact (Merge.missed t b (by decide : 42 ≤ 55) w.1 w.2 1).mpr
    ⟨0,by decide,fun hg => hw (Radius.shrink (by omega : 0 < d) hd hg)⟩

def entry : ℝ := 1/2^630 + 1/2^114

theorem actual (hd : 42 ≤ d) (hu : d ≤ 55) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      entry + 2786 * mass μ (danger t d g) := by
  rw [Merge.experiment]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (Overflow.inactive rows) (head rows t b hd hu)))
      (Backward.source rows t b (danger t d g))))
  intro w hw
  refine or_iff_not_imp_left.mpr fun he => ?_
  obtain ⟨ha,h₀⟩ := not_or.mp he
  exact (exact_chain t b hd w.1 w.2 (not_not.mp ha) g (not_not.mp h₀)).mp hw
end Circuit.Beyond
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
