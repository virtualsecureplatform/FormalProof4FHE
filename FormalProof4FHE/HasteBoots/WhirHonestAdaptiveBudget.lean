module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRounds

@[expose] public section
/-! Only cache and seed reconstruction pay for the range of the plan selector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Separated)
open WhirHonestAdaptiveRounds (Plan residual fixed_residual price sound capped)
open WhirHonestQueryState (State collectState)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open scoped Classical
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Plan n m k g) (plans : Finset (Plan n m k g))

def missed : Set World := {u |
  let v := choose (answer pre u)
  v ∈ plans ∧ ¬ sound v u}

private theorem union_bound {V : Type} (f : World → V) (bad : V → Set World)
    (cap pass : V → World → Prop) (fee rate : ENNReal) (vs : Finset V)
    (cost : ∀ v ∈ vs, law (bad v) ≤ rate) (small : ∀ v ∈ vs, ∀ u, cap v u)
    (guarded : ∃ exc : Set World, law exc ≤ fee ∧
      ∀ u ∉ exc, let v := f u
        u ∉ bad v → cap v u → pass v u) :
    law {u | let v := f u; v ∈ vs ∧ ¬ pass v u} ≤ fee + (vs.card : ENNReal) * rate := by
  obtain ⟨e,se,ok⟩ := guarded
  have bound := measure_biUnion_finset_le (μ := law) vs bad
  refine (measure_mono ?_).trans ((measure_union_le e _).trans
    (add_le_add se (bound.trans ?_)))
  · rintro u ⟨mem,no⟩
    apply or_iff_not_imp_left.mpr
    intro out
    have loss : u ∈ bad (f u) := by_contra fun clean => no (ok u out clean (small _ mem u))
    exact Set.mem_iUnion₂.mpr ⟨_,mem,loss⟩
  · simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum cost

theorem range_bound (sep : Separated pre) (hq : ∀ v ∈ plans, v.q ≤ 2^46) :
    law (missed pre choose plans) ≤ price (2^46) g +
      (plans.card : ENNReal) * (1 / 2^369 + 1 / 2^163) := by
  refine union_bound (fun u => choose (answer pre u)) residual (fun v => capped v (2^46))
    sound _ _ plans (fun v hv => fixed_residual v (hq v hv)) ?_
    (WhirHonestAdaptiveRounds.machine pre choose sep (2^46))
  exact fun v mem u t ht =>
    (WhirCausalQueries.within_all v.pr v.pub v.z v.q v.fuel v.init u t ht).trans (hq v mem)

open WhirCausalQueries (sumPrice nonneg)

theorem overhead (r : ℕ) (size : r ≤ 2^76) (grind : g = 17 ∨ g = 18) :
    price (2^46) g + (r : ENNReal) * (1 / 2^369 + 1 / 2^163) ≤ 1 / 2^(67+g) := by
  have bound : (2^46 : ℚ) * sumPrice g + 2^76 * (1 / 2^369 + 1 / 2^163) ≤ 1 / 2^(67+g) := by
    rcases grind with rfl | rfl <;> decide +kernel
  have pos : 0 ≤ (sumPrice g : ℝ) := by
    exact_mod_cast add_nonneg (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
      (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)] at h
  simp only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^369),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^(67+g)),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^163),ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h
  simp only [price,Nat.cast_pow,Nat.cast_ofNat]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast size : (r : ENNReal) ≤ 2^76) bot_le)).trans h

theorem numeric (sep : Separated pre) (hq : ∀ v ∈ plans, v.q ≤ 2^46)
    (size : plans.card ≤ 2^76) (grind : g = 17 ∨ g = 18) :
    law (missed pre choose plans) ≤ 1 / 2^(67+g) := by
  exact (range_bound pre choose plans sep hq).trans (overhead _ size grind)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q h : ℕ} (aux : Auxiliary S R q h) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem state (select : State → Plan n m k g) (hq : ∀ v ∈ plans, v.q ≤ 2^46)
    (size : plans.card ≤ 2^76) (grind : g = 17 ∨ g = 18) :
    law (missed (collectState u recipes space aux l fields) select plans) ≤ 1 / 2^(67+g) :=
  numeric _ select plans (WhirHonestNonceState.domains u recipes space aux l fields) hq size grind

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBudget
