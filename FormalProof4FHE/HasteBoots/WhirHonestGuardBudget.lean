module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardRisk

@[expose] public section
/-! Quantify the extra loss from filtering a successful producer.
For an uncapped log the excess-length event is charged separately. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGuardBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirParameters (goldExt4Size goldExt4Size_ge_pow255)
open WhirHonestRetryRisk (risk)
open WhirHonestGuardRisk (rejection pool)
open WhirLookupRegistration (Setup)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirHonestProducerPair (generate)
open WhirHonestGuardedProducer (checked)
open WhirHonestLoop (Run)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirStageReader (Spec)
open WhirPreludeTrace (events)
open WhirGroundQueries (answer)
noncomputable section

theorem numeric {q attempts E : ℕ} (le : attempts * (q * E) ≤ 2^127) :
    risk q attempts E ≤ 1 / 2^128 := by
  have nz : 0 < goldExt4Size := by decide +kernel
  rw [risk,← mul_div_assoc,← mul_div_assoc,ENNReal.div_le_iff (by positivity) (by finiteness),
    mul_comm (1 / 2^128 : ENNReal),← mul_div_assoc,mul_one,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
  exact_mod_cast (Nat.mul_le_mul_right (2^128) le).trans
    (show 2^127 * 2^128 ≤ goldExt4Size by rw [← pow_add]; exact goldExt4Size_ge_pow255)

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (u : Recipe l z s t n m k) (pr : Digest) (q attempts fuel : ℕ)
    (a : Memory) (h : Fields i k) (v : Fin 4 → Digest) (b : Chain s n m) (d : Chain t n m)

theorem bounded (le : attempts * (q * (pool u).card) ≤ 2^127) :
    law (rejection u pr q attempts fuel a h v b d) ≤ 1 / 2^128 :=
  (WhirHonestGuardRisk.bound u pr q attempts fuel a h v b d).trans (numeric le)

theorem total :
    law {w | answer (generate pr fuel attempts a u h v b d) w ≠ none ∧
        answer (checked pr fuel attempts a u h v b d) w = none} ≤
      risk q attempts (pool u).card +
        law {w | q < (events w (generate pr fuel attempts a u h v b d)).length} := by
  let p := generate pr fuel attempts a u h v b d
  let long := {w | q < (events w p).length}
  refine (measure_mono ?_).trans ((measure_union_le (rejection u pr q attempts fuel a h v b d)
    long).trans (add_le_add_left (WhirHonestGuardRisk.bound u pr q attempts fuel a h v b d) _))
  rintro w ⟨ok,no⟩
  by_cases le : (events w p).length ≤ q
  · obtain ⟨out,eq⟩ := Option.ne_none_iff_exists'.mp ok
    refine Or.inl ⟨out,events w p,le,WhirHonestCombined.observed w eq,?_⟩
    intro run
    have same := congrArg Prod.fst run
    exact (Option.some_ne_none out) (same.symm.trans no)
  · exact Or.inr (lt_of_not_ge le)

end
end FormalProof4FHE.HasteBoots.WhirHonestGuardBudget
