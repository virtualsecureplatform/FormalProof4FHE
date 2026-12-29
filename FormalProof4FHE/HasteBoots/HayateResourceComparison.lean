module
public import FormalProof4FHE.HasteBoots.HayateConcrete
public import FormalProof4FHE.HasteBoots.HayateFullEvents

@[expose] public section
/-!
# Comparing a VC guarantee at a common success threshold

A cost comparison needs a bound on calls represented by the
reference resources. The result takes that accounting as a
premise. The acceptance error includes any explicitly budgeted
difference between the modeled and external decisions.
-/
namespace FormalProof4FHE.HasteBoots.HayateResourceComparison

open HayateConcrete (error)
open HayateFullEvents (event Holds)
open HayateXofReader (Verifier)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateFinitePath (Reads)
open scoped Classical
noncomputable section

structure Budget where
  proverCalls : ℕ
  verifierCalls : ℕ

def Budget.error (b : Budget) := HayateConcrete.error b.proverCalls b.verifierCalls

theorem excludes {p v : ℕ} (reference : Budget) (gap success threshold : ℝ)
    (prover : p ≤ reference.proverCalls) (verifier : v ≤ reference.verifierCalls)
    (bound : success ≤ gap + error p v)
    (strict : gap + reference.error < threshold) :
    success < threshold :=
  lt_of_le_of_lt (bound.trans (add_le_add le_rfl (HayateConcrete.monotone prover verifier))) strict

/-- The work charge per call and the bound on simultaneous calls
are supplied by the chosen implementation and cost model. -/
structure Limits where
  work : ℕ
  depth : ℕ
  simultaneous : ℕ
  charge : ℕ
  positive : 0 < charge

def Limits.calls (r : Limits) := min (r.work / r.charge) (r.depth * r.simultaneous)

theorem count (r : Limits) (q : ℕ)
    (work : q * r.charge ≤ r.work) (depth : q ≤ r.depth * r.simultaneous) :
    q ≤ r.calls :=
  le_min ((Nat.le_div_iff_mul_le r.positive).mpr work) depth

theorem excludesWithLimits (r : Limits) {q v limit : ℕ} (gap success threshold : ℝ)
    (work : q * r.charge ≤ r.work) (depth : q ≤ r.depth * r.simultaneous)
    (verify : v ≤ limit) (bound : success ≤ gap + error q v)
    (strict : gap + error r.calls limit < threshold) :
    success < threshold :=
  excludes ⟨r.calls,limit⟩ gap success threshold (count r q work depth) verify bound strict

section
variable {n l : ℕ} {S B : Type} [Fintype B] [DecidableEq B]
    (v : Verifier n S) (steps : ℕ) (p : Circuit n l B) (q : ℕ)
    (init : Work (D n) (X n) B → S) (verify : S → Prop)
    (read : Reads v steps init verify)

local notation "mass" => event v steps p q init verify

include read in
/-- Each attempt is an event in the same experiment. Per-attempt
bounds are unconditional and may account for the earlier transcript. -/
theorem attempts {ι : Type} (attempts : Finset ι) (bad : ι → S → Prop) :
    mass (fun s => ∃ i ∈ attempts, bad i s) ≤ ∑ i ∈ attempts, mass (bad i) := by
  classical
  induction attempts using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false,Finset.sum_empty]
    unfold event HayateFull.probability
    have h : ∀ w, HayateFiniteRead.cost p q
        (HayateFull.loss v steps init verify id (fun _ => False)) w = 0 := by
      intro w
      simp [HayateFiniteRead.cost,HayateFull.loss,HayateWave.mass,HayateWave.cut]
    simp only [h,MeasureTheory.integral_zero,le_refl]
  | @insert i rest fresh ih =>
    rw [Finset.sum_insert fresh]
    refine (HayateFullEvents.split v steps p q init verify read (bad i)
      (fun s => ∃ j ∈ rest, bad j s) ?_).trans (add_le_add le_rfl ih)
    intro world input
    dsimp only
    intro _
    rintro ⟨j,mem,witness⟩
    rcases Finset.mem_insert.mp mem with rfl|old
    · exact Or.inl witness
    exact Or.inr ⟨j,old,witness⟩

end
end
end FormalProof4FHE.HasteBoots.HayateResourceComparison
