module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredRun

@[expose] public section
/-! Bound joint events on the original verifier using the observed transcript length. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMeasuredRelease
open MeasureTheory
open WhirHonestOuterTransfer (limit)
open WhirHonestQueryRule (verifier)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWireBudget (Guarded)
open WhirHonestWireRun (Matched)
open WhirHonestScalarSelection (Selected)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestScalarRelease (Report aligned)
open WhirHonestAdaptivePlan (cost)
open WhirHonestQueryState (collectState)
open WhirHonestAdaptiveWire (select)
open WhirHonestOuterRun (core)
open WhirProbeRound (total)

theorem roots : WhirHonestFourRoots.budget l ≤ 2^46 := by
  have one (i : WhirGroupSlots.Row) : WhirHonestRootSelector.Row.cost l i ≤ 2^16 := by
    unfold WhirHonestRootSelector.Row.cost
    split <;> decide
  unfold WhirHonestFourRoots.budget WhirHonestFourRoots.total
  exact (Nat.add_le_add (one 0) (Nat.add_le_add (one 1) (Nat.add_le_add (one 2) (one 3)))).trans
    (by decide)

private theorem forPrefix (pre : OracleProgram.Program WhirHonestQueryState.State)
    (guard : WhirHonestNonceScope.Guarded pre) (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) :
    ∃ e : Set World, law e ≤ total u.base.budget + total u.base.budget ∧
      ∀ w ∉ e, cost pre w ≤ u.base.budget →
        WhirHonestScalarSelection.OnPrefix u recipes space fields hl hr pre w := by
  let _ := u.base.nz
  exact WhirHonestScalarSelection.both u pre
    (fun st => core u.base.pow18 u.base.d u.base.ctx u.base.budget
      (select u recipes space fields hl hr st))
    (fun st => WhirHonestQueryPhases.read u recipes space fields st.1)
    guard

theorem tests (hl : 0 < u.base.gl) (hr : 0 < u.base.gr) :
    ∃ e : Set World, law e ≤ total u.base.budget + total u.base.budget ∧
      ∀ w ∉ e, cost (collectState u recipes space aux l fields) w ≤ u.base.budget →
        Selected u recipes space aux l fields hl hr w :=
  forPrefix u recipes space fields (collectState u recipes space aux l fields)
    (WhirHonestNonceState.guarded u recipes space aux l fields) hl hr

def Pass (w : World) :=
  value (verifier u recipes space aux l fields) w ≠ none ∧
    cost (verifier u recipes space aux l fields) w ≤ 2^46

def Reported (w : World) :=
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    Report (changeFixed (2^46) u) recipes (room (2^46) u recipes space) aux l fields hl hr w

theorem preflight (w : World) (ok : Pass u recipes space aux l fields w) :
    WhirHonestQueryState.preflight u.base = true := by
  have hit := ok.1
  unfold verifier at hit
  split at hit
  · assumption
  · exact (hit rfl).elim

theorem unrounded :
    ∃ e : Set World, law e ≤
      WhirHonestWireBudget.allowance (2^46)
        (WhirPriorScalars.rate (2^46) 1) ∧
      ∀ w ∉ e,
      Pass u recipes space aux l fields w →
        Reported u recipes space aux l fields w := by
  by_cases yes : ∃ w, Pass u recipes space aux l fields w
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok.1
    have guard := preflight u recipes space aux l fields w ok
    have ⟨le,hn,_⟩ := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard)
    obtain ⟨ab,right⟩ := Bool.and_eq_true_iff.mp guard
    have left := (Bool.and_eq_true_iff.mp ab).2
    obtain ⟨gl,gr⟩ := WhirHonestWindowMatched.groups (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr le_rfl w
      (WhirHonestMeasuredRun.transfer u recipes space aux l fields hl hr _ le w ok.2 ok.1).2.2
    obtain ⟨e,price,good⟩ := WhirHonestWindowStages.covered (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr
      (roots l)
      u.base.budget ⟨left,right⟩ le_rfl gl gr hn
    obtain ⟨s,cost,safe⟩ := tests (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr
    refine ⟨e ∪ s,((measure_union_le _ _).trans (add_le_add le_rfl cost)).trans price,?_⟩
    intro v out hit
    obtain ⟨len,fit,matched⟩ := WhirHonestMeasuredRun.transfer u recipes space aux l fields
      hl hr _ le v hit.2 hit.1
    obtain ⟨same,ready⟩ := good v (fun h => out (.inl h)) fit matched
    exact ⟨hl,hr,aligned (changeFixed (2^46) u) recipes (room (2^46) u recipes space)
      aux l fields hl hr v same matched ready (safe v (fun h => out (.inr h)) len)⟩
  · exact ⟨∅,by rw [measure_empty]; exact bot_le,fun w _ ok => (yes ⟨w,ok⟩).elim⟩

theorem anyLayout :
    law {w | Pass u recipes space aux l fields w ∧
      ¬ Reported u recipes space aux l fields w} ≤ 1 / 2^80 := by
  obtain ⟨e,cost,good⟩ := unrounded u recipes space aux l fields
  refine (measure_mono ?_).trans (cost.trans (WhirHonestFallbackBudget.price _ le_rfl))
  intro w fail
  by_contra out
  exact fail.2 (good w out fail.1)

end
end FormalProof4FHE.HasteBoots.WhirHonestMeasuredRelease
