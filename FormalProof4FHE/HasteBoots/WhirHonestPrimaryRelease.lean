module
public import FormalProof4FHE.HasteBoots.WhirHonestPrimaryRun

@[expose] public section
/-! Soundness on every accepted run whose joint primary replay fits. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrimaryRelease
open MeasureTheory
open WhirHonestOuterTransfer (limit)
open WhirHonestQueryRule (verifier)
open WhirHonestWireIndex (changeFixed room)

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

open WhirHonestScalarRelease (aligned)
open WhirHonestAdaptivePlan (cost)
open WhirHonestQueryState (collectState)

open WhirHonestMeasuredRelease (Reported roots tests)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestRuleRisk (violation)

open WhirHonestPrimaryRun (FitsAt transfer collected measured)
open WhirHonestMeasuredOutput (correct)

def Pass (w : World) :=
  value (verifier u recipes space aux l fields) w ≠ none ∧
    FitsAt u recipes space aux l fields (2^46) w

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
      (transfer u recipes space aux l fields hl hr _ le w ok.2 ok.1).2.2
    obtain ⟨e,price,good⟩ := WhirHonestWindowStages.covered (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr
      (roots l)
      u.base.budget ⟨left,right⟩ le_rfl gl gr hn
    obtain ⟨s,cost,safe⟩ := tests (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr
    refine ⟨e ∪ s,((measure_union_le _ _).trans (add_le_add le_rfl cost)).trans price,?_⟩
    intro v out hit
    obtain ⟨len,fit,matched⟩ := transfer u recipes space aux l fields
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

theorem output :
    law {w | incorrect u ∧ Pass u recipes space aux l fields w} ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, Pass u recipes space aux l fields w
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok.1
    have guard := preflight u recipes space aux l fields w ok
    obtain ⟨le,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard
    obtain ⟨e,se,he⟩ := correct (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr u.base.budget le_rfl hn
    refine (measure_mono ?_).trans se
    rintro v ⟨bad,hit⟩
    obtain ⟨_,fit,matched⟩ := transfer u recipes space aux l fields
      hl hr _ le v hit.2 hit.1
    by_contra out
    exact he v out fit matched bad
  · refine (measure_mono (t := ∅) ?_).trans ?_
    · intro w h
      exact (yes ⟨w,h.2⟩).elim
    · rw [measure_empty]
      exact bot_le

def overrun : Set World :=
  {w | value (verifier u recipes space aux l fields) w ≠ none ∧
    ¬ FitsAt u recipes space aux l fields (2^46) w}

theorem residual :
    law (violation u recipes space aux l fields) ≤
      1 / 2^81 + law (overrun u recipes space aux l fields) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (output u recipes space aux l fields) le_rfl))
  intro w bad
  by_cases le : FitsAt u recipes space aux l fields (2^46) w
  · exact .inl ⟨bad.1,bad.2,le⟩
  · exact .inr ⟨bad.2,le⟩

theorem smaller :
    overrun u recipes space aux l fields ⊆
      WhirHonestMeasuredOutput.overrun u recipes space aux l fields ∩
      {w | 2^46 < cost (collectState u recipes space aux l fields) w + u.base.budget} := by
  rintro w ⟨ok,miss⟩
  refine ⟨⟨ok,?_⟩,lt_of_not_ge fun h =>
    miss (collected u recipes space aux l fields _ w h ok)⟩
  apply lt_of_not_ge
  intro short
  have le := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp
      (WhirHonestMeasuredRelease.preflight u recipes space aux l fields w ⟨ok,short⟩)).1
  exact miss (measured u recipes space aux l fields _ le w ok short)

theorem staticPass (hq : limit u l ≤ 2^46) (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    Pass u recipes space aux l fields w :=
  ⟨ok,collected u recipes space aux l fields _ w
    ((Nat.add_le_add_right (WhirHonestOuterCost.collector l w u recipes space aux fields) _).trans hq) ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPrimaryRelease
