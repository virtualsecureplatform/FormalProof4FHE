module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredRelease

@[expose] public section
/-! Public outputs and the residual probability of command overruns. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMeasuredOutput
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

open WhirHonestMeasuredRelease (Pass Reported)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestRuleRisk (violation)

theorem correct (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (b : ℕ) (hq : u.base.budget ≤ 2^46) (hn : b * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      WhirHonestWindowMatched.Fits u recipes space aux l fields hl hr b w →
      Matched u recipes space aux l fields hl hr w → ¬ incorrect u := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields hl hr
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveOpening.machineWindow u.base.pow18 u.base.d u.base.ctx
    u.base.budget pre choose b (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  refine ⟨e,se.trans (WhirHonestWindowPrice.numeric _ _ _ _ hq hn),?_⟩
  rintro w out fit ⟨⟨a,p,o⟩,_,hit⟩ bad
  obtain ⟨⟨_,ext,_,_,zero,gates⟩,_⟩ := he w out fit a p o hit
  exact bad (WhirPbsRelation.correct (a := ext.base 0) (g := ext.base 3) ⟨zero,gates⟩
    (WhirHonestAdaptiveOutput.installed u recipes space fields hl hr
      (WhirGroundQueries.answer pre w) a))

theorem output :
    law {w | incorrect u ∧ Pass u recipes space aux l fields w} ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, Pass u recipes space aux l fields w
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok.1
    have guard := WhirHonestMeasuredRelease.preflight u recipes space aux l fields w ok
    obtain ⟨le,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard
    obtain ⟨e,se,he⟩ := correct (changeFixed (2^46) u)
      recipes (room (2^46) u recipes space) aux l fields hl hr u.base.budget le_rfl hn
    refine (measure_mono ?_).trans se
    rintro v ⟨bad,hit⟩
    obtain ⟨_,fit,matched⟩ := WhirHonestMeasuredRun.transfer u recipes space aux l fields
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
    2^46 < cost (verifier u recipes space aux l fields) w}

theorem residual :
    law (violation u recipes space aux l fields) ≤
      1 / 2^81 + law (overrun u recipes space aux l fields) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (output u recipes space aux l fields) le_rfl))
  intro w bad
  rcases le_or_gt (cost (verifier u recipes space aux l fields) w) (2^46) with le|gt
  · exact .inl ⟨bad.1,bad.2,le⟩
  · exact .inr ⟨bad.2,gt⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestMeasuredOutput
