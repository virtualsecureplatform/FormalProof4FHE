module
public import FormalProof4FHE.HasteBoots.WhirHonestPrimaryAllowance
import all FormalProof4FHE.HasteBoots.WhirHonestWideRelease

@[expose] public section
/-! Use the capped collector and actual primary cost together on the unrestricted verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrimaryWindow
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (collectState)
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestPrimaryRun (FitsAt)
open WhirHonestPrimarySize (work bounds)
open WhirHonestWideRelease (collection overflow late)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestPrimaryAllowance (accepted missed residual)
open WhirHonestWidePrice (limit)
open WhirHonestWireIndex (room changeFixed)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestMeasuredRelease (Reported)

theorem output :
    law {w | incorrect u ∧ accepted u recipes space aux l fields limit w} ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
    have guard : WhirHonestQueryState.preflight u.base = true := by
      unfold verifier at ok
      split at ok
      · assumption
      · exact (ok rfl).elim
    obtain ⟨le,hn,_⟩ := (WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
      u.base.budget u.base.n).mp guard
    obtain ⟨e,se,he⟩ := WhirHonestWideRelease.correct (changeFixed limit u)
      recipes (room limit u recipes space) aux l fields hl hr u.base.budget (by
        change limit ≤ 2^128
        decide)
    have tail := (residual u recipes space aux l fields limit).trans
      (WhirHonestWidePrice.tail limit le_rfl)
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans
      ((add_le_add se tail).trans (WhirHonestWidePrice.output _ _ _ hn)))
    rintro x ⟨bad,hit⟩
    by_cases fit : FitsAt u recipes space aux l fields limit x
    · left
      obtain ⟨_,window,matched⟩ := WhirHonestPrimaryRun.transfer u recipes space aux l fields
        hl hr limit (le.trans (by decide : 2^46 ≤ limit)) x fit hit.1
      by_contra out
      exact he x out window matched bad
    · exact .inr ⟨hit,fit⟩
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun x bad => (yes ⟨x,bad.2.1⟩).elim

theorem reports :
    law {w | accepted u recipes space aux l fields (2^46) w ∧
      ¬ Reported u recipes space aux l fields w} ≤ 1 / 2^80 := by
  obtain ⟨e,price,good⟩ := WhirHonestPrimaryRelease.unrounded u recipes space aux l fields
  have tail := (residual u recipes space aux l fields (2^46)).trans
    (WhirHonestShortReserve.tail _ le_rfl)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add price tail).trans (WhirHonestShortReserve.reports _ le_rfl)))
  rintro w ⟨hit,bad⟩
  by_cases fit : FitsAt u recipes space aux l fields (2^46) w
  · exact .inl (by by_contra out; exact bad (good w out ⟨hit.1,fit⟩))
  · exact .inr ⟨hit,fit⟩

theorem joint :
    law {w | accepted u recipes space aux l fields (2^46) w ∧
      (incorrect u ∨ ¬ Reported u recipes space aux l fields w)} ≤ 1 / 2^80 := by
  by_cases bad : incorrect u
  · refine (measure_mono ?_).trans ((output u recipes space aux l fields).trans
      (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 80 ≤ 81)) _))
    exact fun _ hit => ⟨bad,hit.1.1,hit.1.2.trans (by decide : 2^46 ≤ limit)⟩
  · refine (measure_mono ?_).trans (reports u recipes space aux l fields)
    exact fun _ hit => ⟨hit.1,hit.2.resolve_left bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPrimaryWindow
