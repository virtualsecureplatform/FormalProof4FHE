module
public import FormalProof4FHE.HasteBoots.WhirHonestWireReport
public import FormalProof4FHE.HasteBoots.WhirHonestWireFuel

@[expose] public section
/-! Account for accepted outer runs at the combined budget, reserving both scalar round losses. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireRisk
open MeasureTheory
open WhirHonestOuterTransfer (limit)
open WhirHonestQueryRule (verifier)
open WhirHonestWireIndex (changeFixed room)
open WhirHonestWireReport (Report release)
open WhirHonestFixedSampling (commands)
open WhirProbeRound (total)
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

def ConditionalReport (w : World) :=
  ∃ (hl : 0 < u.base.gl) (hr : 0 < u.base.gr),
    Report (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
      aux l fields hl hr w

private theorem reserve (q : ℕ) (hq : q ≤ 2^46) : total q + total q ≤ 1 / 2^80 := by
  have le : total q + total q ≤ WhirProbePrice.extra q := by
    rw [← WhirHonestMainProtection.split]
    exact le_add_self
  have half : total q + total q ≤ 1 / 2^81 :=
    le.trans (le_trans le_self_add (WhirProbeAudit.numeric _ hq))
  exact (le_trans le_self_add (add_le_add half le_rfl)).trans WhirRawAudit.half.le

theorem selected (first : FirstOnly l)
    (hq : limit u l ≤ 2^46) (hn : limit u l * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + (total (limit u l) + total (limit u l)) ≤
      1 / 2^80 + (commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel ∧
      ∀ w ∉ e, value (verifier u recipes space aux l fields) w ≠ none →
        ConditionalReport u recipes space aux l fields w := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    obtain ⟨hl,hr⟩ := WhirHonestOuterRisk.groups u recipes space aux l fields w ok
    have fuel := WhirHonestWireFuel.accepted u recipes space aux l fields w ok
    have guard : WhirHonestQueryState.preflight u.base = true := by
      unfold verifier at ok
      split at ok
      · assumption
      · exact (ok rfl).elim
    obtain ⟨e,price,good⟩ := WhirHonestWireBudget.selected (changeFixed (limit u l) u)
      recipes (room (limit u l) u recipes space) aux l fields hl hr first fuel
      (WhirHonestWireLift.guarded (limit u l) u hq hn guard)
    refine ⟨e,price,?_⟩
    intro v out hit
    exact ⟨hl,hr,release (changeFixed (limit u l) u) recipes (room (limit u l) u recipes space)
      aux l fields hl hr v first
      (WhirHonestWireRun.transfer u recipes space aux l fields hl hr v hit) (good v out)⟩
  · refine ⟨∅,?_,fun w _ ok => (yes ⟨w,ok⟩).elim⟩
    rw [measure_empty,zero_add]
    exact (reserve _ hq).trans le_self_add

end
end FormalProof4FHE.HasteBoots.WhirHonestWireRisk
