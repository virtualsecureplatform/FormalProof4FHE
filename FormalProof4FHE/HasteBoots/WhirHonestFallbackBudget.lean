module
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackRun

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFallbackBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestWireBudget (allowance Guarded)
open WhirHonestWireRun (Matched)
open WhirAdaptiveAudit (penalty)
open WhirPriorScalars (rate)
open WhirProbeRound (total)
open WhirHonestScalarAllowance (numeric)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed compiled)
open WhirGroundQueries (answer)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestStageBudget (configuration)
open WhirHonestAdaptiveRegistry (valid actual)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

theorem guess (q : ℕ) (hq : q ≤ 2^46) : rate q 1 ≤ 1 / 2^106 := by
  have h : rate q 1 ≤ rate (2^46) 1 := by unfold rate; gcongr
  refine h.trans ?_
  unfold rate
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem price (q : ℕ) (hq : q ≤ 2^46) :
    allowance q (rate q 1) ≤ 1 / 2^80 := by
  unfold allowance
  let d := rate q 1
  rw [show ((1 / 2^81 + WhirHonestMainProtection.cost q) + penalty q + d) +
      (total q + total q) = 1 / 2^81 + ((WhirHonestMainProtection.cost q +
        (total q + total q)) + penalty q + d) by ac_rfl,
    WhirHonestMainProtection.split]
  exact (add_le_add le_rfl ((add_le_add le_rfl (guess q hq)).trans
    (numeric q hq))).trans WhirRawAudit.half.le

theorem covered (room : WhirHonestFourRoots.budget l ≤ u.base.budget)
    (guard : WhirHonestQueryState.preflight u.base = true) :
    ∃ e : Set World, law e + (total u.base.budget + total u.base.budget) ≤
      allowance u.base.budget (rate u.base.budget 1) ∧
      ∀ w ∉ e, Matched u recipes space aux l fields posL posR w →
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w ∧
      Guarded u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  have hq := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp guard).1
  obtain ⟨e,se,he⟩ := WhirHonestFoldRelease.aligned u recipes space aux l fields posL posR guard
  obtain ⟨f,sf,hf⟩ := WhirHonestMainProtection.selected u recipes space aux l fields start
  obtain ⟨g,sg,hg⟩ := WhirHonestWireSafety.protect (step u.base.k) start u.base.budget hq
  obtain ⟨b,sb,hb⟩ := WhirHonestFallbackRun.charge u recipes space aux l fields posL posR room
  refine ⟨((e ∪ f) ∪ g) ∪ b,?_,?_⟩
  · have ef := (measure_union_le e f).trans (add_le_add se sf)
    have efg := (measure_union_le (e ∪ f) g).trans (add_le_add ef sg)
    have all := (measure_union_le ((e ∪ f) ∪ g) b).trans (add_le_add efg sb)
    exact add_le_add all le_rfl
  · intro w out hit
    simp only [Set.mem_union,not_or] at out
    obtain ⟨matchRoot,ok⟩ := hb w out.2 hit
    exact ⟨matchRoot,⟨he w out.1.1.1 matchRoot,hf w out.1.1.2⟩,hg w out.1.2,ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFallbackBudget
