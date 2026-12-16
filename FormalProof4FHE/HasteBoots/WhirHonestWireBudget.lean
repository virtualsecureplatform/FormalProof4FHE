module
public import FormalProof4FHE.HasteBoots.WhirHonestMainRelease
public import FormalProof4FHE.HasteBoots.WhirHonestWireReady
public import FormalProof4FHE.HasteBoots.WhirHonestWireSafety
public import FormalProof4FHE.HasteBoots.WhirHonestMainProtection
public import FormalProof4FHE.HasteBoots.WhirHonestFoldRelease

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWireBudget
open WhirHonestFixedSampling (commands)
open WhirHonestFoldRelease (linked setup)
open WhirHonestMainProtection (Protected Rounds)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirHonestAdaptiveWire (wire select pick)
open WhirHonestAdaptiveReport (Prepared config prepared)
open WhirHonestFoldWire (Bound Opening Report Ready Base release)
open WhirHonestFoldCache (Safe)
open WhirSharedMachine (history)
open WhirRepresentative (step)
open WhirCausalVerifier (RoundReport)
open WhirAuxFork (Parent)
open WhirRootRegistration (packets)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestQueryState (State finish collectState)
open WhirHonestQueryPhases (read)
open WhirHonestQuerySchedule (Job)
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
open WhirProbeRound (total)

def Guarded (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  WhirHonestMainRelease.Guarded u recipes space aux l fields posL posR w ∧
    WhirHonestWireSafety.Safe (step u.base.k) start u.base.budget w ∧
    WhirHonestWireReady.Sampled u w (read u recipes space fields (answer pre w).1)

def allowance (q : ℕ) (d : ENNReal) :=
  ((1 / 2^81 + WhirHonestMainProtection.cost q) + WhirAdaptiveAudit.penalty q + d) +
    (total q + total q)

theorem price (q : ℕ) (hq : q ≤ 2^46) (d : ENNReal) :
    allowance q d ≤ 1 / 2^80 + d := by
  unfold allowance
  rw [show ((1 / 2^81 + WhirHonestMainProtection.cost q) + WhirAdaptiveAudit.penalty q + d) +
      (total q + total q) = 1 / 2^81 + ((WhirHonestMainProtection.cost q +
        (total q + total q)) + WhirAdaptiveAudit.penalty q) + d by ac_rfl,
    WhirHonestMainProtection.split]
  exact add_le_add ((add_le_add le_rfl (WhirProbeAudit.numeric _ hq)).trans WhirRawAudit.half.le) le_rfl

theorem aligned (positive : 0 < u.base.fuel)
    (guard : WhirHonestQueryState.preflight u.base = true) :
    ∃ e : Set World, law e + (total u.base.budget + total u.base.budget) ≤
      allowance u.base.budget ((commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel) ∧
      ∀ w ∉ e,
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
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
  let b := WhirHonestWireReady.bad u recipes space aux l fields
  have sb := WhirHonestWireReady.bound u recipes space aux l fields
  refine ⟨((e ∪ f) ∪ g) ∪ b,?_,?_⟩
  · have ef := (measure_union_le e f).trans (add_le_add se sf)
    have efg := (measure_union_le (e ∪ f) g).trans (add_le_add ef sg)
    have all := (measure_union_le ((e ∪ f) ∪ g) b).trans (add_le_add efg sb)
    exact add_le_add all le_rfl
  · intro w out matchRoot
    simp only [Set.mem_union,not_or] at out
    exact ⟨⟨he w out.1.1.1 matchRoot,hf w out.1.1.2⟩,hg w out.1.2,
      WhirHonestWireReady.anyLayout u recipes space aux l fields w positive out.2⟩

theorem unrounded (first : WhirHonestRecipeSelection.FirstOnly l)
    (positive : 0 < u.base.fuel)
    (guard : WhirHonestQueryState.preflight u.base = true) :
    ∃ e : Set World, law e + (total u.base.budget + total u.base.budget) ≤
      allowance u.base.budget ((commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel) ∧
      ∀ w ∉ e, Guarded u recipes space aux l fields posL posR w := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields posL posR positive guard
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

theorem selected (first : WhirHonestRecipeSelection.FirstOnly l)
    (positive : 0 < u.base.fuel)
    (guard : WhirHonestQueryState.preflight u.base = true) :
    ∃ e : Set World, law e + (total u.base.budget + total u.base.budget) ≤
      1 / 2^80 + (commands l u : ENNReal) * WhirHonestScalarLoss.loss u.base.fuel ∧
      ∀ w ∉ e, Guarded u recipes space aux l fields posL posR w := by
  obtain ⟨e,cost,ok⟩ := unrounded u recipes space aux l fields posL posR first positive guard
  have hq := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp guard).1
  exact ⟨e,cost.trans (price _ hq _),ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWireBudget
