module
public import FormalProof4FHE.HasteBoots.WhirHonestWindowReport
import all FormalProof4FHE.HasteBoots.WhirHonestStageSelection
import all FormalProof4FHE.HasteBoots.WhirHonestStageBudget
import all FormalProof4FHE.HasteBoots.WhirHonestFoldBudget

@[expose] public section
/-! Keep the two stage checks independent of the enlarged history length. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowStages
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (State collectState preflight)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary Config)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program Selection)
open WhirHonestAdaptiveWire (select)
open WhirHonestAdaptiveRegistry (valid actual)
open WhirHonestRecipeSelection (FirstOnly)
open WhirRepresentative (step)
open WhirSharedMachine (history)
open WhirHonestStageSelection (result)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestWindowMatched (Fits)
open WhirHonestQuerySchedule (fixed)
open WhirHonestStageSelection (protect left right finishPair)
open WhirHonestStageBudget (remaining stage configuration generator same price length)

def Routes := WhirGuardedWitness.stage u.base.l = true ∧ WhirGuardedWitness.stage u.base.z = true

private theorem pair {M N : Type} {a : ℕ}
    (step : M → OracleMachine.Command M N) (start : M) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)
    (guard : Routes u) (hq : q ≤ 2^128)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    ∃ e : Set World,
      law e + ((q : ENNReal) * (1 / 2^183) + q * (1 / 2^183)) ≤
        q * (1 / 2^135 : ENNReal) + q * (1 / 2^135) ∧
      ∀ w ∉ e, (path (collectState u recipes space aux l fields) w).length ≤ q →
        result u recipes space aux l fields step start q pr ctx index cfg posL posR w := by
  obtain ⟨b,r⟩ := guard
  obtain ⟨x,sx,hx⟩ := protect u recipes space aux l fields
    (fun par => WhirTableInput.groups u.base.left u.base.rl posL par.aux)
    step start q pr ctx index cfg u.base.l (size := fun j => (fixed u j).base.pl)
    (fun j => (fixed u j).base.l) (left u) b hq hl
  obtain ⟨y,sy,hy⟩ := protect u recipes space aux l fields
    (fun par => WhirTableInput.groups u.base.right u.base.rr posR par.aux)
    step start q pr ctx index cfg u.base.z (size := fun j => (fixed u j).base.pk)
    (fun j => (fixed u j).base.z) (right u) r hq hr
  refine ⟨x ∪ y,(add_le_add (measure_union_le _ _) le_rfl).trans ?_,?_⟩
  · rw [add_add_add_comm]
    exact add_le_add sx sy
  intro w out le
  exact finishPair u recipes space aux l fields step start q pr ctx index cfg posL posR w
    (hx w (fun h => out (.inl h)) le) (hy w (fun h => out (.inr h)) le)


variable {a : ℕ} (cfg : Config 15 2 13 106 a)
private theorem stages (routes : Routes u) (hq : u.base.budget ≤ 2^46)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    let q := u.base.budget
    ∃ f : Set World,
      law f + ((q : ENNReal) * (1 / 2^183) + q * (1 / 2^183)) ≤
        q * (1 / 2^135 : ENNReal) + q * (1 / 2^135) ∧
      ∀ w ∉ f, stage u recipes space aux l fields posL posR cfg w := by
  let _ := u.base.nz
  intro q
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields posL posR
  let joint := program u.base.pow18 u.base.d u.base.ctx q pre choose
  obtain ⟨f,sf,hf⟩ := pair u recipes space aux l fields posL posR
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index cfg routes
    (hq.trans (by decide)) hl hr
  refine ⟨f,sf,?_⟩
  intro w out x hit
  exact hf w out (length u.base.pow18 u.base.d u.base.ctx q pre choose w x hit)

theorem aligned (cap : ℕ) (routes : Routes u) (hq : u.base.budget ≤ 2^46)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + remaining u.base.budget ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      let st := answer (collectState u recipes space aux l fields) w
      valid u recipes space aux l fields posL posR w (actual u recipes space fields st) ∧
      stage u recipes space aux l fields posL posR
        (configuration u recipes space fields posL posR st) w := by
  let seed := answer (collectState u recipes space aux l fields) (fun _ => 0)
  let ref := configuration u recipes space fields posL posR
  obtain ⟨e,se,he⟩ := WhirHonestWindowReport.aligned u recipes space aux l fields posL posR
    cap hq hn hl hr
  obtain ⟨f,sf,hf⟩ := stages u recipes space aux l fields posL posR (ref seed) routes hq hl hr
  refine ⟨e ∪ f,price se sf,?_⟩
  intro w out fit matchRoot st
  have v := he w (fun h => out (.inl h)) fit matchRoot
  have h := hf w (fun h => out (.inr h))
  have eq := same u recipes space aux l fields posL posR (ref seed) (ref st)
    ((generator u recipes space fields posL posR seed).trans
      (generator u recipes space fields posL posR st).symm)
  rw [eq] at h
  exact ⟨v,h⟩


open WhirHonestFoldRelease (Protected)
open WhirHonestWireBudget (allowance Guarded)
open WhirHonestWireRun (Matched)
open WhirPriorScalars (rate)
open WhirProbeRound (total)

theorem folded (cap : ℕ) (routes : Routes u) (hq : u.base.budget ≤ 2^46)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^135) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      let st := answer (collectState u recipes space aux l fields) w
      let c := configuration u recipes space fields posL posR st
      valid u recipes space aux l fields posL posR w (actual u recipes space fields st) ∧
      WhirHonestStageBudget.stage u recipes space aux l fields posL posR c w ∧
      WhirHonestFoldBudget.stage u recipes space aux l fields posL posR c w := by
  let _ := u.base.nz
  let q := u.base.budget
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields posL posR
  let joint := program u.base.pow18 u.base.d u.base.ctx q pre choose
  let seed := answer pre (fun _ => 0)
  let ref := configuration u recipes space fields posL posR
  obtain ⟨e,se,he⟩ := aligned u recipes space aux l fields posL posR cap routes hq hl hr hn
  obtain ⟨f,sf,hf⟩ := WhirHonestFoldSelection.pair u recipes space aux l fields
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index (ref seed)
  refine ⟨e ∪ f,WhirHonestFoldBudget.price (hq.trans (by decide)) se sf,?_⟩
  intro w out fit matchRoot st c
  obtain ⟨v,h⟩ := he w (fun a => out (.inl a)) fit matchRoot
  refine ⟨v,h,?_⟩
  have eq := WhirHonestFoldBudget.same u recipes space aux l fields posL posR (ref seed) c
    ((WhirHonestStageBudget.generator u recipes space fields posL posR seed).trans
      (WhirHonestStageBudget.generator u recipes space fields posL posR st).symm)
  rw [← eq]
  intro x hit
  exact hf w (fun a => out (.inr a))
    (WhirHonestStageBudget.length u.base.pow18 u.base.d u.base.ctx q pre choose w x hit)

theorem protectedRun (cap : ℕ) (routes : Routes u) (hq : u.base.budget ≤ 2^46)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e ≤ 1 / 2^81 ∧
      ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      Protected u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  obtain ⟨e,se,he⟩ := folded u recipes space aux l fields posL posR cap routes hq hl hr hn
  obtain ⟨f,sf,hf⟩ := WhirHonestFoldCache.bound (step u.base.k) start u.base.budget
    u.base.d u.base.ctx hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans ((add_le_add le_rfl (sf.trans ?_)).trans se),?_⟩
  · exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left
      (pow_le_pow_right₀ (by norm_num) (by decide : 135 ≤ 200)) _) bot_le
  intro w out fit matchRoot
  obtain ⟨v,h,g⟩ := he w (fun b => out (.inl b)) fit matchRoot
  exact ⟨v,h,g,hf w (fun b => out (.inr b))⟩

theorem covered (room : WhirHonestFourRoots.budget l ≤ u.base.budget)
    (cap : ℕ) (routes : Routes u) (hq : u.base.budget ≤ 2^46)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    ∃ e : Set World, law e + (total u.base.budget + total u.base.budget) ≤
      allowance u.base.budget (rate u.base.budget 1) ∧
      ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w → Matched u recipes space aux l fields posL posR w →
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w ∧
      Guarded u recipes space aux l fields posL posR w := by
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let sel := select u recipes space fields posL posR
  let start := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
  obtain ⟨e,se,he⟩ := protectedRun u recipes space aux l fields posL posR cap routes hq hl hr hn
  obtain ⟨f,sf,hf⟩ := WhirHonestMainProtection.selected u recipes space aux l fields start
  obtain ⟨g,sg,hg⟩ := WhirHonestWireSafety.protect (step u.base.k) start u.base.budget hq
  obtain ⟨b,sb,hb⟩ := WhirHonestFallbackRun.charge u recipes space aux l fields posL posR room
  refine ⟨((e ∪ f) ∪ g) ∪ b,?_,?_⟩
  · have ef := (measure_union_le e f).trans (add_le_add se sf)
    have efg := (measure_union_le (e ∪ f) g).trans (add_le_add ef sg)
    have all := (measure_union_le ((e ∪ f) ∪ g) b).trans (add_le_add efg sb)
    exact add_le_add all le_rfl
  · intro w out fit hit
    simp only [Set.mem_union,not_or] at out
    obtain ⟨matchRoot,ok⟩ := hb w out.2 hit
    exact ⟨matchRoot,⟨he w out.1.1.1 fit matchRoot,hf w out.1.1.2⟩,hg w out.1.2,ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowStages
