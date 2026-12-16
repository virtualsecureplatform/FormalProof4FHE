module
public import FormalProof4FHE.HasteBoots.WhirHonestWideRegistry
import all FormalProof4FHE.HasteBoots.WhirHonestWindowStages
import all FormalProof4FHE.HasteBoots.WhirHonestStageBudget
import all FormalProof4FHE.HasteBoots.WhirHonestFoldBudget

@[expose] public section
/-! Use one exception set for both stages, both folds and the shared caches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideStages
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirRepresentative (step)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

open WhirHonestWindowMatched (Fits)

open WhirHonestStageBudget (configuration generator length)
open WhirHonestWindowStages (Routes pair)
open WhirHonestWidePrice (ceiling)
open WhirHonestFoldRelease (Protected)
open WhirMerkleCache (cache bound)
open WhirSharedMachine (seen history zero_log)
open scoped Classical

private def cacheRisk (q : ℕ) := WhirUniqueScalar.risk q + WhirForkCache.budget q +
  ((q : ENNReal) * ((q : ENNReal) / 2^512) + q * (1 / 2^512))

private theorem caches {M N : Type} (step : M → OracleMachine.Command M N)
    (start : M) (q : ℕ) (pr ctx : Digest) :
    ∃ e : Set World, law e ≤ cacheRisk q ∧ ∀ w ∉ e,
      WhirHonestFoldCache.Safe step start q pr ctx w ∧ WhirHonestWireSafety.Safe step start q w := by
  obtain ⟨m,sm,hm⟩ := WhirUniqueScalar.bound step start q pr WhirGkrExecution.muTag
  obtain ⟨c,sc,hc⟩ := WhirForkCache.sound pr ctx step start q
  have a := bound step start q (fun _ _ => ∅) q 0 le_rfl
    (by intro w; simp [WhirMerkleCache.chosen])
  have b := bound step start 0 (fun _ _ => {0}) q 1 (Nat.zero_le _)
    (by intro w; simp [WhirMerkleCache.chosen])
  simp only [max_eq_left (Nat.zero_le q),max_eq_right (Nat.zero_le 1),Nat.cast_one] at a b
  refine ⟨_,(measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add sm sc))
    ((measure_union_le _ _).trans (add_le_add a b))),?_⟩
  intro w out
  simp only [Set.mem_union,not_or] at out
  refine ⟨⟨hm w out.1.1,hc w out.1.2⟩,fun h => out.2.1 (.inl h),
    fun x h => out.2.2 (.inr ⟨x,0,?_,h,?_⟩)⟩
  · simp [WhirMerkleCache.chosen]
  · simp [cache,seen,history,zero_log]

set_option exponentiation.threshold 512 in
private theorem price (q : ℕ) (hq : q = ceiling) :
    (((1 / 2^120 + 1 / 2^79) + ((q : ENNReal) * (1 / 2^135) + q * (1 / 2^135))) +
      (WhirAdaptiveJoint.budget q 20 + WhirAdaptiveJoint.budget q 20)) + cacheRisk q ≤
        1 / 2^79 + 1 / 2^82 := by
  have le : q ≤ 2^128 := by rw [hq]; decide
  have cost := WhirAdaptiveStage.numeric q le
  rw [mul_add] at cost
  have small := (ENNReal.add_le_add_iff_left (by finiteness)).mp cost
  refine (add_le_add (add_le_add le_rfl (add_le_add small small))
    (add_le_add (add_le_add le_rfl (WhirForkCache.numeric q le)) le_rfl)).trans ?_
  unfold WhirUniqueScalar.risk
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (512 : ℕ) = 256 + 256 from rfl,pow_add]
  norm_num [hq,ceiling,WhirParameters.goldExt4Size,WhirParameters.goldilocksPrime]

theorem protectedRun (cap : ℕ) (routes : Routes u) (hq : u.base.budget = ceiling)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) (hn : cap * u.base.n ≤ 2^140) :
    let _ := u.base.nz
    let pre := collectState u recipes space aux l fields
    let sel := select u recipes space fields posL posR
    let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre sel
    ∃ e : Set World, law e ≤ 1 / 2^79 + 1 / 2^82 ∧ ∀ w ∉ e,
      Fits u recipes space aux l fields posL posR cap w →
      WhirHonestAdaptiveRoot.Same pre w →
      Protected u recipes space aux l fields posL posR w ∧
      WhirHonestWireSafety.Safe (step u.base.k) joint u.base.budget w := by
  intro inst pre sel joint
  let q := u.base.budget
  let seed := answer pre (fun _ => 0)
  let ref := configuration u recipes space fields posL posR
  obtain ⟨e,se,he⟩ := WhirHonestWideRegistry.aligned u recipes space aux l fields posL posR
    cap hq hn hl hr
  obtain ⟨f,sf,hf⟩ := pair u recipes space aux l fields posL posR
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index (ref seed) routes
    (by unfold q; rw [hq]; decide) hl hr
  obtain ⟨g,sg,hg⟩ := WhirHonestFoldSelection.pair u recipes space aux l fields
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index (ref seed)
  obtain ⟨c,sc,hc⟩ := caches (step u.base.k) joint q u.base.d u.base.ctx
  have ef := (measure_union_le e f).trans (add_le_add se (le_trans le_self_add sf))
  have efg := (measure_union_le (e ∪ f) g).trans (add_le_add ef sg)
  refine ⟨((e ∪ f) ∪ g) ∪ c, (measure_union_le _ _).trans
    ((add_le_add efg sc).trans (price q hq)),?_⟩
  intro w out fit root
  simp only [Set.mem_union,not_or] at out
  obtain ⟨fold,wire⟩ := hc w out.2
  refine ⟨⟨he w out.1.1.1 fit root,?_,?_,fold⟩,wire⟩
  · have eq := WhirHonestStageBudget.same u recipes space aux l fields posL posR (ref seed)
      (ref (answer pre w)) ((generator u recipes space fields posL posR seed).trans
        (generator u recipes space fields posL posR (answer pre w)).symm)
    refine (congrFun eq w).mp ?_
    intro x hit
    exact hf w out.1.1.2 (length u.base.pow18 u.base.d u.base.ctx q pre sel w x hit)
  · have eq := WhirHonestFoldBudget.same u recipes space aux l fields posL posR (ref seed)
      (ref (answer pre w)) ((generator u recipes space fields posL posR seed).trans
        (generator u recipes space fields posL posR (answer pre w)).symm)
    refine (congrFun eq w).mp ?_
    intro x hit
    exact hg w out.1.2 (length u.base.pow18 u.base.d u.base.ctx q pre sel w x hit)

end
end FormalProof4FHE.HasteBoots.WhirHonestWideStages
