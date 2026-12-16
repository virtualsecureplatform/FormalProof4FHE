module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldSelection
public import FormalProof4FHE.HasteBoots.WhirHonestFoldRecovery
public import FormalProof4FHE.HasteBoots.WhirHonestStageBudget
import all FormalProof4FHE.HasteBoots.WhirHonestStageBudget

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldBudget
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
open WhirHonestFoldSelection (result)
open WhirHonestStageBudget (configuration)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)
    {a : ℕ} (cfg : Config 15 2 13 106 a)

private theorem price {e f : Set World} {q : ℕ} (hq : q ≤ 2^128)
    (h : law e + WhirHonestStageBudget.remaining q ≤ 1 / 2^81)
    (k : law f ≤ WhirAdaptiveJoint.budget q 20 + WhirAdaptiveJoint.budget q 20) :
    law (e ∪ f) + (q : ENNReal) * (1 / 2^135) ≤ 1 / 2^81 := by
  have cost := WhirAdaptiveStage.numeric q hq
  rw [mul_add] at cost
  have small := (ENNReal.add_le_add_iff_left (by finiteness)).mp cost
  refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
  rw [add_assoc]
  apply le_trans _ h
  refine add_le_add le_rfl ((add_le_add (k.trans (add_le_add small small)) le_rfl).trans ?_)
  unfold WhirHonestStageBudget.remaining
  refine le_trans ?_ le_self_add
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

def stage (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∀ x, (history (step u.base.k) u.base.budget joint w).1 = .inr (some x) →
    result u recipes space aux l fields (step u.base.k) joint u.base.budget u.base.d u.base.ctx
      u.base.index cfg w

private theorem same (c d : Config 15 2 13 106 a) (eq : c.w = d.w) :
    stage u recipes space aux l fields posL posR c = stage u recipes space aux l fields posL posR d := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

set_option maxHeartbeats 500000 in
theorem aligned (guard : preflight u.base = true) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^135) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      let st := answer (collectState u recipes space aux l fields) w
      let c := configuration u recipes space fields posL posR st
      valid u recipes space aux l fields posL posR w (actual u recipes space fields st) ∧
      WhirHonestStageBudget.stage u recipes space aux l fields posL posR c w ∧
      stage u recipes space aux l fields posL posR c w := by
  let _ := u.base.nz
  let q := u.base.budget
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields posL posR
  let joint := program u.base.pow18 u.base.d u.base.ctx q pre choose
  let seed := answer pre (fun _ => 0)
  let ref := configuration u recipes space fields posL posR
  have hq := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp guard).1
  obtain ⟨e,se,he⟩ := WhirHonestStageBudget.aligned u recipes space aux l fields posL posR guard
  obtain ⟨f,sf,hf⟩ := WhirHonestFoldSelection.pair u recipes space aux l fields
    (step u.base.k) joint q u.base.d u.base.ctx u.base.index (ref seed)
  refine ⟨e ∪ f,price (hq.trans (by decide)) se sf,?_⟩
  intro w out matchRoot st c
  obtain ⟨v,h⟩ := he w (fun a => out (.inl a)) matchRoot
  refine ⟨v,h,?_⟩
  have eq := same u recipes space aux l fields posL posR (ref seed) c
    ((WhirHonestStageBudget.generator u recipes space fields posL posR seed).trans
      (WhirHonestStageBudget.generator u recipes space fields posL posR st).symm)
  rw [← eq]
  intro x hit
  exact hf w (fun a => out (.inr a))
    (WhirHonestStageBudget.length u.base.pow18 u.base.d u.base.ctx q pre choose w x hit)

theorem selected (first : FirstOnly l) (guard : preflight u.base = true) :
    ∃ e : Set World, law e + (u.base.budget : ENNReal) * (1 / 2^135) ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      let st := answer (collectState u recipes space aux l fields) w
      let c := configuration u recipes space fields posL posR st
      valid u recipes space aux l fields posL posR w (actual u recipes space fields st) ∧
      WhirHonestStageBudget.stage u recipes space aux l fields posL posR c w ∧
      stage u recipes space aux l fields posL posR c w := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields posL posR guard
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldBudget
