module
public import FormalProof4FHE.HasteBoots.WhirHonestStageSelection
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveReceipts

@[expose] public section
/-! Pay for both adaptive stage cancellation checks from the original reserve. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageBudget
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
    {a : ℕ} (cfg : Config 15 2 13 106 a)

def remaining (q : ℕ) := (q : ENNReal) * (1 / 2^134) +
  (q * (1 / 2^183) + q * (1 / 2^183))

private theorem price {e f : Set World} {q : ℕ}
    (h : law e + (q : ENNReal) * (1 / 2^133) ≤ 1 / 2^81)
    (k : law f + ((q : ENNReal) * (1 / 2^183) + q * (1 / 2^183)) ≤
      q * (1 / 2^135 : ENNReal) + q * (1 / 2^135)) :
    law (e ∪ f) + remaining q ≤ 1 / 2^81 := by
  have eq : (q : ENNReal) * (1 / 2^135) + q * (1 / 2^135) + q * (1 / 2^134) =
      q * (1 / 2^133) := by
    rw [← mul_add,← mul_add]
    congr 1
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
      ENNReal.toReal_one,ENNReal.toReal_ofNat]
    norm_num
  refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
  unfold remaining
  rw [add_assoc,add_comm ((q : ENNReal) * (1 / 2^134)),← add_assoc (law f)]
  apply le_trans _ h
  exact add_le_add le_rfl ((add_le_add k le_rfl).trans_eq eq)

private theorem length {br ks : WhirLookupRegistration.Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q : ℕ) (pre : OracleProgram.Program State)
    (choose : State → Selection br ks index n m k) (w : World) (x : WhirForkVerifier.Result k)
    (hit : (history (step k) q (program pow18 pr ctx q pre choose) w).1 = .inr (some x)) :
    (path pre w).length ≤ q := by
  have h := ((WhirPrefixCongruence.done q _).mp hit).1
  rw [program,OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append] at h
  exact (Nat.le_add_right _ _).trans h

def stage (w : World) :=
  let _ := u.base.nz
  let pre := collectState u recipes space aux l fields
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields posL posR)
  ∀ x, (history (step u.base.k) u.base.budget joint w).1 = .inr (some x) →
    result u recipes space aux l fields (step u.base.k) joint u.base.budget u.base.d u.base.ctx
      u.base.index cfg posL posR w

private theorem stages (guard : preflight u.base = true) :
    let q := u.base.budget
    ∃ f : Set World,
      law f + ((q : ENNReal) * (1 / 2^183) + q * (1 / 2^183)) ≤
        q * (1 / 2^135 : ENNReal) + q * (1 / 2^135) ∧
      ∀ w ∉ f, stage u recipes space aux l fields posL posR cfg w := by
  let _ := u.base.nz
  intro q
  have hq := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp guard).1
  let pre := collectState u recipes space aux l fields
  let choose := select u recipes space fields posL posR
  let joint := program u.base.pow18 u.base.d u.base.ctx q pre choose
  by_cases fit : (u.base.gl + u.base.gr) * 21 + 40 ≤ u.base.budget
  · obtain ⟨f,sf,hf⟩ := WhirHonestStageSelection.pair u recipes space aux l fields
      (step u.base.k) joint q u.base.d u.base.ctx u.base.index cfg posL posR guard
      (hq.trans (by decide)) (by omega) (by omega)
    refine ⟨f,sf,?_⟩
    intro w out x hit
    exact hf w out (length u.base.pow18 u.base.d u.base.ctx q pre choose w x hit)
  refine ⟨∅,?_,?_⟩
  · rw [measure_empty,zero_add]
    have small : (q : ENNReal) * (1 / 2^183) ≤ q * (1 / 2^135 : ENNReal) :=
      mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left
        (pow_le_pow_right₀ (by norm_num) (by decide : 135 ≤ 183)) _) bot_le
    exact add_le_add small small
  · intro w _ x hit
    obtain ⟨a,p',o⟩ := x
    exact (fit (WhirHonestAdaptiveReceipts.state u recipes space aux l fields posL posR
      w a p' o hit).2).elim

theorem jointAligned (guard : preflight u.base = true) :
    ∃ e : Set World, law e + remaining u.base.budget ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) ∧
      stage u recipes space aux l fields posL posR cfg w := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveReceipts.aligned u recipes space aux l fields posL posR guard
  obtain ⟨f,sf,hf⟩ := stages u recipes space aux l fields posL posR cfg guard
  exact ⟨e ∪ f,price se sf,fun w out matchRoot =>
    ⟨he w (fun h => out (.inl h)) matchRoot,hf w (fun h => out (.inr h))⟩⟩

theorem joint (first : FirstOnly l) (guard : preflight u.base = true) :
    ∃ e : Set World, law e + remaining u.base.budget ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      valid u recipes space aux l fields posL posR w
        (actual u recipes space fields (answer (collectState u recipes space aux l fields) w)) ∧
      stage u recipes space aux l fields posL posR cfg w := by
  obtain ⟨e,cost,good⟩ := jointAligned u recipes space aux l fields posL posR cfg guard
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

private theorem same (c d : Config 15 2 13 106 a) (eq : c.w = d.w) :
    stage u recipes space aux l fields posL posR c = stage u recipes space aux l fields posL posR d := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

def configuration (st : State) :=
  let _ := u.base.nz
  WhirHonestAdaptiveReport.config u.base.pow18 u.base.d u.base.ctx u.base.budget
    (select u recipes space fields posL posR st).stages

private theorem generator (st : State) :
    (configuration u recipes space fields posL posR st).w = WhirConcreteDomain.generator := rfl

theorem aligned (guard : preflight u.base = true) :
    ∃ e : Set World, law e + remaining u.base.budget ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      WhirHonestAdaptiveRoot.Same (WhirHonestQueryState.collectState u recipes space aux l fields) w →
      let st := answer (collectState u recipes space aux l fields) w
      valid u recipes space aux l fields posL posR w (actual u recipes space fields st) ∧
      stage u recipes space aux l fields posL posR
        (configuration u recipes space fields posL posR st) w := by
  let seed := answer (collectState u recipes space aux l fields) (fun _ => 0)
  let ref := configuration u recipes space fields posL posR
  obtain ⟨e,se,he⟩ := jointAligned u recipes space aux l fields posL posR (ref seed) guard
  refine ⟨e,se,?_⟩
  intro w out matchRoot st
  obtain ⟨v,h⟩ := he w out matchRoot
  have eq := same u recipes space aux l fields posL posR (ref seed) (ref st)
    ((generator u recipes space fields posL posR seed).trans
      (generator u recipes space fields posL posR st).symm)
  rw [eq] at h
  exact ⟨v,h⟩

theorem selected (first : FirstOnly l) (guard : preflight u.base = true) :
    ∃ e : Set World, law e + remaining u.base.budget ≤ 1 / 2^81 ∧ ∀ w ∉ e,
      let st := answer (collectState u recipes space aux l fields) w
      valid u recipes space aux l fields posL posR w (actual u recipes space fields st) ∧
      stage u recipes space aux l fields posL posR
        (configuration u recipes space fields posL posR st) w := by
  obtain ⟨e,cost,good⟩ := aligned u recipes space aux l fields posL posR guard
  exact ⟨e,cost,fun w out => good w out
    (WhirHonestAdaptiveRoot.consistent aux l u recipes space fields w first)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageBudget
