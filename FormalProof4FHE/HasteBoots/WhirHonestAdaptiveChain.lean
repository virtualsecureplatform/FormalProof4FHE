module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSafety

@[expose] public section
/-! Four-round WHIR recovery for unrestricted state-selected public data and
verifier fuel, with one combined command budget and fixed geometry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveChain
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup program joined)
open WhirHonestJointOod (fixed)
open WhirHonestAdaptiveRounds (reached)
open WhirHonestJointChain (linked link)
open WhirHonestNonceScope (Guarded trials)
open WhirRepresentative (Geometry step)
open WhirSharedMachine (history)
open WhirRoundChain (Chain)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

theorem machine (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ WhirRoundChain.price q g ∧ ∀ w ∉ e,
      let v := joined pre (fixed choose z) pr ctx q (answer pre w)
      WhirCausalTrace.Ready pr v.pub z q v.fuel v.init w ∧ linked v w := by
  obtain ⟨e,se,he⟩ := WhirHonestJointChecks.withResidual pre choose pr ctx q z (trials guarded) hq
  obtain ⟨f,sf,hf⟩ := WhirHonestAdaptiveSafety.machine pre (fixed choose z) pr ctx q (WhirHonestScalarScope.guarded guarded)
  have bound := (measure_union_le e f (μ := law)).trans
    (add_le_add se (sf.trans (WhirCausalSafety.numeric q hq)))
  refine ⟨e ∪ f,le_min (bound.trans (WhirCausalSafety.combined q z.grind hq)) bound,?_⟩
  intro w out v
  obtain ⟨ready,checks⟩ := he w (fun h => out (.inl h))
  refine ⟨not_not.mp (fun h => ready (.inl h)),?_⟩
  exact link _ w checks (hf w (fun h => out (.inr h)) ready)

def verified (w : World) :=
  let v := joined pre (fixed choose z) pr ctx q (answer pre w)
  let joint := program pre (fixed choose z) pr ctx q
  ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
    ∃ tr, reached v w a p o tr ∧
      Chain pr v.pub z q w (WhirMerkleCache.cache (step k) joint q w) a p o tr

theorem recovery (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ 1 / 2^(67+g) ∧ ∀ w ∉ e, verified pre choose pr ctx q z w := by
  obtain ⟨e,se,he⟩ := machine pre choose pr ctx q z guarded hq
  refine ⟨e,se.trans (min_le_left _ _),?_⟩
  intro w out a p o hit
  have acc := (WhirHonestJointPlan.accepted pre (fixed choose z) pr ctx q w a p o).mpr hit
  rw [← WhirHonestJointPlan.cache pre (fixed choose z) pr ctx q w]
  exact (he w out).2 a p o acc

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q h : ℕ} (aux : Auxiliary S R Q h) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem state (select : State → Setup n m k g) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ 1 / 2^(67+g) ∧ ∀ w ∉ e,
      verified (collectState u recipes space aux l fields) select pr ctx q z w :=
  recovery _ select pr ctx q z (WhirHonestNonceState.guarded u recipes space aux l fields) hq

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveChain
