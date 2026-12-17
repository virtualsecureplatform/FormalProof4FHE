module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontBooks
import all FormalProof4FHE.HasteBoots.WhirHonestWideStages
import all FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPrice
import all FormalProof4FHE.HasteBoots.WhirHonestStageBudget

@[expose] public section
/-! Use the selected verifier configuration for both sets of stage checks. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontStages
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestQueryState (State collectState decode)
open WhirFixedAssignment (Fixed compiled)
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
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNonceScope (Guarded Early)
open WhirHonestWireTrees (Good)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    {X : Type} (p : Program X) (f : X → Roots → Fields u.base.index u.base.k)
    (i : X → Bool)
    (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)

open WhirHonestStreamFront

open WhirHonestStreamFrontRoot (fits)
open WhirHonestStreamFrontBooks (checked book aligned)
open WhirHonestStreamEightyPrice (Window)
open WhirHonestWideStages (caches price)
open WhirHonestStageBudget (configuration generator)
open WhirOodBinding (Config)

def localChecks {b : ℕ} (cfg : Config 15 2 13 106 b) (w : World) :=
  let start := joint u recipes space aux l p f i hl hr
  let z := job u recipes space f (answer (front u recipes space aux l p f i) w)
  (∀ t rs, WhirHonestStageSelection.Both u (step u.base.k) start u.base.budget
    u.base.d u.base.ctx u.base.index cfg hl hr (z.1,t) rs w) ∧
  (∀ t rs, WhirHonestFoldSelection.Both u (step u.base.k) start u.base.budget
    u.base.d u.base.ctx u.base.index cfg (z.1,t) rs w)

private theorem same {b : ℕ} (c d : Config 15 2 13 106 b) (eq : c.w = d.w) :
    localChecks u recipes space aux l p f i hl hr c = localChecks u recipes space aux l p f i hl hr d := by
  cases c
  cases d
  dsimp only at eq
  cases eq
  rfl

def protectedAt (w : World) :=
  let start := joint u recipes space aux l p f i hl hr
  let y := answer (front u recipes space aux l p f i) w
  checked u recipes space aux l p f i hl hr w (book u recipes space f y) ∧
  localChecks u recipes space aux l p f i hl hr (configuration u recipes space (f y.1) hl hr y.2) w ∧
  WhirHonestFoldCache.Safe (step u.base.k) start u.base.budget u.base.d u.base.ctx w ∧
  WhirHonestWireSafety.Safe (step u.base.k) start u.base.budget w

theorem combined (mode : Window) (hp : Early p) (cap : ℕ) (routes : WhirHonestWindowStages.Routes u)
    (hq : u.base.budget = mode.size) (hn : cap * u.base.n ≤ 2^140)
    (gl : u.base.gl ≤ 2^64) (gr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e ≤ mode.checked ∧ ∀ w ∉ e,
      (path (front u recipes space aux l p f i) w).length ≤ u.base.budget →
      fits u recipes space aux l p f i hl hr cap w →
      let y := answer (front u recipes space aux l p f i) w
      (y.2.2 0).2 = y.2.1.1 0 → protectedAt u recipes space aux l p f i hl hr w := by
  let start := joint u recipes space aux l p f i hl hr
  let q := u.base.budget
  let seed := answer (front u recipes space aux l p f i) (fun _ => 0)
  let cfg := configuration u recipes space (f seed.1) hl hr seed.2
  obtain ⟨a,sa,ha⟩ := aligned u recipes space aux l p f i hl hr mode (WhirHonestNonceScope.forget hp) cap hq hn gl gr
  obtain ⟨b,sb,hb⟩ := WhirHonestStreamFrontChecks.stages u recipes space aux l p f i hl hr
    (step u.base.k) start q u.base.d u.base.ctx u.base.index cfg hp routes
    (by unfold q; rw [hq]; cases mode <;> decide) gl gr
  obtain ⟨c,sc,hc⟩ := WhirHonestStreamFrontChecks.folds u recipes space aux l p f i
    (step u.base.k) start q u.base.d u.base.ctx u.base.index cfg hp
  obtain ⟨d,sd,hd⟩ := caches (step u.base.k) start q u.base.d u.base.ctx
  have ab := (measure_union_le a b).trans (add_le_add sa sb)
  have abc := (measure_union_le (a ∪ b) c).trans (add_le_add ab sc)
  refine ⟨((a ∪ b) ∪ c) ∪ d,(measure_union_le _ _).trans
    ((add_le_add abc sd).trans ?_),?_⟩
  · cases mode with
    | standard => exact WhirHonestStreamEightyPrice.stages q hq
    | wide => exact price q hq
  intro w out short fit y root
  simp only [Set.mem_union,not_or] at out
  refine ⟨ha w out.1.1.1 fit root,?_,hd w out.2⟩
  have eq := same u recipes space aux l p f i hl hr cfg (configuration u recipes space (f y.1) hl hr y.2)
    ((generator u recipes space (f seed.1) hl hr seed.2).trans
      (generator u recipes space (f y.1) hl hr y.2).symm)
  exact (congrFun eq w).mp ⟨hb w out.1.1.2 short,hc w out.1.2 short⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontStages
