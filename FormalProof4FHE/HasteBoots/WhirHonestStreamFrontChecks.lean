module
import all FormalProof4FHE.HasteBoots.WhirHonestStageSelection
import all FormalProof4FHE.HasteBoots.WhirHonestFoldSelection
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFront

@[expose] public section
/-! Charge both lookup stages and folds after one adaptive preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontChecks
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

open WhirHonestQuerySchedule (Job fixed)
open WhirHonestStagePrefix (Prefix labels selected)
open WhirHonestNonceScope (reserved stageFresh)
open WhirHonestStageSelection (Same left right)
open WhirStageReader (Spec)
open WhirOodBinding (Config)
open WhirGuardedWitness (stage stage_iff)
open WhirHonestWindowStages (Routes)

variable {M N : Type} {a : ℕ} (machine : M → OracleMachine.Command M N)
    (start : M) (q : ℕ) (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)

private theorem fresh {Y : Type} {r : Program Y} (h : Early r) (w : World)
    (tag : Input) (ok : tag ∈ labels) : WhirHonestAdaptiveStage.Fresh r pr tag w := by
  have htag : reserved tag := by
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl <;>
      unfold reserved WhirHonestNonceScope.stagePair <;> decide +kernel
  exact fun pre head => stageFresh h w pr tag pre head htag

def picked (y : X × Prefix) := selected u recipes space (f y.1) y.2

private theorem protect {g r b : ℕ} (groups : WhirDeltaParent.Parent → WhirLiftCache.Groups g r)
    (s : Spec b r) {size : Job u → ℕ} (which : ∀ j, Spec (size j) r)
    (same : ∀ j, Same s (which j)) (ok : stage s = true)
    (hq : q ≤ 2^128) (hg : g ≤ 2^64) (hp : Early p) :
    ∃ e : Set World, law e + (q : ENNReal) * (1 / 2^183) ≤ q * (1 / 2^135 : ENNReal) ∧
      ∀ w ∉ e, (path (front u recipes space aux l p f i) w).length ≤ q →
        WhirHonestStageSelection.Checked u groups machine start q pr ctx index cfg which
          (job u recipes space f (answer (front u recipes space aux l p f i) w)).1 w := by
  let j := picked u recipes space f
  obtain ⟨e,se,he⟩ := WhirHonestStagePairBound.bound (early u recipes aux l p f)
    groups machine start q pr ctx index cfg
    (width := fun x => size (j x)) (fun x => which (j x))
    (fun x => (same (j x)).1) (fun x => (same (j x)).2.1) hq hg
  refine ⟨e,se,?_⟩
  intro w out le
  have clear := fresh pr (first u recipes aux l p f hp) w
  have eq := selectedJob u recipes space aux l p f i w
  dsimp only at eq
  rw [← eq]
  exact he w out ((projected u recipes space aux l p f i w).trans le)
    (clear _ (by simp [labels])) (clear _ (by simp [labels]))
    ((stage_iff _ _).mp ((same _).2.2.trans ok))

theorem stages (hp : Early p) (guard : Routes u) (hq : q ≤ 2^128)
    (gl : u.base.gl ≤ 2^64) (gr : u.base.gr ≤ 2^64) :
    ∃ e : Set World, law e ≤ q * (1 / 2^135 : ENNReal) + q * (1 / 2^135) ∧
      ∀ w ∉ e, (path (front u recipes space aux l p f i) w).length ≤ q →
        ∀ t rs, WhirHonestStageSelection.Both u machine start q pr ctx index cfg hl hr
          ((job u recipes space f (answer (front u recipes space aux l p f i) w)).1,t) rs w := by
  obtain ⟨x,sx,hx⟩ := protect u recipes space aux l p f i machine start q pr ctx index cfg
    (fun par => WhirTableInput.groups u.base.left u.base.rl hl par.aux)
    u.base.l (size := fun j => (fixed u j).base.pl) (fun j => (fixed u j).base.l) (left u)
    guard.1 hq gl hp
  obtain ⟨y,sy,hy⟩ := protect u recipes space aux l p f i machine start q pr ctx index cfg
    (fun par => WhirTableInput.groups u.base.right u.base.rr hr par.aux)
    u.base.z (size := fun j => (fixed u j).base.pk) (fun j => (fixed u j).base.z) (right u)
    guard.2 hq gr hp
  refine ⟨x ∪ y,(measure_union_le _ _).trans (add_le_add
    (le_trans le_self_add sx) (le_trans le_self_add sy)),?_⟩
  intro w out le t rs
  exact WhirHonestStageSelection.restore u machine start q pr ctx index cfg hl hr
    ((job u recipes space f (answer (front u recipes space aux l p f i) w)).1,t) rs w
    (hx w (fun h => out (.inl h)) le) (hy w (fun h => out (.inr h)) le)

private theorem oneFold {g r : ℕ} {size : Job u → ℕ} (which : ∀ j, Spec (size j) r)
    (hp : Early p) :
    ∃ e : Set World, law e ≤ WhirAdaptiveJoint.budget q 20 ∧
      ∀ w ∉ e, (path (front u recipes space aux l p f i) w).length ≤ q →
        WhirHonestFoldSelection.Checked (g := g) u machine start q pr ctx index cfg which
          (job u recipes space f (answer (front u recipes space aux l p f i) w)).1 w := by
  let j := picked u recipes space f
  obtain ⟨e,se,he⟩ := WhirHonestFoldStage.bound (g := g) machine start q pr ctx index cfg
    (early u recipes aux l p f) (width := fun x => size (j x)) (fun x => which (j x))
  refine ⟨e,se,?_⟩
  intro w out le
  have eq := selectedJob u recipes space aux l p f i w
  dsimp only at eq
  rw [← eq]
  exact he w out ((projected u recipes space aux l p f i w).trans le)
    (fresh pr (first u recipes aux l p f hp) w)

theorem folds (hp : Early p) :
    ∃ e : Set World, law e ≤ WhirAdaptiveJoint.budget q 20 + WhirAdaptiveJoint.budget q 20 ∧
      ∀ w ∉ e, (path (front u recipes space aux l p f i) w).length ≤ q →
        ∀ t rs, WhirHonestFoldSelection.Both u machine start q pr ctx index cfg
          ((job u recipes space f (answer (front u recipes space aux l p f i) w)).1,t) rs w := by
  obtain ⟨x,sx,hx⟩ := oneFold (g := u.base.gl) u recipes space aux l p f i machine start q pr ctx index cfg
    (size := fun j => (fixed u j).base.pl) (fun j => (fixed u j).base.l) hp
  obtain ⟨y,sy,hy⟩ := oneFold (g := u.base.gr) u recipes space aux l p f i machine start q pr ctx index cfg
    (size := fun j => (fixed u j).base.pk) (fun j => (fixed u j).base.z) hp
  refine ⟨x ∪ y,(measure_union_le _ _).trans (add_le_add sx sy),?_⟩
  intro w out le t rs
  exact WhirHonestFoldSelection.restore u machine start q pr ctx index cfg
    ((job u recipes space f (answer (front u recipes space aux l p f i) w)).1,t) rs w
    (hx w (fun h => out (.inl h)) le) (hy w (fun h => out (.inr h)) le)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontChecks
