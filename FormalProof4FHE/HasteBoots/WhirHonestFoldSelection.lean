module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldStage
public import FormalProof4FHE.HasteBoots.WhirHonestStageSelection

@[expose] public section
open FormalProof4FHE.HasteBoots.WhirHonestFoldStage (Local)
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldSelection
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageReader (Spec resize planAt)
open WhirGuardedWitness (stage stage_iff)
open WhirHonestStagePairBound (degree Correct)
open WhirHonestStagePrefix (pick selected projected fresh)
open WhirHonestQuerySchedule (Job fixed)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary Config)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirLiftCache (Groups)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

variable {M N : Type} {g r a p : ℕ}
    (step : M → OracleMachine.Command M N) (start : M) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)

open WhirHonestStageSelection (chosen)

private theorem combineJob (st : State) :
    selected u recipes space fields (st.1.1,st.1.2.1) = (read u recipes space fields st.1).1 := by
  unfold selected WhirHonestQueryPhases.read
  rfl

private theorem matchJob (w : World) :
    selected u recipes space fields (answer (pick u recipes aux l fields) w) =
      chosen u recipes space aux l fields w :=
  by
    unfold chosen
    rw [(projected u recipes space aux l fields w).1]
    exact combineJob u recipes space fields _

def Checked {size : Job u → ℕ} (which : ∀ j, Spec (size j) r) (j : Job u) (w : World) :=
  ∀ d fuel tape, Local (g := g) step start q pr ctx index cfg
    (WhirHonestWorldReader.reader (which j) d fuel tape) w

theorem protect {size : Job u → ℕ} (which : ∀ j, Spec (size j) r) :
    ∃ e : Set World, law e ≤ WhirAdaptiveJoint.budget q 20 ∧
      ∀ w ∉ e, (path (collectState u recipes space aux l fields) w).length ≤ q →
        Checked (g := g) u step start q pr ctx index cfg which (chosen u recipes space aux l fields w) w := by
  let job := selected u recipes space fields
  obtain ⟨e,se,he⟩ := WhirHonestFoldStage.bound (g := g) step start q pr ctx index cfg
    (pick u recipes aux l fields) (width := fun x => size (job x)) (fun x => which (job x))
  refine ⟨e,se,?_⟩
  intro w out le
  rw [← matchJob u recipes space aux l fields w]
  exact he w out ((projected u recipes space aux l fields w).2.trans le)
    (fresh u recipes aux l fields pr w)

open WhirHonestQueryState (finish)
open WhirFixedAssignment (compiled)

def Both (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World) :=
  let c := compiled (finish u z rs)
  Local (g := u.base.gl)
    step start q pr ctx index cfg c.l w ∧
  Local (g := u.base.gr)
    step start q pr ctx index cfg c.z w

def cleanL := Checked (g := u.base.gl) u
    step start q pr ctx index cfg (size := fun j => (fixed u j).base.pl) (fun j => (fixed u j).base.l)

def cleanR := Checked (g := u.base.gr) u
    step start q pr ctx index cfg (size := fun j => (fixed u j).base.pk) (fun j => (fixed u j).base.z)

private theorem restore (v : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World)
    (a : cleanL u step start q pr ctx index cfg v.1 w)
    (b : cleanR u step start q pr ctx index cfg v.1 w) :
    Both u step start q pr ctx index cfg v rs w := ⟨a u.base.d u.base.fuel v.2,b u.base.d u.base.fuel v.2⟩

def result (w : World) :=
  ∀ t rs, Both u step start q pr ctx index cfg
    (chosen u recipes space aux l fields w,t) rs w

private theorem finishPair (w : World)
    (a : cleanL u step start q pr ctx index cfg (chosen u recipes space aux l fields w) w)
    (b : cleanR u step start q pr ctx index cfg (chosen u recipes space aux l fields w) w) :
    result u recipes space aux l fields step start q pr ctx index cfg w := by
  intro t rs
  exact restore u step start q pr ctx index cfg
    (chosen u recipes space aux l fields w,t) rs w a b

theorem pair :
    ∃ e : Set World, law e ≤ WhirAdaptiveJoint.budget q 20 + WhirAdaptiveJoint.budget q 20 ∧
      ∀ w ∉ e, (path (collectState u recipes space aux l fields) w).length ≤ q →
        result u recipes space aux l fields step start q pr ctx index cfg w := by
  obtain ⟨x,sx,hx⟩ := protect (g := u.base.gl) u recipes space aux l fields
    step start q pr ctx index cfg (size := fun j => (fixed u j).base.pl) (fun j => (fixed u j).base.l)
  obtain ⟨y,sy,hy⟩ := protect (g := u.base.gr) u recipes space aux l fields
    step start q pr ctx index cfg (size := fun j => (fixed u j).base.pk) (fun j => (fixed u j).base.z)
  refine ⟨x ∪ y,(measure_union_le _ _).trans (add_le_add sx sy),?_⟩
  intro w out le
  exact finishPair u recipes space aux l fields step start q pr ctx index cfg w
    (hx w (fun h => out (.inl h)) le) (hy w (fun h => out (.inr h)) le)

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldSelection
