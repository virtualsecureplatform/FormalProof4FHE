module
public import FormalProof4FHE.HasteBoots.WhirHonestStagePairBound

@[expose] public section
/-! The queries change after lookup sampling. Their degree limits and
the row routing used by preflight survive the change. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageSelection
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageReader (Spec resize planAt)
open WhirGuardedWitness (stage stage_iff)
open WhirHonestStagePairBound (degree Correct bound)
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

private theorem width {p p' r : ℕ} (s : Spec p r) (e : p = p') :
    degree (resize s e) = degree s ∧ (resize s e).t = s.t ∧ stage (resize s e) = stage s := by
  subst p'
  exact ⟨rfl,rfl,rfl⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def Same {r p p' : ℕ} (s : Spec p r) (t : Spec p' r) :=
  degree t = degree s ∧ t.t = s.t ∧ stage t = stage s

theorem left (j : Job u) : Same u.base.l (fixed u j).base.l :=
  width u.base.l j.seed.base.leftWidth

theorem right (j : Job u) : Same u.base.z (fixed u j).base.z :=
  width u.base.z j.seed.base.rightWidth

variable {M N : Type} {g r a p : ℕ} (groups : WhirDeltaParent.Parent → Groups g r)
    (step : M → OracleMachine.Command M N) (start : M) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)

def chosen (w : World) :=
  let st := answer (collectState u recipes space aux l fields) w
  (read u recipes space fields st.1).1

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
  Correct groups step start q pr ctx index cfg (which j) w

theorem protect (s : Spec p r) {size : Job u → ℕ} (which : ∀ j, Spec (size j) r)
    (same : ∀ j, Same s (which j)) (ok : stage s = true)
    (hq : q ≤ 2^128) (hg : g ≤ 2^64) :
    ∃ e : Set World, law e + (q : ENNReal) * (1 / 2^183) ≤ q * (1 / 2^135 : ENNReal) ∧
      ∀ w ∉ e, (path (collectState u recipes space aux l fields) w).length ≤ q →
        Checked u groups step start q pr ctx index cfg which (chosen u recipes space aux l fields w) w := by
  let job := selected u recipes space fields
  obtain ⟨e,se,he⟩ := bound (pick u recipes aux l fields) groups step start q pr ctx index cfg
    (width := fun x => size (job x)) (fun x => which (job x))
    (fun x => (same (job x)).1) (fun x => (same (job x)).2.1) hq hg
  refine ⟨e,se,?_⟩
  intro w out le
  rw [← matchJob u recipes space aux l fields w]
  exact he w out ((projected u recipes space aux l fields w).2.trans le)
    (fresh u recipes aux l fields pr w _ (by simp [WhirHonestStagePrefix.labels]))
    (fresh u recipes aux l fields pr w _ (by simp [WhirHonestStagePrefix.labels]))
    ((stage_iff _ _).mp ((same _).2.2.trans ok))

open WhirHonestQueryState (finish preflight)
open WhirFixedAssignment (compiled)

variable (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)

def Both (z : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World) :=
  let c := compiled (finish u z rs)
  Correct (fun par => WhirTableInput.groups c.left c.rl posL par.aux)
    step start q pr ctx index cfg c.l w ∧
  Correct (fun par => WhirTableInput.groups c.right c.rr posR par.aux)
    step start q pr ctx index cfg c.z w

def cleanL := Checked u (fun par => WhirTableInput.groups u.base.left u.base.rl posL par.aux)
    step start q pr ctx index cfg (size := fun j => (fixed u j).base.pl) (fun j => (fixed u j).base.l)

def cleanR := Checked u (fun par => WhirTableInput.groups u.base.right u.base.rr posR par.aux)
    step start q pr ctx index cfg (size := fun j => (fixed u j).base.pk) (fun j => (fixed u j).base.z)

private theorem restore (v : Job u × World) (rs : WhirGroupSlots.Row → WhirHonestDrawRoots.Pair) (w : World)
    (a : cleanL u step start q pr ctx index cfg posL v.1 w)
    (b : cleanR u step start q pr ctx index cfg posR v.1 w) :
    Both u step start q pr ctx index cfg posL posR v rs w := ⟨a,b⟩

def result (w : World) :=
  ∀ t rs, Both u step start q pr ctx index cfg posL posR
    (chosen u recipes space aux l fields w,t) rs w

private theorem finishPair (w : World)
    (a : cleanL u step start q pr ctx index cfg posL (chosen u recipes space aux l fields w) w)
    (b : cleanR u step start q pr ctx index cfg posR (chosen u recipes space aux l fields w) w) :
    result u recipes space aux l fields step start q pr ctx index cfg posL posR w := by
  intro t rs
  exact restore u step start q pr ctx index cfg posL posR
    (chosen u recipes space aux l fields w,t) rs w a b

theorem pair (guard : preflight u.base = true) (hq : q ≤ 2^128)
    (hl : u.base.gl ≤ 2^64) (hr : u.base.gr ≤ 2^64) :
    ∃ e : Set World,
      law e + ((q : ENNReal) * (1 / 2^183) + q * (1 / 2^183)) ≤
        q * (1 / 2^135 : ENNReal) + q * (1 / 2^135) ∧
      ∀ w ∉ e, (path (collectState u recipes space aux l fields) w).length ≤ q →
        result u recipes space aux l fields step start q pr ctx index cfg posL posR w := by
  obtain ⟨ab,r⟩ := Bool.and_eq_true_iff.mp guard
  have b := (Bool.and_eq_true_iff.mp ab).2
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

end
end FormalProof4FHE.HasteBoots.WhirHonestStageSelection
