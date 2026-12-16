module
public import FormalProof4FHE.HasteBoots.WhirHonestMainSchedule

@[expose] public section
/-! Both opening schedules use the job read from the same preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMainSelection
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageReader (Spec resize)
open WhirVeilOffsets (tailEnd)
open WhirMainInner (Readers)
open WhirHonestMainSchedule (Checks)
open WhirProbeSchedule (price)
open WhirHonestQuerySchedule (Job fixed)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGroundQueries (answer)

noncomputable section

private theorem resized {p m r : ℕ} (pr : Digest) (s : Spec p r) (e : p = m) :
    tailEnd pr (resize s e) = tailEnd pr s := by
  subst m
  rfl

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem left (pr : Digest) (j : Job u) :
    tailEnd pr (fixed u j).base.l = tailEnd pr u.base.l :=
  resized pr u.base.l j.seed.base.leftWidth

theorem right (pr : Digest) (j : Job u) :
    tailEnd pr (fixed u j).base.z = tailEnd pr u.base.z :=
  resized pr u.base.z j.seed.base.rightWidth

def job (st : State) := (read u recipes space fields st.1).1

def Bound {X : Type} (pre : OracleProgram.Program X)
    (select : X → Job u)
    {M N : Type} {q g : ℕ} (step : M → OracleMachine.Command M N) (start : M)
    (lc rc pr : Digest) (grind : g = 17 ∨ g = 18) (x y : Readers M N q) : Prop :=
    ∃ e : Set World, law e ≤ price q + price q ∧
      ∀ w ∉ e,
        let j := select (answer pre w)
        Checks step start lc pr grind x (fixed u j).base.l w ∧
        Checks step start rc pr grind y (fixed u j).base.z w

private theorem pair {X : Type} (pre : OracleProgram.Program X)
    (sep : WhirHonestNonceScope.Separated pre) (select : X → Job u)
    {M N : Type} {q g : ℕ} (step : M → OracleMachine.Command M N) (start : M)
    (lc rc pr : Digest) (grind : g = 17 ∨ g = 18) (x y : Readers M N q) :
    Bound u pre select step start lc rc pr grind x y := by
  obtain ⟨e,se,he⟩ := WhirHonestMainSchedule.all pre step start lc pr grind x u.base.l
    (fun st => (fixed u (select st)).base.l) (fun st => left u pr (select st)) sep
  obtain ⟨f,sf,hf⟩ := WhirHonestMainSchedule.all pre step start rc pr grind y u.base.z
    (fun st => (fixed u (select st)).base.z) (fun st => right u pr (select st)) sep
  exact ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),
    fun w out => ⟨he w (fun h => out (.inl h)),hf w (fun h => out (.inr h))⟩⟩

theorem both {M N : Type} {q g : ℕ} (step : M → OracleMachine.Command M N) (start : M)
    (lc rc pr : Digest) (grind : g = 17 ∨ g = 18) (x y : Readers M N q) :
    Bound u (collectState u recipes space aux l fields) (job u recipes space fields)
      step start lc rc pr grind x y :=
  pair u (collectState u recipes space aux l fields) (WhirHonestNonceState.domains u recipes space aux l fields)
    (job u recipes space fields) step start lc rc pr grind x y

end
end FormalProof4FHE.HasteBoots.WhirHonestMainSelection
