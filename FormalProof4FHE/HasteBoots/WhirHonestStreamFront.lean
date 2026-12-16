module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaCount
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRoot
import all FormalProof4FHE.HasteBoots.WhirHonestStageSelection

@[expose] public section
/-! Carry the preparation output alongside either collector state, retaining the actual path. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFront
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


open WhirHonestPhaseReplay (collect)
open WhirHonestAdaptiveRoot (runCollect)
open WhirHonestStagePrefix (pick selected)
open WhirHonestQueryPhases (read initial)

def branch (x : X) := if i x then WhirHonestInstalledState.pre u recipes space aux l (f x)
  else collectState u recipes space aux l (f x)

def front := collect p (branch u recipes space aux l f i)

def early := collect p fun x => pick u recipes aux l (f x)

def job (y : X × State) := read u recipes space (f y.1) y.2.1

def choose (y : X × State) := select u recipes space (f y.1) hl hr y.2

def joint :=
  let _ := u.base.nz
  program u.base.pow18 u.base.d u.base.ctx u.base.budget
    (front u recipes space aux l p f i) (choose u recipes space f hl hr)

theorem guarded (h : Guarded p) : Guarded (front u recipes space aux l p f i) := by
  refine WhirHonestNonceScope.pair h fun x => ?_
  unfold branch
  split
  · exact WhirHonestInstalledState.guarded _ _ _ _ _ _
  · exact WhirHonestNonceState.guarded _ _ _ _ _ _

theorem first (h : Early p) : Early (early u recipes aux l p f) :=
  WhirHonestNonceScope.pair h fun _ => WhirHonestStagePrefix.early _ _ _ _ _

variable (w : World)

theorem state : answer (front u recipes space aux l p f i) w =
    (answer p w,answer (branch u recipes space aux l f i (answer p w)) w) :=
  runCollect _ _ _

theorem costPair {A B : Type} (a : Program A) (b : A → Program B) :
    (path (collect a b) w).length =
      (path a w).length + (path (b (answer a w)) w).length := by
  simp only [answer,path,collect,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.length_append,List.length_nil,
    Nat.add_zero]

theorem common (x : X) : (answer (branch u recipes space aux l f i x) w).1 =
    (answer (collectState u recipes space aux l (f x)) w).1 := by
  unfold branch
  split
  · exact WhirHonestStreamPrefix.common _ _ _ _ _ _ _
  · rfl

theorem projected :
    (path (early u recipes aux l p f) w).length ≤
      (path (front u recipes space aux l p f i) w).length := by
  rw [early,front,costPair,costPair]
  refine Nat.add_le_add_left ((WhirHonestStagePrefix.projected u recipes space aux l
    (f (answer p w)) w).2.trans ?_) _
  unfold branch
  split
  · exact WhirHonestStreamBooks.shorter _ _ _ _ _ _ _
  · exact le_rfl

theorem selectedJob :
    let y := answer (early u recipes aux l p f) w
    selected u recipes space (f y.1) y.2 =
      (job u recipes space f (answer (front u recipes space aux l p f i) w)).1 := by
  rw [early,runCollect,state]
  dsimp only [job]
  rw [common]
  exact WhirHonestStageSelection.matchJob u recipes space aux l (f (answer p w)) w

theorem clean (h : Good w p)
    (framed : WhirHonestWireCollector.Framed u
      (job u recipes space f (answer (front u recipes space aux l p f i) w)).1) :
    Good w (front u recipes space aux l p f i) := by
  rw [state] at framed
  refine WhirHonestWireCollector.pair w h ?_
  unfold branch at framed ⊢
  split <;> rename_i eq
  · rw [ite_eq_left eq] at framed
    exact WhirHonestStreamPrefix.clean _ _ _ _ _ _ w framed
  · rw [ite_eq_right eq] at framed
    exact WhirHonestWireCollector.clean w _ _ _ _ _ _ framed

private theorem fromFirst (a : Program State) (b : Program Roots)
    (y : X × State) (e : y.2.1 = (answer a w).1)
    (h : WhirHonestFallbackTape.First a b) : y.2.1.1 = answer b w :=
  (congrArg Prod.fst e).trans (h w)

theorem roots : (answer (front u recipes space aux l p f i) w).2.1.1 =
    answer (initial u recipes aux l) w := by
  have h := common u recipes space aux l f i w (answer p w)
  have e := congrArg (fun y : X × State => y.2.1) (state u recipes space aux l p f i w)
  exact fromFirst w (collectState u recipes space aux l (f (answer p w)))
    (initial u recipes aux l) (answer (front u recipes space aux l p f i) w) (e.trans h)
    (WhirHonestFallbackTape.roots u recipes space aux l (f (answer p w)))

def live (z : WhirHonestQuerySchedule.Job u × World) :=
  WhirHonestStageRegistry.Ready u.base.d u.base.fuel u.aux z.2
    (WhirHonestQuerySchedule.plan u z.1) → WhirHonestWireReady.Sampled u w z

private theorem fromLive (fields : Roots → Fields u.base.index u.base.k) (a : Program State)
    (h : WhirHonestFallbackTape.Live u recipes space fields a) :
    live u w (read u recipes space fields (answer a w).1) := h w

theorem sampled : live u w (job u recipes space f (answer (front u recipes space aux l p f i) w)) := by
  have h := common u recipes space aux l f i w (answer p w)
  have e := (congrArg (job u recipes space f) (state u recipes space aux l p f i w)).trans
    (congrArg (read u recipes space (f (answer p w))) h)
  exact (congrArg (live u w) e).mpr
    (fromLive u recipes space w _ _ (WhirHonestFallbackTape.sampled u recipes space aux l (f (answer p w))))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFront
