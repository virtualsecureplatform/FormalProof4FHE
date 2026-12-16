module
public import FormalProof4FHE.HasteBoots.WhirHonestWireIndex

@[expose] public section
/-! Preserve the adaptive recipe, its recorded tape and the committed roots
when the history budget is enlarged. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWirePrefix
open WhirHonestWireIndex (room changeFixed changeCase)
open WhirHonestQueryPhases (task read record initial trace Prefix)
open WhirHonestQuerySchedule (Job build stage)
open WhirHonestFixedSampling (Task)
open WhirHonestDenominatorPair (Pair)
open WhirHonestQueryState (finish commit State)
open WhirHonestPhaseReplay (collect log)
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirFixedAssignment (Fixed compiled)
open WhirMainInner (Round Readers)
open WhirHonestAdaptiveWire (wire select)
open WhirHonestWireBinding (primary)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
noncomputable section

variable (q : ℕ)
variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (posL : 0 < u.base.gl) (posR : 0 < u.base.gr)


def move (a : Job u) : Job (changeFixed q u) :=
  ⟨a.key,a.seed,a.h,a.b,a.d,a.pos,⟨a.room.row,a.room.gate⟩⟩

theorem built (v : Task u) (out : Option (Pair u.base.br u.base.ks u.base.n u.base.m)) :
    build (changeFixed q u) recipes (room q u recipes space) v out =
      move q u (build u recipes space v out) := by
  cases out with
  | none => rfl
  | some o =>
    unfold build
    dsimp only
    split <;> split <;> first | rfl | contradiction

theorem staged (a : Job u) : stage (changeFixed q u) (move q u a) = stage u a := by rfl

private theorem across {A B : Type} {p r : OracleProgram.Program A} {f g : A → OracleProgram.Program B}
    (eq : p = r) (same : ∀ x, f x = g x) : collect p f = collect r g := by rw [eq,funext same]

theorem observed (v : Task u) (out : Option (Pair u.base.br u.base.ks u.base.n u.base.m)) :
    log (stage (changeFixed q u) (build (changeFixed q u) recipes (room q u recipes space) v out)) =
      log (stage u (build u recipes space v out)) := by
  rw [built q u recipes space,staged]
  rfl

private theorem captureEq {A : Type} (p : OracleProgram.Program A)
    (f : A → Job (changeFixed q u)) (g : A → Job u)
    (h : ∀ x, log (stage (changeFixed q u) (f x)) = log (stage u (g x))) :
    WhirHonestQueryPhases.capture (changeFixed q u) p f =
      WhirHonestQueryPhases.capture u p g :=
  across (p := log p) rfl (fun xs => h (WhirHonestPhaseReplay.replay p xs))

theorem traced (v : Task u) :
    trace (changeFixed q u) recipes (room q u recipes space) v = trace u recipes space v := by
  exact captureEq q u (WhirHonestJointHistory.produce u.base.d u.base.fuel v)
    (build (changeFixed q u) recipes (room q u recipes space) v)
    (build u recipes space v) (observed q u recipes space v)

theorem recorded :
    record (changeFixed q u) recipes (room q u recipes space) aux l fields =
      record u recipes space aux l fields := by
  unfold record
  exact across rfl (fun rs => traced q u recipes space (task u recipes fields rs))

theorem decoded (t : Prefix) :
    read (changeFixed q u) recipes (room q u recipes space) fields t =
      (move q u (read u recipes space fields t).1,(read u recipes space fields t).2) := by
  unfold WhirHonestQueryPhases.read WhirHonestQueryPhases.job WhirHonestQueryPhases.derive
  erw [built q u recipes space]
  rfl

open WhirHonestAdaptivePlan (Packet)
open WhirHonestAdaptiveRisk (placed fixed b d)

def repack (p : Packet u) : Packet (changeFixed q u) :=
  ⟨p.root,p.header,p.plan,p.pkg⟩

theorem placedEq (p : Packet u) :
    (placed (changeFixed q u) (repack q u p)).1 = (placed u p).1 := by
  unfold placed
  dsimp only
  split <;> split
  · rfl
  · rename_i h no
    exact (no ⟨h.row,h.gate⟩).elim
  · rename_i no h
    exact (no ⟨h.row,h.gate⟩).elim
  · rfl

def located (p : Packet u) : {x // Within (changeFixed q u) (repack q u p).root x} :=
  ⟨(placed u p).1,⟨(placed u p).2.row,(placed u p).2.gate⟩⟩

theorem sameLocation (p : Packet u) :
    placed (changeFixed q u) (repack q u p) = located q u p :=
  Subtype.ext (placedEq q u p)

def emit (p : Packet u) (x : {x // Within u p.root x}) :=
  let f := WhirHonestRegistryPlacement.install u p.root x.1 x.2
  WhirHonestDrawRoots.schedule l aux (compiled f) u.aux
    (WhirHonestCompiledFields.br f (WhirHonestPackageSampler.left p.plan))
    (WhirHonestCompiledFields.ks f (WhirHonestPackageSampler.right p.plan))

theorem emitEq (p : Packet u) :
    emit (changeFixed q u) aux l (repack q u p) (placed (changeFixed q u) (repack q u p)) =
      emit u aux l p (placed u p) := by
  rw [sameLocation]
  rfl

theorem committed (a : Job u) (w : World) :
    commit (changeFixed q u) aux l (move q u a,w) = commit u aux l (a,w) :=
  emitEq q (WhirHonestQueryState.base u (a,w)) aux l (WhirHonestQueryState.packet u (a,w))

theorem samePrefix :
    collectState (changeFixed q u) recipes (room q u recipes space) aux l fields =
      collectState u recipes space aux l fields := by
  unfold collectState
  refine congrArg₂ (fun p f => collect p f) (recorded q u recipes space aux l fields) ?_
  funext t
  erw [decoded q u recipes space fields]
  exact committed q u aux l _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestWirePrefix
