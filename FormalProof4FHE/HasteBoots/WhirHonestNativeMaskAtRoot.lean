module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStages
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse

@[expose] public section
/-! Identify the fixed assignment and the populated case at a common root. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAtRoot
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteCollect (chosen)
open WhirHonestNativeDispatch (fill)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestFourRoots (Roots)
open WhirHonestNativeMaskStages (expected DataAt)
open WhirHonestNativeMaskArithmetic (arithmetic atRoot atParent rootAt)
open WhirHonestNativeMaskCase (anchor)
open WhirFixedAssignment (compiled)
open WhirStageReader (make)
open WhirRootRegistration (packets root)
open WhirHonestRegistryReplay (key)
open WhirAuxFork (Parent)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestStreamDesign (Request)
open WhirHonestRecipeSelection (FirstOnly)
noncomputable section

private theorem edited (u : WhirFixedAssignment.Fixed) (w : World)
    (h : Header) (body : Wire u.base.k) (j : WhirHonestQuerySchedule.Job u) :
    arithmetic u (WhirHonestNativeSelection.edit u h body j) w = arithmetic u j w := rfl

private theorem keep (u : WhirFixedAssignment.Fixed) (w : World)
    (h : Header) (body : Wire u.base.k) (i j : WhirHonestQuerySchedule.Job u)
    (eq : i = WhirHonestNativeSelection.edit u h body j) :
    arithmetic u i w = arithmetic u j w := by
  rw [eq]
  exact edited u w h body j

private theorem compare (u : WhirFixedAssignment.Fixed)
    (jobs : NativeRootMessage.Digest → WhirHonestPackageRun.InputPlan u)
    (room : ∀ i, WhirHonestRegistryPlacement.Within u i (jobs i).base)
    (h : Header) (body : Wire u.base.k)
    {S T : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S T q g)
    (l : WhirHonestLayout.Layout)
    (fields : Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (w : World) (first : FirstOnly l) :
    arithmetic u (WhirHonestQuerySampling.selected u jobs room aux l
      (fun rs => {fields rs with header := h, body := WhirHonestCompleteBody.body body}) w) w =
    arithmetic u (WhirHonestQuerySampling.selected u jobs room aux l fields w) w :=
  keep u w h body _ _ (WhirHonestNativeSelection.write u jobs room h body aux l fields w first)

theorem preserve (r : Request) (ok : r.table.ready = true) (w : World)
    (h : Header) (body : Wire r.table.design.c.k) (first : FirstOnly r.layout) :
    expected w (fill r h body) ok = expected w r ok :=
  compare (fixed (base r ok)) (plans (base r ok)) (space (base r ok)) h body
    r.advice.aux r.layout r.fields w first

variable (w : World) (r : Request) (ok : r.table.ready = true)
local notation "F" => fixed (base r ok)
local notation "J" => chosen r ok w

def index := key r.advice.aux r.layout F w

section
variable (u : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job u)
    {S T : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S T q g) (l : WhirHonestLayout.Layout)

def decoderStage (z : Parent) : WhirHonestNativeMaskArithmetic.Stage u :=
  make (packets (compiled (WhirHonestCompleteInstalled.target aux l u w j)).reg z)

def installedStage (z : Parent) : WhirHonestNativeMaskArithmetic.Stage u :=
  make (packets (compiled (WhirHonestQuerySelector.installed aux l u w j)).reg z)
private theorem lookup (z : Parent) (eq : root z = key aux l u w) :
    decoderStage w u j aux l z = arithmetic u j w :=
  atRoot u j w aux l z eq

private theorem applied (first : FirstOnly l) :
    installedStage w u j aux l (WhirHonestNativeMaskCase.parent u j w aux l) = arithmetic u j w :=
  atParent u j w aux l first
end

def original (z : Parent) : DataAt r ok := decoderStage w F J r.advice.aux r.layout z
def current : DataAt r ok := installedStage w F J r.advice.aux r.layout (anchor w r ok)

theorem source (z : Parent) (eq : root z = index w r ok) :
    original w r ok z = expected w r ok :=
  lookup w F J r.advice.aux r.layout z eq

theorem selected (first : FirstOnly r.layout) :
    root (anchor w r ok) = index w r ok :=
  rootAt F J w r.advice.aux r.layout first

theorem populated (first : FirstOnly r.layout) :
    current w r ok = expected w r ok :=
  applied w F J r.advice.aux r.layout first
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAtRoot
