module
public import FormalProof4FHE.HasteBoots.WhirHonestMainBack
public import FormalProof4FHE.HasteBoots.WhirHonestFoldWire

@[expose] public section
/-! Charge the schedules for the readers configured by the selected transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMainProtection
open WhirMainStages (bits)
open WhirHonestMainPrice (paid)
open WhirHonestMainBack (Headers price)
open WhirHonestMainSelection (left right)
open WhirHonestQueryState (base finish)
open WhirFixedAssignment (compiled)
open WhirRepresentative (step)
open WhirRootRegistration (packets)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageReader (Spec resize)
open WhirVeilOffsets (tailEnd)
open WhirMainInner (Readers)
open WhirProbeRound (Checks)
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


def cost (q : ℕ) := paid q + (WhirProbeSchedule.price q + WhirProbeSchedule.price q)

theorem split (q : ℕ) :
    cost q + (WhirProbeRound.total q + WhirProbeRound.total q) = WhirProbePrice.extra q := by
  rw [← WhirHonestMainPrice.split]
  unfold cost WhirHonestMainChecks.remaining
  ac_rfl

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))

def Rounds (z : Job u × World) (w : World) :=
  let c := u.base
  (Checks (step c.k) prog c.d c.lc (bits c.pow18) c.x (base u z).base.l w ∨
    WhirHonestScalarSchedule.Checks c.d c.lc (bits c.pow18) c.x (base u z).base.l prog w) ∧
  (Checks (step c.k) prog c.d c.rc (bits c.pow18) c.y (base u z).base.z w ∨
    WhirHonestScalarSchedule.Checks c.d c.rc (bits c.pow18) c.y (base u z).base.z prog w)

def Protected (z : Job u × World) (w : World) :=
  Rounds u prog z w → ∀ rs,
    let c := compiled (finish u z rs)
    Headers c.l c.z c.budget (packets c.reg) prog w →
    WhirHonestFoldWire.Opening c prog w

def Bound {X : Type} (pre : OracleProgram.Program X) (sel : X → Job u × World) :=
  ∃ e : Set World, law e ≤ cost u.base.budget ∧
    ∀ w ∉ e, Protected u prog (sel (answer pre w)) w

theorem general {X : Type} (pre : OracleProgram.Program X)
    (sel : X → Job u × World) (sep : WhirHonestNonceScope.Separated pre) :
    Bound u prog pre sel := by
  let c := u.base
  obtain ⟨e,se,he⟩ := price c.l c.z c.pow18 c.d c.budget c.x c.y c.lc c.rc prog
  obtain ⟨f,sf,hf⟩ := WhirHonestMainSchedule.all pre (step c.k) prog c.lc c.d (bits c.pow18) c.x c.l
    (fun x => (base u (sel x)).base.l) (fun x => left u c.d (sel x).1) sep
  obtain ⟨g,sg,hg⟩ := WhirHonestMainSchedule.all pre (step c.k) prog c.rc c.d (bits c.pow18) c.y c.z
    (fun x => (base u (sel x)).base.z) (fun x => right u c.d (sel x).1) sep
  refine ⟨e ∪ (f ∪ g),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf sg))),?_⟩
  intro w out ok rs cfg heads
  simp only [Set.mem_union,not_or] at out
  let z := sel (answer pre w)
  exact he w out.1 (base u z).base.l (base u z).base.z (left u c.d z.1) (right u c.d z.1)
    ⟨hf w out.2.1,ok.1⟩ ⟨hg w out.2.2,ok.2⟩ (packets cfg.reg) cfg.fuel heads

theorem selected :
    Bound u prog (collectState u recipes space aux l fields)
      (fun st => read u recipes space fields st.1) :=
  general u prog _ _ (WhirHonestNonceState.domains u recipes space aux l fields)

end
end FormalProof4FHE.HasteBoots.WhirHonestMainProtection
