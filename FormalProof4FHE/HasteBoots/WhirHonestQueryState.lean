module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryPhases

@[expose] public section
/-! Finish the transcript with tree descriptors and digests. All
configuration data are derived locally from the fixed inputs and transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryState
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestPhaseReplay (Records collect mapped)
open WhirHonestQueryPhases (Prefix record read exact_schedule)
open WhirHonestQuerySchedule (Job fixed)
open WhirHonestQuerySelector (writeRoots nextStep program)
open WhirHonestAdaptiveRisk (b d)
open WhirHonestDrawRoots (Pair schedule)
open WhirGroupSlots (Row)
noncomputable section

abbrev State := Prefix × (Row → Pair)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

abbrev base (z : Job u × World) := WhirHonestReaderFixed.fixed z.2 (fixed u z.1)
abbrev packet (z : Job u × World) := (WhirHonestQueryDraw.packet u z).2

def commit (z : Job u × World) :=
  let f := base u z
  let p := packet u z
  schedule l aux (compiled (WhirHonestAdaptiveRisk.fixed f p)) f.aux (b f p) (d f p)

def finish (z : Job u × World) := writeRoots (base u z) (packet u z)

def collectState := collect (record u recipes space aux l fields) fun t =>
  commit u aux l (read u recipes space fields t)

def decode (t : State) := finish u (read u recipes space fields t.1) t.2

private theorem last (z : Job u × World) :
    Records (nextStep aux l u z) (commit u aux l z) (finish u z) :=
  mapped (commit u aux l z) (finish u z)

theorem exact_state :
    Records (program aux l u recipes space fields) (collectState u recipes space aux l fields)
      (decode u recipes space fields) := by
  unfold program collectState decode
  exact WhirHonestPhaseReplay.sequence (exact_schedule u recipes space aux l fields)
    (g := fun t => commit u aux l (read u recipes space fields t))
    (h := fun t => finish u (read u recipes space fields t)) (fun _ => last u aux l _)

open WhirStageReader (Spec resize)
open WhirGuardedWitness (stage)

def preflight (c : WhirLogSelection.Case) :=
  WhirGuardedWitness.check c.l c.z c.budget c.n

private theorem resized {p q r : ℕ} (cfg : Spec p r) (eq : p = q) :
    stage (resize cfg eq) = stage cfg := by
  subst q
  rfl

theorem static_guard (z : Job u × World) (rs : Row → Pair) :
    preflight (compiled (finish u z rs)) = preflight u.base := by
  change (decide (u.base.budget ≤ 2^46 ∧ u.base.budget * u.base.n ≤ 2^140) &&
    stage (resize u.base.l z.1.seed.base.leftWidth) &&
    stage (resize u.base.z z.1.seed.base.rightWidth)) = _
  rw [resized,resized]
  rfl

private theorem original (z : Job u × World) (rs : Row → Pair) :
    (finish u z rs).claim = u.claim := rfl

theorem claim (t : State) : (decode u recipes space fields t).claim = u.claim := by
  unfold decode
  exact original u (read u recipes space fields t.1) t.2

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryState
