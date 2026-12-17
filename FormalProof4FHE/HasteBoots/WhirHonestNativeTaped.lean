module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilRun

@[expose] public section
/-! Recover the installed package from the selected job and observation tape alone. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeTaped
open InputIndexedOracle NativeTranscript
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestNativeVeilJob (pkg)
open WhirHonestNativeOpenings (Both installed)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeVeilPackets (Programmed)
open WhirHonestReaderTape (recorded messages)
open WhirHonestReaderFixed (recipe)
open WhirHonestStageRegistry (Ready entry)
open WhirHonestCompiledWriter (Valid)
open WhirFixedAssignment (Fixed)
noncomputable section

variable (u : Fixed) (j : Job u) (t : World)

def replay := recipe t (fixed u j) (plan u j)
def package := entry u.base.d u.base.fuel u.aux t (replay u j t)

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout) (w : World)
local notation "V" => target aux l u w j
local notation "X" => selected u w j
local notation "T" => recorded (fixed u j) (plan u j) w

theorem same (ready : Ready u.base.d u.base.fuel u.aux w (plan u j))
    (built : ∃ i k, Valid V X w aux l j.h i k) :
    package u j T = pkg aux l u w j := by
  obtain ⟨i,k,h⟩ := built
  obtain ⟨obs,run⟩ := h.packageRun
  have eq := (messages (fixed u j) (plan u j) w ready).2
  refine Eq.trans ?_ (WhirHonestStageRegistry.sampled u.base.d u.base.fuel u.aux w X run)
  unfold package replay entry
  exact congrArg (WhirHonestPackageSampler.assemble u.aux X) eq.symm

variable (v : Blinding u.base.rl) (y : Blinding u.base.rr)

def Recorded := Both u.base.d u.aux (replay u j t) v y (package u j t)

theorem assigned (ready : Ready u.base.d u.base.fuel u.aux w (plan u j))
    (prog : Programmed j.seed v y) (built : ∃ i k, Valid V X w aux l j.h i k) :
    Recorded u j T v y := by
  unfold Recorded
  rw [same u j aux l w ready built]
  exact installed aux l u w j v y prog built
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeTaped
