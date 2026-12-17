module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilPackets

@[expose] public section
/-! Preserve constant encoded banks and VEIL writers through chain
retargeting, the observation tape and the installed registry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeVeilJob
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompiledWriter (Valid)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestPackageSampler (left right)
open WhirHonestNativeVeilPackets (Programmed Initialized Prepared pair)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestEncodedReader (resized retained)
open WhirHonestReaderTape (recorded)
open WhirHonestNativeUnmask (bank)
open WhirFixedAssignment (Fixed)
open WhirRootRegistration (packets)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (w : World) (j : Job u)
    (v : Blinding u.base.rl) (y : Blinding u.base.rr)
local notation "V" => target aux layout u w j
local notation "X" => selected u w j

private theorem changed {s : WhirLookupRegistration.Setup} {n m r : ℕ}
    {c : WhirGkrLayout.Chain s n m} {d : WhirGkrTerminal.Data s}
    {cfg : WhirStageReader.Spec d.shape.extra r}
    (b : WhirStageReader.Branch c d cfg) (fresh : WhirGkrLayout.Chain s n m)
    (f : WhirHonestEncodedReader.Bank r) (ok : WhirHonestEncodedReader.Uses cfg f) :
    WhirHonestEncodedReader.Uses (WhirHonestRequery.spec b fresh) f :=
  fun xs => ok xs

theorem retarget (h : Programmed j.seed v y) : Programmed (plan u j) v y := by
  refine ⟨?_,?_,h.first,h.second⟩
  · have hl : left (plan u j) = left j.seed := (WhirHonestRetarget.plans j.seed j.b j.d j.pos).1
    rw [hl]
    exact changed j.seed.base.left j.b (fun _ => bank v (left j.seed).v)
      (resized u.base.l _ j.seed.base.leftWidth h.bl)
  · have hr : right (plan u j) = right j.seed := (WhirHonestRetarget.plans j.seed j.b j.d j.pos).2
    rw [hr]
    exact changed j.seed.base.right j.d (fun _ => bank y (right j.seed).v)
      (resized u.base.z _ j.seed.base.rightWidth h.dr)

theorem reader (h : Programmed j.seed v y) : Programmed X v y := by
  let t := recorded (fixed u j) (plan u j) w
  have p := retarget u j v y h
  refine ⟨?_,?_,p.first,p.second⟩
  · exact retained (fixed u j).base.l (fun _ => bank v (left (plan u j)).v)
      u.base.d u.base.fuel t p.bl
  · exact retained (fixed u j).base.z (fun _ => bank y (right (plan u j)).v)
      u.base.d u.base.fuel t p.dr

abbrev pkg := packets (V).base.reg (WhirHonestCompleteWritten.a V X w aux layout j.h)
local notation "P" => pkg aux layout u w j

theorem installed (h : Programmed j.seed v y) (built : ∃ i k, Valid V X w aux layout j.h i k)
    (init : Initialized u.base.d u.aux v y P) : Prepared u.base.d u.aux X v y P := by
  obtain ⟨i,k,ok⟩ := built
  obtain ⟨obs,run⟩ := ok.packageRun
  exact pair u.base.d u.base.fuel u.aux X v y (reader u w j v y h)
    (WhirHonestCombined.observed w (congrArg Prod.fst run)) ok.routes ok.readers init

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeVeilJob
