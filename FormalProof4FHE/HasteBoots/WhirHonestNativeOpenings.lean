module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilJob
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilReader

@[expose] public section
/-! Produce the two initialized opening inputs from the actual installed
messages. The two readers use exactly the packets of the selected job. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeOpenings
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirHonestPackageSampler (Recipe generate left right)
open WhirHonestLoop (Run)
open WhirHonestResolved (batch)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeUnmask (bank source)
open WhirHonestNativeVeilPackets (Programmed emitted)
open WhirHonestNativeVeilReader (setRow input copy issued)
open WhirHonestNativeRows (Issued)
open WhirHonestNativeSymbols (polys)
open WhirOtp (Memory)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompiledWriter (Valid)
open WhirHonestQuerySchedule (Job)
open WhirHonestNativeVeilJob (reader pkg)
open WhirFixedAssignment (Fixed)
noncomputable section

section
variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (x : Recipe l z s t n m k)
    (v : Blinding rl) (u : Blinding rr)
    {w : World} {obs : List Observation} {p : Package l z s t n m k}

def Assigned {p r : ℕ} (v : Blinding r) (xs : WhirJointSource.Values r)
    (cfg : Spec p r) (msg : WhirStageReader.Message cfg)
    (f : Input → WhirLiftBatch.Row (2^20)) :=
  Issued (polys (source v xs a (WhirStageReader.read cfg pr (WhirStageReader.pre cfg msg))))
    pr (setRow cfg f) (copy cfg f msg)

def Both (p : Package l z s t n m k) :=
  Assigned pr a v (left x).v _ p.left.payload
    (input v a pr (WhirStageReader.resize l p.leftWidth)) ∧
  Assigned pr a u (right x).v _ p.right.payload
    (input u a pr (WhirStageReader.resize z p.rightWidth))

theorem pair (h : Programmed x v u) (run : Run w (generate pr fuel a x) p obs)
    (routes : WhirHonestPackageFields.Routes x)
    (readers : WhirHonestPackageFields.Readers pr fuel p obs) : Both pr a x v u p := by
  have enc := WhirHonestEncodedPackage.encoded pr fuel a x
    (fun _ => bank v (left x).v) (fun _ => bank u (right x).v) h.bl h.dr run
  have stage := WhirHonestPackageFields.stages pr fuel a x run routes readers
  have bytes := emitted pr fuel a x v u h run
  exact ⟨issued v a pr (input v a pr (WhirStageReader.resize l p.leftWidth)) fuel p.left (left x) w stage.1 bytes.1 enc.1 rfl,
    issued u a pr (input u a pr (WhirStageReader.resize z p.rightWidth)) fuel p.right (right x) w stage.2 bytes.2 enc.2 rfl⟩
end

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (w : World) (j : Job u)
    (v : Blinding u.base.rl) (y : Blinding u.base.rr)
local notation "V" => target aux layout u w j
local notation "X" => selected u w j

def AtJob := Both u.base.d u.aux X v y (pkg aux layout u w j)

theorem installed (h : Programmed j.seed v y) (built : ∃ i k, Valid V X w aux layout j.h i k) :
    AtJob aux layout u w j v y := by
  obtain ⟨i,k,ok⟩ := built
  obtain ⟨obs,run⟩ := ok.packageRun
  exact pair u.base.d u.base.fuel u.aux X v y (reader u w j v y h)
    (WhirHonestCombined.observed w (congrArg Prod.fst run)) ok.routes ok.readers

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeOpenings
