module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSelection
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecover
public import FormalProof4FHE.HasteBoots.WhirHonestNativeDecoder

@[expose] public section
/-! A fixed parser recovers the installed arithmetic from the pre-wire record.
The accepted statement and the sampled lookup data have distinct decoders. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeCertificate
open InputIndexedOracle NativeTranscript
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeRecord (issue parse)
open WhirHonestNativeCoverage (replay)
open WhirHonestNativeRecover (recovered restore)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base chosen sampled)
open WhirHonestNativeSelection (atJob forRequest)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySchedule (plan)
open WhirHonestQuerySampling (report)
open WhirHonestReaderTape (recorded)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestHeader (Header)
open WhirHonestAdaptivePlan (value)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestCompiled (spec)
open WhirFixedAssignment (Fixed compiled)
noncomputable section

variable (r : Request) (ok : r.table.ready = true) (w : World)
local notation "u" => fixed (base r ok)
local notation "j" => chosen r ok w

def decode (bs : Input) : Option Fixed := (parse r ok bs).map (restore u)

private theorem reconstitute (a : Fixed) (b : WhirHonestQuerySchedule.Job a)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
    (digest : b.key = WhirHonestRegistryReplay.key aux l a w)
    (ready : WhirHonestStageRegistry.Ready a.base.d a.base.fuel a.aux w (plan a b)) :
    restore a (b,recorded (WhirHonestQuerySchedule.fixed a b) (plan a b) w) = atJob a aux l w b :=
  recovered a b aux l w digest ready

set_option maxHeartbeats 950000 in
theorem recover (first : FirstOnly r.layout) (hit : sampled r ok w) :
    decode r ok (value (issue r ok) w) = some (forRequest w r ok) := by
  have schedule : value (replay r ok) w =
      (j,recorded (WhirHonestQuerySchedule.fixed u j) (plan u j) w) :=
    (report u (plans (base r ok)) (space (base r ok)) r.advice.aux r.layout r.fields w first).1
  unfold decode
  rw [(WhirHonestNativeRecord.exact r ok w).1,schedule,Option.map_some]
  exact congrArg some (reconstitute w u j r.advice.aux r.layout hit.digest hit.ready)

theorem filled (h : Header) (g : Wire r.table.design.c.k)
    (first : FirstOnly r.layout) (hit : sampled r ok w) :
    decode r ok (value (issue r ok) w) = some (forRequest w (fill r h g) ok) := by
  rw [WhirHonestNativeSelection.unchanged w r ok h g first]
  exact recover r ok w first hit

private theorem matchAt (a : Fixed) (b : WhirHonestQuerySchedule.Job a)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g) (l : WhirHonestLayout.Layout)
    (z : Parent) :
    (spec (compiled (atJob a aux l w b)) z).claims =
      (spec (compiled (WhirHonestQuerySelector.installed aux l a w b)) z).claims :=
  WhirHonestNativeRecover.claims a b aux l w z

theorem mult (z : Parent) :
    (spec (compiled (forRequest w r ok)) z).claims = (spec (caseAt r ok w) z).claims :=
  matchAt w u j r.advice.aux r.layout z

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeCertificate
