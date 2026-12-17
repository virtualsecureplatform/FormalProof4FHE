module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSide
public import FormalProof4FHE.HasteBoots.WhirHonestNativeAnchor

@[expose] public section
/-! Write the folded VEIL tail after the row draws. The sampler already
computes the masked right hand side from the actual auxiliary memory. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeBlinding
open InputIndexedOracle NativeTranscript
open NativeFields (Goldilocks)
open WhirGoldFour (K)
open WhirPulled (lift)
open WhirHonestNativeVeil (Tail wire)
open WhirHonestNativeStage (Stage)
open WhirHonestNativeAllocation (equations gates)
open WhirJointList (Bundle)
open WhirAuxLinear (poly)
open WhirForkExecution (Series)
open WhirStageReader (Spec Message)
open WhirHonestStageSampler (Plan generate)
open WhirHonestLoop (Run)
noncomputable section

structure Blinding (r : ℕ) where
  mask : ℕ → K
  tail : Tail
  rows : Fin r → Fin 228 → Goldilocks

variable {p r : ℕ} (v : Blinding r)
def tails (i : Fin r) : Tail := lift ∘ v.rows i
def bundle : Bundle r := fun i => poly (tails v i)

theorem bounded : WhirHonestCodeword.Bounded (bundle v) :=
  fun i => Nat.lt_succ_of_le (WhirAuxLinear.degree (n := 227) (tails v i))

def suffix (_ _ : K) (t : Series r) (z : K) : Input :=
  WhirVeilOffsets.suffix (WhirClaimWords.encode z (fun _ => false))
    (wire t.xs v.tail (tails v))

variable {s : WhirLookupRegistration.Setup} {c : WhirGkrLayout.Chain s equations gates}
    {d : WhirGkrTerminal.Data s} (u : Stage c d r)

def install : Stage c d r where
  cfg := u.cfg
  routes := u.routes
  reg := u.reg
  source := {u.source with suffix := suffix v}
  tails := bundle v
  bounded := bounded v
  member := u.member

theorem attach (bs : Input) :
    WhirHonestNativeAnchor.attach (install v u) bs =
      install v (WhirHonestNativeAnchor.attach u bs) := rfl

variable (cfg : Spec p r) (msg : Message cfg)
def Sent := msg.suffix = suffix v msg.out.gamma.2 msg.out.beta.2 msg.out.fold msg.rhs

theorem sent (pr : NativeRootMessage.Digest) (fuel : ℕ) (a : WhirOtp.Memory)
    (plan : Plan cfg) (w : World) (obs : List Observation)
    (set : plan.suffix = suffix v) (run : Run w (generate cfg pr fuel a plan) msg obs) :
    Sent v cfg msg := by
  have eq := ((WhirHonestStageSampler.exact_run cfg pr fuel a plan).mp run).1
  have h := congrArg (fun m : Message cfg => m.suffix) eq
  have z := congrArg (fun m : Message cfg => m.rhs) eq
  unfold Sent
  rw [h,z,← set]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeBlinding
