module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeUnmask

@[expose] public section
/-! Construct the mask row and derive all unblinded opening claims from
the registered source rows, the reader and the local stage run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeIssuance
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeBlinding (Blinding Sent)
open WhirHonestNativeUnmask (source bank Claims Paid frame unmasked)
open WhirHonestNativeRows (Issued)
open WhirHonestNativeSymbols (polys)
open WhirHonestNativeFold (symbol row)
open WhirHonestEncodedReader (Encoded)
open WhirStageReader (Spec Branch read pre)
open WhirStageWire (Batch)
open WhirHonestLogs (Local truthful)
open WhirHonestResolved (prover)
open WhirLiftBatch (Row unblind)
open WhirJointWeights (compress)
open WhirAuxLinear (combine)
open WhirOtp (Memory pad)
open WhirGoldFour (K)
noncomputable section

variable {r t : ℕ} (v : Blinding r) (a : Memory) (b : Batch r t)

def initial : Row (2^20) :=
  (fun i => symbol v.mask (combine v.tail) (WhirJointBatch.main.xs i),
   WhirSharedSumcheck.dot (2^18) v.mask (compress b.pkt.weights b.beta) + pad a b.offset,
   fun i => symbol v.mask (combine v.tail) (b.alpha i))

theorem mask (o : WhirMainInner.Batch) (hw : o.weights = compress b.pkt.weights b.beta)
    (ha : o.alpha = b.alpha) : unblind (initial v a b) (pad a b.offset) =
    row o v.mask (combine v.tail) := by
  simp only [unblind,initial,row,hw,ha,add_sub_cancel_right]

variable {s : WhirLookupRegistration.Setup} {n m : ℕ} {c : WhirGkrLayout.Chain s n m}
    {d : WhirGkrTerminal.Data s} {cfg : Spec d.shape.extra r}
    (pr : Digest) (fuel : ℕ) (z : Branch c d cfg) (x : WhirHonestPointers.Plan s r) (w : World)
local notation "D" => read cfg pr (pre cfg z.payload)

theorem claims (h : Local pr fuel a z x w) : Claims x.v a D := by
  obtain ⟨src,part,eq,consistent,_,_,gamma,wire⟩ :=
    WhirHonestStageRun.frames pr fuel a z (prover pr z x) h.emitted (truthful _ _)
  exact WhirHonestStageInputs.claims x a z pr
    ⟨src,z.payload.out.gamma.2,part,eq,consistent,gamma,wire⟩

theorem paid (h : Local pr fuel a z x w) : Paid a cfg z.payload pr :=
  WhirHonestStageRun.residual pr fuel a z (prover pr z x) h.emitted (truthful _ _)

theorem issued (h : Local pr fuel a z x w) (sent : Sent v cfg z.payload)
    (enc : Encoded (bank v x.v) D) (init : (D).init = initial v a D) :
    Issued (polys (source v x.v a D)) pr cfg z.payload := by
  have f := frame v a cfg z.payload pr (paid a pr fuel z x w h) sent
  refine ⟨f.1,f.2,?_,?_⟩
  · rw [init]
    exact mask v a D (WhirMainStages.opening cfg z.payload pr) rfl rfl
  · exact unmasked v x.v a D enc (claims a pr fuel z x w h)
      (WhirMainStages.opening cfg z.payload pr) rfl rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeIssuance
