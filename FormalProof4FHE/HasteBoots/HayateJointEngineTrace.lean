module
public import FormalProof4FHE.HasteBoots.HayateJointEngineComplete

@[expose] public section
/-! Specialize a completed sampler trace to the tape
encoding used by the security proof. The two computations of
the sparse terminal comparison agree in both directions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

namespace Context
variable (c : Context p)

variable (b : c.Process)

variable (v : Valid c.u c.pf) {coins : Fin (dim p+2) → HayateProfiles.Tape}

theorem stages_eq : c.stages = scenario v := by
  rw [stages,dite_eq_left (show c.admissible from v.layout)]
  rfl

theorem g_eq (ok : b.safe coins) :
    fieldOf b.g = HayateRustBatch.gamma ((batch v).trace coins) := by
  rw [fieldOf,b.gamma_eq v ok,value_sextic]

theorem h_eq (ok : b.safe coins) :
    fieldOf b.h = HayateRustBatch.rho ((batch v).trace coins) := by
  rw [fieldOf,b.rho_eq v ok,value_sextic]

theorem point_eq (ok : b.safe coins) :
    (c.played b).point.map value = point v coins := by
  change b.answers.map value = _
  rw [b.point_bytes v ok,raw_eq]

theorem sum_eq (ok : b.safe coins) :
    c.totalAt b.g b.h (c.played b) = last v coins := by
  rw [totalAt,claimAt,c.stages_eq v,c.g_eq b v ok,c.h_eq b v ok,c.point_eq b v ok]
  rfl

theorem trace_iff (ok : b.safe coins) :
    c.matchesSum b.g b.h (c.played b) ↔ ((batch v).trace coins).finalState.check := by
  rw [matchesSum,c.sum_eq b v ok,computed,c.stages_eq v,c.g_eq b v ok,c.h_eq b v ok,
    c.point_eq b v ok,← test_iff]
  rfl

include v in
theorem credentials {dense : ℕ} (ok : Fits c.u c.pf) (uniform : Path.defaults c.u dense) :
    Vectors.registered (c.piece b) c.pf dense :=
  b.registered c.size v ok uniform

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
