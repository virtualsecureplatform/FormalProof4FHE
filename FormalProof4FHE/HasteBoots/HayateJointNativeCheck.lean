module
public import FormalProof4FHE.HasteBoots.HayateJointNativeInitial

@[expose] public section
/-! Both directions of the terminal comparison for the
submitted rounds and targets. No witness or consistency between
the target vector and the committed rows is used here. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open HayateRustBatch (Chain gamma rho variableAt)
open Protocol16VirtualAndQromSecurity (batchFoldNext)
open HayateReadBatch (coeff)
variable {u : Input p} (v : Valid u pf) (coins : Fin (dim p + 2) → HayateProfiles.Tape)


def first :=
  initial (scenario v) (gamma ((batch v).trace coins)) (rho ((batch v).trace coins))

def last :=
  fold (first v coins) pf.rounds.val (point v coins)

def test :=
  terminal (scenario v) (gamma ((batch v).trace coins)) (rho ((batch v).trace coins))
    (point v coins) (batch v).opened (dim p) = last v coins

theorem first_eq :
    first v coins = ((batch v).trace coins).req.target (gamma ((batch v).trace coins))
      (rho ((batch v).trace coins)) :=
  initial_eq _ _ _ (HayateDeferredStages.bounded _ v.layout).2 (dim p)

theorem last_eq :
    let tr := (batch v).trace coins
    tr.finalState.gamma = gamma tr ∧ tr.finalState.rho = rho tr ∧
      tr.finalState.claim = last v coins ∧ tr.finalState.xs = point v coins := by
  have h := chain v coins (first v coins)
  rw [first_eq] at h
  unfold last
  rw [first_eq]
  exact HayateRustBatch.replay _ h

theorem test_iff :
    test v coins ↔ ((batch v).trace coins).finalState.check := by
  let tr := (batch v).trace coins
  obtain ⟨g,rh,e,h⟩ := last_eq v coins
  rw [test,terminal_eq,HayateQuantumBatchFold.State.check,g,rh,e,h,tr.final_shape.1]
  exact eq_comm

theorem point_eq :
    (rawPoint v coins).val.map value = ((batch v).trace coins).finalState.xs :=
  (raw_eq v coins).trans (last_eq v coins).2.2.2.symm

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
