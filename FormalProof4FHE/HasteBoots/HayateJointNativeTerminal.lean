module
public import FormalProof4FHE.HasteBoots.HayateJointNativeFold

@[expose] public section
/-! The sparse terminal uses only the rows named by a
stage. Its running rho exponent counts all preceding physical rows,
including rows from previous stages. -/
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

open HayateDeferredOrder (Stage Stages)
open HayateDeferredSum (nested)
open WhirAuxLinear (combine)
variable (ss : Stages p) (γ ρ : K) (xs : List K) (targets : Fin r → K)


def weightBank (d : ℕ) (s : Fin ss.length) (x : ℕ) :=
  WhirAuxLinear.combine (fun j : Fin (ss[s.val].queries.length*8) => ss[s.val].weight d j.val x) γ

def factors (d : ℕ) (s : Fin ss.length) :=
  WhirBatchFold.bind xs (weightBank ss γ d) s 0

theorem weight_eq (d : ℕ) :
    weightBank ss γ d = (ss.request d).compressed γ :=
  funext fun s => funext fun x => (HayateDeferredPadding.weight ss s d γ x).symm

def rowSum (s : Fin ss.length) :=
  ∑ k : Fin (ss.heights s), ρ ^ (WhirTableRows.offset ss.heights s + k.val) *
    targets (ss[s.val].address k)

theorem row_eq (d : ℕ) (s : Fin ss.length) :
    (∑ i : Fin ss.total, if (ss.request d).stage i = s then
      ρ ^ i.val * targets ((ss.request d).addr i) else 0) = rowSum ss ρ targets s := by
  erw [nested ss.heights]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro k _
    change (if (ss.request d).stage (ss.slot s k) = s then
      ρ ^ (ss.slot s k).val * targets ((ss.request d).addr (ss.slot s k)) else 0) = _
    erw [(ss.address d s k).1,(ss.address d s k).2,ss.offset,ite_eq_left rfl]
  · intro a _ ne
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun eq => ne ((ss.address d a k).1.symm.trans eq))
  · simp

def terminal (d : ℕ) :=
  ∑ s : Fin ss.length, factors ss γ xs d s * rowSum ss ρ targets s

theorem terminal_eq (d : ℕ) :
    terminal ss γ ρ xs targets d = (ss.request d).terminal γ ρ xs targets := by
  unfold terminal HayateBatchFold.Requests.terminal
  apply sum_congr rfl
  intro s _
  erw [factors,weight_eq,← row_eq ss ρ targets d s,mul_comm]
  apply congrArg (· * _)
  apply sum_congr rfl
  intro k _
  split_ifs <;> rfl

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
