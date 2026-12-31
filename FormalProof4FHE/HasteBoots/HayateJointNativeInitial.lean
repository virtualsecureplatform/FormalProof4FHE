module
public import FormalProof4FHE.HasteBoots.HayateJointNativeTerminal

@[expose] public section
/-! The initial claim in verifier order. Horner evaluation
uses only the available queries and always restarts at zero. -/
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


def horner (s : Stage p) (k : Fin s.numRows) (γ : K) :=
  (List.ofFn (fun i : Fin (s.queries.length * 8) => s.value k i.val)).reverse.foldl
    (fun a b => a * γ + b) 0

def initial :=
  ∑ s : Fin ss.length, ∑ k : Fin (ss.heights s),
    ρ ^ (WhirTableRows.offset ss.heights s + k.val) * horner ss[s.val] k γ

theorem initial_eq (sizes : ∀ s : Fin ss.length, HayateDeferredPadding.Sized ss[s.val]) (d : ℕ) :
    initial ss γ ρ = (ss.request d).target γ ρ := by
  rw [initial,HayateDeferredSum.target]
  apply sum_congr rfl
  intro s _
  rw [← HayateDeferredSum.subgroup]
  apply sum_congr rfl
  intro k _
  rw [HayateDeferredPadding.shorter ss s (sizes s) k γ ]
  unfold horner
  rw [HayateDeferredSum.horner]
  rfl

theorem table_order (s : Fin ss.length) :
    rowSum ss ρ targets s =
      ∑ j : Fin ss[s.val].columns.length, ∑ k : Fin (ss[s.val].physical j),
        ρ ^ (WhirTableRows.offset ss.heights s +
          (WhirTableRows.offset ss[s.val].physical j + k.val)) *
            targets (p.global ss[s.val].columns[j.val].table k) := by
  unfold rowSum
  erw [nested ss[s.val].physical]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  change ρ ^ (_ + (ss[s.val].slot j k).val) *
    targets (ss[s.val].address (ss[s.val].slot j k)) = _
  rw [Stage.address_slot, Stage.offset]

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
