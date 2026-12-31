module
public import FormalProof4FHE.HasteBoots.HayateJointNativeInput

@[expose] public section
/-! Replay the submitted projective polynomials in order,
using the scalar draws after gamma and rho. The resulting point is
also the point serialized into the joint opening seed. -/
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


def step (x : K) (pair : Sextic × Sextic) (z : K) :=
  let l := value pair.1
  let e := value pair.2
  l + z * (x - l - l - e + e*z)

theorem step_eq (x : K) (pair : Sextic × Sextic) (z : K) :
    step x pair z = batchFoldNext x (coeff pair) z := by
  change value pair.1 + z * (x - value pair.1 - value pair.1 - value pair.2 +
    value pair.2 * z) = batchFoldNext x (value pair.1,value pair.2) z
  simp only [batchFoldNext]
  ring

def fold (x : K) (ps : List (Sextic × Sextic)) (xs : List K) :=
  (ps.zip xs).foldl (fun s y => step s y.1 y.2) x

theorem fold_run {ps : List (Sextic × Sextic)} {xs : List K}
    (len : ps.length = xs.length) (x : K) :
    Chain x (ps.map coeff) xs (fold x ps xs) := by
  induction ps generalizing xs x with
  | nil =>
    have h : xs = [] := List.eq_nil_of_length_eq_zero len.symm
    subst xs
    exact .nil x
  | cons a ps ih =>
    cases xs with
    | nil => simp at len
    | cons z xs =>
      rw [fold,List.zip_cons_cons,List.foldl_cons,List.map_cons]
      dsimp only
      rw [step_eq]
      exact .cons (ih (Nat.succ.inj len) _)

def point (v : Valid u pf) (coins : Fin (dim p+2) → HayateProfiles.Tape) :=
  List.ofFn (variableAt ((batch v).trace coins))

theorem point_length : (point v coins).length = dim p := List.length_ofFn

theorem dimension_fit (p : HayateReadRows.Plan r) : dim p < 2^64 := by
  rw [dim,dimension]
  split <;> decide

def rawPoint : Vec Sextic :=
  ⟨(point v coins).map sextic,by rw [List.length_map,point_length]; exact dimension_fit p⟩

theorem raw_eq : (rawPoint v coins).val.map value = point v coins := vector_sextic _

theorem chain (initial : K) :
    Chain initial (List.ofFn (batch v).sent) (point v coins)
      (fold initial pf.rounds.val (point v coins)) := by
  rw [polynomial_order]
  exact fold_run (v.rounds.trans (point_length v coins).symm) _

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
