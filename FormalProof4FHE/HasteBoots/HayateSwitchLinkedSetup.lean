module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupExact

@[expose] public section
/-! Initialize the release verifier with the stages, digest and weights returned by both extracted input routines. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
open Material (Installed StageData expected readBack)
variable (api : Backend) (arg : Rust.Public) (pf : Rust.Proof) (obj : Installed)


def layerOf (a : Setup) (j : Fin 6) (s : StageData) : Layer (Atom a) :=
  ⟨s.plan.k,s.rows,s.samples,s.draws,fun
    | 1 => .word s.plan.n
    | 4 => .custom (.code j)
    | _ => .empty⟩

/-- A code handle denotes a stage of the recovered setup. Only valid
stage indices are in the slice exposed to the verifier. -/
def fromStages (a : Setup) (role : Bool) (i : ℕ) : Layer (Atom a) :=
  let j := stageNumber role i
  match obj.stages[i]? with
  | some s => layerOf a j s
  | none => Model.stageAt a j

theorem stage_array (a : Setup) (role : Bool) :
    fromStages (expected api.hash a role) a role =
      fun i => Model.stageAt a (stageNumber role i) := by
  funext i
  unfold fromStages expected
  dsimp only
  rw [List.getElem?_map,Material.at_index]
  split_ifs <;> rfl

theorem stage_count (a : Setup) (role : Bool) :
    (expected api.hash a role).stages.length - 1 = links role := by
  simp only [expected,List.length_map]
  cases role <;> rfl

def installedFrame (a : Setup) : Option (Args (Atom a) × Cursor) := do
  let (p,log) ← Weight.execute api.hash (Model.weights arg) arg.mode
  let loaded := load arg pf (payloadOf a obj.tag p)
  let w := ofList (scalar (a := a) ∘ value) p.values
  pure ({loaded with
      links := obj.stages.length - 1
      stage := fromStages obj a arg.role
      weights := w},
    ⟨obj.tag,Parameters.bytes a arg.role::log,[]⟩)

theorem installedFrame_eq (a : Setup) :
    installedFrame api arg pf (expected api.hash a arg.role) a =
      prepareFrame api (Parameters.tail a) arg pf a := by
  unfold installedFrame prepareFrame
  rw [stage_count,stage_array,Material.expected_tag,← Parameters.preimage]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
