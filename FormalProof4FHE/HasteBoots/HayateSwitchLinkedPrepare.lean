module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightResult
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedFinish

@[expose] public section
/-! Construct the starting frame from the slice, digest and query log returned by Binding::prepare. -/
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
variable (api : Backend) (rest : SetupTail) (arg : Rust.Public) (pf : Rust.Proof)

def payloadOf (a : Setup) (tag : Digest) (p : Prepared) : Payload (Atom a) where
  extension := scalar ∘ value
  digest := digest
  opening x := .custom (.opening (Serialize.opening x))
  tag := digest tag
  prepared := preparedDigest p.digest
  plan := planSlots a

def prepareFrame (a : Setup) : Option (Args (Atom a) × Cursor) := do
  let key := keyInput rest arg
  let tag := api.hash key
  let (obj,log) ← Weight.executeApi api arg.weights arg.mode
  let loaded := load arg pf (payloadOf a tag obj)
  let w := ofList (scalar (a := a) ∘ value) obj.values
  pure ({loaded with weights := w},⟨tag,key::log,[]⟩)

theorem weights_eq : arg.weights.map Serialize.lift = Model.weights arg := by
  rw [Model.weights,List.map_map,show Serialize.lift = sextic ∘ value from funext Serialize.lift_eq]

theorem prepareFrame_eq (a : Setup) :
    prepareFrame api rest arg pf a =
      some (load arg pf (inputs api rest arg),Model.initial api rest arg) := by
  rw [prepareFrame,Weight.executeApi_eq,Weight.execute_eq,weights_eq]
  dsimp only [Bind.bind,Option.bind,Wire.prepare]
  have same : Weight.events api.hash arg.weights arg.mode =
      match arg.mode with
      | .direct => []
      | .chunked => Wire.blocks (Model.weights arg) ++ [Wire.vector api.hash (Model.weights arg)] := by
    cases arg.mode <;> simp only [Weight.events,Weight.queries,weights_eq]
  rw [same]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
