module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupStages
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupWindows

@[expose] public section
/-! Both file-backed builds consume exactly their own segment and commit to the same bytes used in replay. -/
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

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open NativeTranscript (utf8)
open Parameters (limb)
variable (H : Bytes → Digest)
variable (a : Setup) (role : Bool)

def expected : Installed :=
  ⟨(indices role).map (stageAt a),H (Parameters.bytes a role)⟩

def fuel (role : Bool) :=
  (49*(indices role).length + 9*wordCount role) + (6+(7*((indices role).length-1)+4))

def build (ys : SourceWords) : Option (Installed × SourceWords) := do
  let (v,s) ← Code.eval (sourceBuildVM H) Code.buildSetup (6+fuel role) (args role) ys
  pure (← readInstalled v,s)

theorem body_total :
    Code.Total (buildVM H) Code.buildSetup
      (outer separator [] ((indices role).map geometryAt) (inputWords a role)) (fuel role)
      (installed H (Parameters.bytes a role) ((indices role).map (stageAt a)) []) := by
  have path := stages_path H a separator [] (indices role)
  rw [tagged,List.nil_append] at path
  refine (after_stages H _ _ [] (compatible_indices a role)).after path ?_
  rw [List.length_map]
  exact Nat.add_le_add_right (cost_le a (indices role)) _

theorem build_eq :
    build H role (inputWords a role) = some (expected H a role,[]) := by
  obtain ⟨v,s,done,ok,rfl⟩ := (body_total H a role).use (begin_build H (inputWords a role) role)
  rw [build,sourceBuildVM_eq,Code.eval,Code.invoke_add,done]
  change (show Option (Installed × SourceWords) from do pure (← readInstalled v,[])) = _
  rw [ok]
  rfl

theorem expected_tag : (expected H a role).tag = H (setupInput role (Parameters.tail a role)) := by
  rw [Parameters.preimage]
  rfl

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
