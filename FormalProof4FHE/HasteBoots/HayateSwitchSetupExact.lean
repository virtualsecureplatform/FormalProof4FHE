module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupRecover
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupScope

@[expose] public section
/-! The fields recovered from the loaded role determine the entire observed setup, including the hash preimage. -/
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
variable (a b : Setup) (role : Bool)

theorem records_agree (ok : agrees a b role) : records a (indices role) = records b (indices role) := by
  rw [records,records,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [Parameters.record,Parameters.record,Parameters.body,Parameters.body,ok i hi]

theorem same_object (ok : agrees a b role) : expected H a role = expected H b role := by
  have stages_eq : (indices role).map (stageAt a) = (indices role).map (stageAt b) := by
    apply List.map_congr_left
    intro i hi
    simp only [stageAt,planAt,stageWords,ok i hi]
  rw [expected,expected,stages_eq,← tagged,← tagged,records_agree a b role ok]

theorem recovered_agrees : agrees (readBack role (expected H a role)) a role :=
  read_back H a role

theorem recovered_exact :
    expected H (readBack role (expected H a role)) role = expected H a role :=
  same_object H _ _ _ (recovered_agrees H a role)

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
