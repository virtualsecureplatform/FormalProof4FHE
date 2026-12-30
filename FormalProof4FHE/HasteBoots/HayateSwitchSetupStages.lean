module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupHeader

@[expose] public section
/-! Compose the extracted stage loop and bound its steps without running on a concrete multi-megabyte file. -/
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
variable (a : Setup) (buf : Bytes) (ss : List StageData) (is : List (Fin 6))

def stageInput := (is.flatMap (stageWords a)).map limb
def records := is.flatMap (Parameters.record a)
def loopCost := (is.map (stageCost a)).sum

theorem stages_path :
    Code.Path (buildVM H) Code.buildSetup
      (outer buf ss (is.map geometryAt) (stageInput a is)) (loopCost a is)
      (outer (buf ++ records a is) (ss ++ is.map (stageAt a)) [] []) := by
  induction is generalizing buf ss with
  | nil =>
    rw [records,List.flatMap_nil,List.map_nil,List.map_nil,List.append_nil,List.append_nil]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | cons i is ih =>
    have step := (stage_path H a i buf ss (is.map geometryAt) (stageInput a is)).trans
      (ih _ _)
    simp only [stageInput,records,loopCost,List.flatMap_cons,List.map_cons,List.sum_cons,
      List.map_append,List.append_assoc,List.cons_append,List.nil_append] at step ⊢
    exact step

theorem pieces_le (us : List Goldilocks) : (Blocks.chunks 2047 us).length ≤ us.length := by
  induction us using (measure (List.length (α := Goldilocks))).wf.induction with
  | h us ih =>
    rw [Blocks.chunks]
    split
    · simp
    · rename_i h
      have p := List.length_pos_iff.mpr h
      have lt : (us.drop 2048).length < us.length := by rw [List.length_drop]; omega
      exact Nat.succ_le_of_lt ((ih _ lt).trans_lt lt)

theorem cost_le :
    loopCost a is ≤ 49*is.length + 9*(is.map Parameters.count).sum := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    have h := pieces_le (stageWords a i)
    rw [stage_length] at h
    simp only [loopCost,List.map_cons,List.length_cons,List.sum_cons,stageCost] at ih ⊢
    omega

theorem tagged (role : Bool) :
    separator ++ records a (indices role) = Parameters.bytes a role := by
  cases role <;> simp only [indices,records,separator,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Parameters.bytes,List.append_assoc]

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
