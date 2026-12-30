module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupResult
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLoad

@[expose] public section
/-! Recover the row-major weights directly from the stage vectors delivered by the file loader. -/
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
variable (a : Setup) (role : Bool) (obj : Installed)

def recover (i : Fin 6) (s : StageData) : Weights Goldilocks i :=
  (Parameters.layout i).symm fun j => s.plan.weights[j.val]?.getD 0

def readBack : Setup := fun i =>
  match obj.stages[(indices role).idxOf i]? with
  | some s => recover i s
  | none => 0

theorem recover_stage (i : Fin 6) : recover i (stageAt a i) = a i := by
  apply (Parameters.layout i).injective
  rw [recover,Equiv.apply_symm_apply]
  funext j
  simp [stageAt,planAt,stageWords,j.isLt]

theorem read_back (i : Fin 6) (mem : i ∈ indices role) :
    readBack role (expected H a role) i = a i := by
  rw [readBack,expected]
  dsimp only
  rw [List.getElem?_map,List.getElem?_idxOf mem]
  exact recover_stage a i

theorem at_index (n : ℕ) :
    (indices role)[n]? = if n < (indices role).length then some (stageNumber role n) else none := by
  split
  · rename_i lt
    cases role <;> simp only [indices,List.length_cons,List.length_nil] at lt <;>
      interval_cases n <;> rfl
  · rename_i ge
    exact List.getElem?_eq_none (le_of_not_gt ge)

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
