module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupLoad

@[expose] public section
/-! Split the validated byte array at the computed count and reborrow the selected iterator into the constructor. -/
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
variable (role : Bool) (x : Bytes) (a : Setup)

attribute [local irreducible] Parameters.file inputWords

def sliced : Frame :=
  ⟨33,[(1,.flag role),(28,.pair (bytes (x.take (8*wordCount false)))
    (bytes (x.drop (8*wordCount false))))],()⟩

def selected (ys : SourceWords) : Frame := ⟨37,[(1,.flag role),(34,chunks ys)],()⟩

theorem split_path (le : 8*wordCount false ≤ x.length) :
    Code.Path (loadVM H) Code.loadSetup (validated role x (ok (bytes x))) 6 (sliced role x) := by
  intro b
  let e := validated role x (ok (bytes x))
  let m := e.before (loadVM H) Code.loadSetup b 5
  have step : (loadVM H).run Code.loadSetup (e.start b) 6 =
      Code.resume 28 33
        (if 8*wordCount false ≤ x.length then
          some (.pair (bytes (x.take (8*wordCount false)))
            (bytes (x.drop (8*wordCount false))),m) else none) := rfl
  rw [step,ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem choose_path :
    Code.Path (loadVM H) Code.loadSetup (sliced role x) 3
      (selected role (pieces (if role then x.drop (8*wordCount false)
        else x.take (8*wordCount false)))) := by
  cases role <;> intro b <;> exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem use_file :
    Code.Path (loadVM H) Code.loadSetup
      (validated role (Parameters.file a) (ok (bytes (Parameters.file a)))) (6+3)
      (selected role (inputWords a role)) := by
  have choose := choose_path H role (Parameters.file a)
  rw [select_role] at choose
  refine (split_path H role (Parameters.file a) ?_).trans choose
  rw [Parameters.file_size,switching]
  decide

theorem constructed :
    Code.Total (loadVM H) Code.loadSetup (selected role (inputWords a role)) 6
      (complete (some (expected H a role))) := by
  intro b
  let e := selected role (inputWords a role)
  let m := e.before (loadVM H) Code.loadSetup b 0
  have step : (loadVM H).run Code.loadSetup (e.start b) 1 =
      Code.resume 39 38 (show Answer from do
        let (obj,s) ← build H role (inputWords a role)
        pure (.custom (.installed obj),m.write 34 (chunks s))) := rfl
  rw [show 6 = 1+5 by rfl,Machine.run_add,step,build_eq]
  exact ⟨_,_,rfl,rfl⟩

theorem load_file :
    load H role (Parameters.file a) = some (some (expected H a role)) := by
  have p := validate_path H role (Parameters.file a)
  rw [ite_eq_left ((file_iff (Parameters.file a)).mpr ⟨a,rfl⟩)] at p
  exact load_done H role (Parameters.file a) (ok (bytes (Parameters.file a))) (some (expected H a role)) p ((constructed H role a).after (use_file H role a) le_rfl)

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
