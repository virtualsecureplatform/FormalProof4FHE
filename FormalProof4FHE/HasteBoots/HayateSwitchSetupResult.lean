module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupSplit

@[expose] public section
/-! Exact classification for every byte string, including a normal error return on every malformed setup. -/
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

attribute [local irreducible] Parameters.file Parameters.load

theorem load_eq :
    load H role x = some ((Parameters.load x).map fun b => expected H b role) := by
  cases h : Parameters.load x with
  | some b =>
    obtain rfl := (Parameters.load_iff x b).mp h
    exact load_file H role b
  | none =>
    refine invalid H role x ?_
    intro ok
    obtain ⟨b,hb⟩ := (file_iff x).mp ok
    rw [(Parameters.load_iff x b).mpr hb] at h
    contradiction

theorem load_iff (obj : Installed) :
    load H role x = some (some obj) ↔
      ∃ b : Setup, x = Parameters.file b ∧ expected H b role = obj := by
  rw [load_eq,Option.some.injEq,Option.map_eq_some_iff]
  simp only [Parameters.load_iff]

theorem error_iff : load H role x = some none ↔ ¬ valid x Parameters.total := by
  refine ⟨fun bad good => ?_,invalid H role x⟩
  obtain ⟨b,rfl⟩ := (file_iff x).mp good
  rw [load_file] at bad
  cases bad

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
