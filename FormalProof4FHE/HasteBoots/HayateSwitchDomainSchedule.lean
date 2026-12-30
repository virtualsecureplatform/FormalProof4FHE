module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainLevels

@[expose] public section
/-! Follow the default folding loop to a successful Parameters return. Only field six is read by the projected plan. -/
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

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok)
variable (table : Lookup) (verify : Checked) (i : Fin 6)


def result (v : V) : Option Goldilocks := do
  let .data 0 get := v | none
  let .custom (.base u) := (get 0).field 6 | none
  some u

def delivered (v : V) (_ : Unit) := result v = some (liveRoots i)

theorem full_path :
    Code.Path (scheduleVM table verify) Code.whirFirst (levels i 0)
      (28 * fullRounds i) (levels i (fullRounds i)) := by
  have none (j : Fin 6) :
      Code.Path (scheduleVM table verify) Code.whirFirst (levels j 0) 0 (levels j 0) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  fin_cases i
  · exact first_full table verify 0 (by decide +kernel)
  · exact none 1
  · exact (first_full table verify 2 (by decide +kernel)).trans (second_full table verify)
  · exact first_full table verify 3 (by decide +kernel)
  · exact first_full table verify 4 (by decide +kernel)
  · exact none 5

theorem schedule :
    Code.Total (scheduleVM table verify) Code.whirFirst (computed i) 97 (delivered i) := by
  have path := ((init_levels table verify i).trans (full_path table verify i)).trans
    (last_round table verify i)
  refine Code.Total.after (k := 1) ?_ path (by fin_cases i <;> decide +kernel)
  intro b
  exact ⟨_,_,rfl,rfl⟩

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
