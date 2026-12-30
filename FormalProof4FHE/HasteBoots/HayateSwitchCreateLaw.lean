module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateResult

@[expose] public section
/-! The execution event of the extracted generator is measurable and gives exactly the uniform setup expectation under the independent ideal byte stream. -/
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

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)
open InputIndexedOracle (World law)
open MeasureTheory
open HayateAverage (mean)
variable (pay : Setup → ℝ)

attribute [local irreducible] Parameters.file Parameters.total

theorem file_injective : Function.Injective Parameters.file := by
  intro a b h
  have left := (Parameters.load_iff _ a).mpr rfl
  rw [h,(Parameters.load_iff _ b).mpr rfl] at left
  exact (Option.some.inj left).symm

theorem issued_measurable (x : Bytes) : MeasurableSet {w | Issued x w} := by
  simp only [issued_iff]
  exact Wire.Replay.Sampling.reaches [] (fun v : Parameters.Words => x = array limb v)

theorem unique (w : World) (a : Setup) (ok : Issued (Parameters.file a) w) :
    a = Parameters.generate w := file_injective (issued_file _ _ ok)

/-- Weight the payoff by the actual file-creation event. For a fixed
stream, at most one summand can contribute. Divergence contributes zero. -/
def trial (w : World) := ∑ a, if Issued (Parameters.file a) w then pay a else 0

theorem trial_eq : ∀ᵐ w ∂law, trial pay w = pay (Parameters.generate w) := by
  filter_upwards [issued_ae] with w eq
  simp only [trial,eq,file_injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def average := ∫ w, trial pay w ∂law

theorem average_eq :
    average pay = ∫ w, pay (Parameters.generate w) ∂law :=
  integral_congr_ae (trial_eq pay)

theorem uniform : average pay = mean pay :=
  (average_eq pay).trans (Parameters.uniform pay)

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
