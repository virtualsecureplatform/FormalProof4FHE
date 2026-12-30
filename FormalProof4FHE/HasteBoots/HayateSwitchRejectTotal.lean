module
public import FormalProof4FHE.HasteBoots.HayateSwitchRejectLaw

@[expose] public section
/-! All finite requests terminate simultaneously almost surely, so
choosing an input or a count from the running transcript introduces no
additional failure probability. A total sampler uses zero only off this
probability-one event. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Sampling
open InputIndexedOracle (World law shake)
open MeasureTheory
open NativeFields (Goldilocks goldilocksModulus)
open HayateTape (Word)
open OracleComp
open scoped ENNReal
variable (x : Bytes)


theorem reaches (event : (Fin n → Goldilocks) → Prop) :
    MeasurableSet {w | ∃ v, outputs x w v ∧ event v} := by
  rw [union_eq]
  apply MeasurableSet.iUnion
  intro f
  exact (InputIndexedOracle.block_measurable x 0 (f*8))
    (Set.to_countable {r | ∃ v, HayateTape.read n r = some v ∧ event v}).measurableSet

theorem finishes (n : ℕ) : ∀ᵐ w ∂law, ∃ v : Fin n → Goldilocks, outputs x w v := by
  let event : (Fin n → Goldilocks) → Prop := fun _ => True
  have hs := reaches x event
  have he := uniform x event
  simp only [event,and_true] at hs he
  rw [ae_iff_prob_eq_one (measurableSet_setOfPred.mp hs),he,
    SampleableType.prEvent_uniformSample,filter_true,card_univ]
  exact ENNReal.div_self (by positivity) (by finiteness)

theorem simultaneous :
    ∀ᵐ w ∂law, ∀ (x : Bytes) (n : ℕ), ∃ v : Fin n → Goldilocks, outputs x w v :=
  ae_all_iff.mpr fun key => ae_all_iff.mpr fun n => finishes key n

def sample (n : ℕ) (w : World) : Fin n → Goldilocks :=
  if h : ∃ v : Fin n → Goldilocks, outputs x w v then h.choose else 0

theorem value {w : World} {v : Fin n → Goldilocks} (out : outputs x w v) :
    sample x n w = v := by
  have ok : ∃ v : Fin n → Goldilocks, outputs x w v := ⟨v,out⟩
  rw [sample,dite_eq_left ok]
  exact unique x ok.choose_spec out

theorem returns (n : ℕ) : ∀ᵐ w ∂law, outputs x w (sample x n w) := by
  filter_upwards [finishes x n] with w h
  obtain ⟨v,h⟩ := h
  rw [value x h]
  exact h

theorem measured (event : (Fin n → Goldilocks) → Prop) :
    law {w | event (sample x n w)} = Pr{let v ← $ᵗ (Fin n → Goldilocks)}[event v] := by
  rw [← uniform x event]
  apply measure_congr
  filter_upwards [returns x n] with w h
  exact ⟨fun ok => ⟨_,h,ok⟩,fun ⟨_,out,ok⟩ => (value x out).symm ▸ ok⟩

theorem measurable_pre (event : (Fin n → Goldilocks) → Prop) :
    MeasurableSet {w | event (sample x n w)} := by
  have eq : {w | event (sample x n w)} =
      {w | ∃ v, outputs x w v ∧ event v} ∪
      ({w | ∃ v : Fin n → Goldilocks, outputs x w v}ᶜ ∩ {w | event 0}) := by
    ext w
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_ofPred_eq]
    by_cases h : ∃ v : Fin n → Goldilocks, outputs x w v
    · obtain ⟨v,h⟩ := h
      refine ⟨fun ok => .inl ⟨_,h,value x h ▸ ok⟩,?_⟩
      rintro (⟨u,hu,ok⟩|⟨no,_⟩)
      · rwa [value x hu]
      exact (no ⟨_,h⟩).elim
    rw [sample,dite_eq_right h]
    exact ⟨fun ok => .inr ⟨h,ok⟩,fun
      | .inl ⟨_,hu,_⟩ => (h ⟨_,hu⟩).elim
      | .inr pair => pair.2⟩
  rw [eq]
  have done := reaches x (fun _ : Fin n → Goldilocks => True)
  simp only [and_true] at done
  exact (reaches x event).union (done.compl.inter (measurableSet_setOfPred.mpr measurable_const))

end Sampling

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
