module
public import FormalProof4FHE.HasteBoots.HayateSwitchRejectTotal
public import FormalProof4FHE.HasteBoots.HayateSwitchXofAll

@[expose] public section
/-! Integration over an independent sequential word stream realizes
the finite setup average. On the verifier's shared byte world, all
supported extension requests finish on one probability-one set. -/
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


open HayateGoldSix (K)
open Single.Xof (feed)

theorem average (f : (Fin n → Goldilocks) → ℝ) :
    (∫ w, f (sample x n w) ∂law) = HayateAverage.mean f := by
  let _ : MeasurableSpace (Fin n → Goldilocks) := ⊤
  let _ : MeasurableSingletonClass (Fin n → Goldilocks) := ⟨fun _ => trivial⟩
  have ms : Measurable (sample x n) := fun s _ => measurable_pre x (· ∈ s)
  have dist : law.map (sample x n) = ProbabilityTheory.uniformOn Set.univ := by
    ext s hs
    rw [Measure.map_apply ms hs]
    let event := fun v => v ∈ s
    have key := measured x event
    have eq : ((univ.filter event : Finset _) : Set (Fin n → Goldilocks)) = s := by
      ext v
      simp [event]
    change law {w | event (sample x n w)} = _
    rw [key,SampleableType.prEvent_uniformSample]
    conv_rhs => rw [← eq,← Finset.coe_univ,ProbabilityTheory.uniformOn_apply_finset,
      Finset.univ_inter,Finset.card_univ]
  rw [← integral_map_of_stronglyMeasurable ms (measurable_of_countable f).stronglyMeasurable,
    dist,HayateLaw.average]

def complete (w : World) :=
  ∀ (d : Digest) (n : ℕ), ∃ r : Fin n → Goldilocks,
    ∃ j, List.ofFn r <+: Stream.keep (Single.Xof.scanned w d j)

theorem all_complete : ∀ᵐ w ∂law, complete w := by
  filter_upwards [simultaneous] with w ok
  intro d n
  obtain ⟨r,j,h⟩ := ok (Registry.shakeInput d) n
  exact ⟨r,j,(decoded _ _ _ _).mp h⟩

theorem draw_total {w : World} (ok : complete w) (d : Digest)
    {U : Type} [Fintype U] [Nonempty U] (room : 32 * (n*6) + 320 ≤ 31 * responseWords)
    (e : (Fin n → K) ≃ U) :
    ∃ u, (feed w).get (fieldSampler room e).read d = some u := by
  obtain ⟨r,j,pre⟩ := ok d (n*6)
  rw [Single.Xof.feed_eq w 0]
  exact ⟨_,(Single.Xof.fields 0 w d room e _).mpr ⟨r,j,pre,rfl⟩⟩

end Sampling

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
