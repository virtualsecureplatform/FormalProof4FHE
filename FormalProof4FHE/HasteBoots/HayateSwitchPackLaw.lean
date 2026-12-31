module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackLimit
public import FormalProof4FHE.HasteBoots.HayateExtra

@[expose] public section
/-! The full retained response is measurable as the eventual value
of finite reads. The test for the extension sampler is precisely existence
of a finite prefix of accepted base coefficients, in the sextic basis. -/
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

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

namespace Packed
open HayateTape (Word collect)
open Replay.Stream (candidate keep collected)

open MeasureTheory
open HayateGoldSix

theorem measurable_part (v : Response) (k : ℕ) :
    Measurable (fun y : Tail => pack (words v y k)) := by
  let piece (y : Tail) := fun i : Fin k => y i.val
  let extend (t : Fin k → Word) := fun j => if h : j < k then t ⟨j,h⟩ else rejected
  have eq : (fun y => pack (words v y k)) =
      (fun t => pack (words v (extend t) k)) ∘ piece := by
    funext y
    have same : (List.range k).map y = (List.range k).map (extend (piece y)) := by
      refine List.map_congr_left fun j mem => ?_
      simp only [extend,piece,dite_eq_left (List.mem_range.mp mem)]
    simp only [Function.comp_apply,words,same]
  rw [eq]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem measurable_limit (v : Response) : Measurable (limit v) := by
  intro s ms
  have eq : limit v ⁻¹' s =
      ⋃ j : ℕ, ⋂ k : ℕ, ⋂ (_ : j ≤ k), (fun y => pack (words v y k)) ⁻¹' s := by
    ext y
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_iInter]
    obtain ⟨m,stable⟩ := fixed v y
    constructor
    · exact fun h => ⟨m,fun k le => by rw [stable k le]; exact h⟩
    rintro ⟨j,h⟩
    rw [← stable (max m j) (le_max_left _ _)]
    exact h _ (le_max_right _ _)
  rw [eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => ms.preimage (measurable_part v k)

theorem measurable_extra : Measurable extra :=
  Measurable.of_eval fun d => Measurable.of_eval fun v =>
    (measurable_limit v).comp (measurable_pi_apply d)

theorem fields {U : Type} [Fintype U] [Nonempty U] (s : Digest → Tail)
    (f : Coins) (d : Digest) (room : 32 * (n*6) + 320 ≤ 31 * responseWords)
    (e : (Fin n → K) ≃ U) (u : U) :
    (stream s f).get (fieldSampler room e).read d = some u ↔
      ∃ (r : Fin (n*6) → NativeFields.Goldilocks) (j : ℕ),
        List.ofFn r <+: keep (words (f d) (s d) j) ∧
        e (CanonicalExtensionSampler.assemble basis r) = u := by
  have mapped :
      (stream s f).get (fieldSampler room e).read d =
        ((stream s f).get (HayateTape.read (n*6)) d).map
          (fun r => e (CanonicalExtensionSampler.assemble basis r)) := by
    simp only [Feed.get,fieldSampler,Sampler.of_law,PublicCoin.fields]
    cases HayateTape.read (n*6) ((stream s f).first d) <;>
      cases HayateTape.read (n*6) ((stream s f).more d) <;> rfl
  rw [mapped,Option.map_eq_some_iff]
  constructor
  · rintro ⟨r,h,eq⟩
    obtain ⟨j,pre⟩ := (exact s f d (by omega : n*6 ≤ responseWords) r).mp h
    exact ⟨r,j,pre,eq⟩
  rintro ⟨r,j,pre,eq⟩
  exact ⟨r,(exact s f d (by omega) r).mpr ⟨j,pre⟩,eq⟩


end Packed

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
