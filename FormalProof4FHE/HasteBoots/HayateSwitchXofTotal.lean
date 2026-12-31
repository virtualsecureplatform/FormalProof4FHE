module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecReplay
public import FormalProof4FHE.HasteBoots.HayateSwitchVecTotal

@[expose] public section
/-! Changing any finite oracle prefix preserves simultaneous
termination. In particular, the measured experiment can choose every
initial challenge block and the continuation still terminates. -/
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

namespace Xof
open InputIndexedOracle (World Coordinate law shake)
open HayateSplice (splice)
open MeasureTheory
open HayateWave (mass cut)
open HayateTape (Word)
variable {L k : ℕ}
variable {w u : World} {b : ℕ}


theorem complete_after (ok : Sampling.complete w)
    (same : ∀ x j, 8*b ≤ j → shake u x j = shake w x j) : Sampling.complete u := by
  intro d n
  obtain ⟨v,j,h⟩ := ok d (b+n)
  have long : b+n ≤ (Stream.keep (scanned w d (b+j))).length := by
    have pre : Stream.keep (scanned w d j) <+: Stream.keep (scanned w d (b+j)) :=
      Sampling.more (Registry.shakeInput d) (Nat.le_add_left _ _) w
    simpa only [List.length_ofFn] using (h.trans pre).length_le
  have tail : (List.range j).map (word u d ∘ (b+·)) =
      (List.range j).map (word w d ∘ (b+·)) := by
    refine List.map_congr_left fun i _ => ?_
    funext k
    exact same _ (8*(b+i)+k.val) (by omega)
  have enough : n ≤ (Stream.keep (scanned u d (b+j))).length := by
    have cap := List.length_filterMap_le (f := Stream.candidate) (l := scanned w d b)
    rw [scanned,List.length_map,List.length_range] at cap
    simp only [scanned,List.range_add,List.map_append,List.map_map,Stream.keep,
      List.filterMap_append,List.length_append,tail] at long ⊢
    omega
  let xs := Stream.keep (scanned u d (b+j))
  refine ⟨Rust.takeN n 0 (xs.take n),b+j,?_⟩
  rw [Rust.takeN_order _ (by rw [List.length_take]; exact min_eq_left enough)]
  exact List.take_prefix _ _

theorem real_complete (ok : Sampling.complete w) (f : Coins) (d : Memory (Other L)) :
    Sampling.complete (realize w f d) :=
  complete_after (b := responseWords) ok (fun _ _ le => outside_table w _ _ _ le)

theorem measured_total :
    ∀ᵐ w ∂law, ∀ (L : ℕ) (f : Coins) (d : Memory (Other L)) b req,
      Supply.decided (Rust.execute (realize w f d) b req) := by
  filter_upwards [Sampling.all_complete] with w ok
  exact fun _ f d => Rust.total (real_complete ok f d)


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
