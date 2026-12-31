module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecGap

@[expose] public section
/-! Complete a measured digest database to one byte oracle. The
completion preserves every later byte and the entire stream of every
unrecorded non-challenge input. -/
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
variable (w : World) (f : Coins) (d : Memory (Other L))


def overwrite (t : Table L) : World := Function.extend coord (Function.uncurry t) w

theorem overwrite_table (t : Table L) : table L (overwrite w t) = t := by
  funext x j
  exact distinct.extend_apply (Function.uncurry t) w (x,j)

theorem off_table (t : Table L) (x : Coordinate) (off : ¬ ∃ u : Address L × Fin (responseWords*8),
    coord u = x) : overwrite w t x = w x :=
  Function.extend_apply' _ _ _ off

theorem outside_table (t : Table L) (x : Bytes) (j : ℕ) (le : responseWords*8 ≤ j) :
    shake (overwrite w t) x j = shake w x j := by
  apply off_table
  rintro ⟨⟨k,v⟩,eq⟩
  exact (ne_of_lt (lt_of_lt_of_le v.isLt le)) (Prod.mk.inj (Sum.inl.inj eq)).2

theorem overwrite_extra (t : Table L) : extra (overwrite w t) = extra w := by
  unfold extra
  apply congrArg Packed.extra
  funext v j k
  exact outside_table w t _ _ (by omega)

def completeTable : Table L
  | .inl v => f v
  | .inr x =>
    let old := divide (table L w (.inr x))
    divide.symm ((d x).getD old.1,old.2)

def realize := overwrite w (completeTable w f d)

theorem realize_table : table L (realize w f d) = completeTable w f d :=
  overwrite_table w _

theorem realize_feed : feed (realize w f d) = Rust.recordedFeed (extra w) f := by
  rw [feed_eq _ L,coins,realize_table,realize,overwrite_extra]
  rfl

theorem realize_digest (x : Other L) {h : Digest} (recorded : d x = some h) :
    hash (realize w f d) (enc L x) = h := by
  rw [hash,← digest (realize w f d) x,digest_at,realize_table,completeTable]
  simp only [recorded,Option.getD_some,divide.apply_symm_apply]

theorem realize_unseen (x : Other L) (unseen : d x = none) (j : ℕ) :
    shake (realize w f d) (enc L x) j = shake w (enc L x) j := by
  by_cases lt : j < responseWords*8
  · change table L (realize w f d) (.inr x) ⟨j,lt⟩ = table L w (.inr x) ⟨j,lt⟩
    rw [realize_table,completeTable]
    simp [unseen]
  exact outside_table w _ _ _ (Nat.le_of_not_gt lt)

theorem realize_later (x : Other L) (j : ℕ) (le : 64 ≤ j) :
    shake (realize w f d) (enc L x) j = shake w (enc L x) j := by
  by_cases lt : j < responseWords*8
  · let i : Fin digestSuffix := ⟨j-64,by unfold digestSuffix; omega⟩
    have pos : ⟨j,lt⟩ = Fin.natAdd 64 i := Fin.ext (by simp [i, Nat.add_sub_of_le le])
    change table L (realize w f d) (.inr x) ⟨j,lt⟩ = table L w (.inr x) ⟨j,lt⟩
    rw [pos,realize_table]
    change (divide (completeTable w f d (.inr x))).2 i = (divide (table L w (.inr x))).2 i
    rw [completeTable,divide.apply_symm_apply]
  exact outside_table w _ _ _ (Nat.le_of_not_gt lt)

theorem realize_unaddressed (x : Bytes) (off : ∀ y, input L y ≠ x) (j : ℕ) :
    shake (realize w f d) x j = shake w x j := by
  apply off_table
  rintro ⟨⟨y,k⟩,eq⟩
  exact off y (Prod.mk.inj (Sum.inl.inj eq)).1

def consistent (u : World) :=
  feed u = Rust.recordedFeed (extra w) f ∧
    ∀ x h, d x = some h → hash u (enc L x) = h

theorem realize_consistent : consistent w f d (realize w f d) :=
  ⟨realize_feed w f d,fun x _ h => realize_digest w f d x h⟩


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
