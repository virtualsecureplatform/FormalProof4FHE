module
public import FormalProof4FHE.HasteBoots.HayateSwitchPack

@[expose] public section
/-! For any infinite XOF stream the sequence of the first 8192
retained words stabilizes. No almost-sure termination assumption is needed
for the equality with a finite successful rejection-sampling run. -/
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

abbrev Tail := ℕ → Word

def words (v : Response) (y : Tail) (j : ℕ) :=
  List.ofFn (α := Word) (NativeAtomicIndexLaw.blocks responseWords v) ++ (List.range j).map y

variable (v : Response) (y : Tail)

theorem growing {j k : ℕ} (le : j ≤ k) : words v y j <+: words v y k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold words
  rw [List.range_add,List.map_append,← List.append_assoc]
  exact List.prefix_append _ _

theorem stable :
    ∃ j, ∀ k, j ≤ k → pack (words v y k) = pack (words v y j) := by
  let size := fun i => (cap (words v y i)).length
  have bound (i) : size i ≤ responseWords := by simp [size,cap]
  let has := fun n => ∃ j, size j = n
  obtain ⟨j,hj⟩ := Nat.findGreatest_spec (P := has) (bound 0) ⟨0,rfl⟩
  refine ⟨j,fun k le => ?_⟩
  have small : size k ≤ size j := by
    rw [hj]
    exact Nat.le_findGreatest (P := has) (bound k) ⟨k,rfl⟩
  have pre : cap (words v y j) <+: cap (words v y k) :=
    (List.IsPrefix.filter _ (growing v y le)).take responseWords
  rw [pack,pack,pre.eq_of_length_le small]

def limit := pack (words v y (stable v y).choose)

theorem fixed : ∃ j, ∀ k, j ≤ k → pack (words v y k) = limit v y :=
  ⟨_,(stable v y).choose_spec⟩

theorem accurate (le : n ≤ responseWords) (r : Fin n → NativeFields.Goldilocks) :
    HayateTape.read n (limit v y) = some r ↔
      ∃ j, List.ofFn r <+: keep (words v y j) := by
  obtain ⟨m,hm⟩ := fixed v y
  constructor
  · intro h
    exact ⟨m,(enough le _).mp ((congrArg (HayateTape.read n) (hm m le_rfl)).trans h)⟩
  rintro ⟨j,h⟩
  rw [← hm (max m j) (le_max_left _ _),enough le]
  exact h.trans (List.IsPrefix.filterMap _ (growing v y (le_max_right _ _)))

def extra (s : Digest → Tail) : Extra := fun d x => limit x (s d)

def stream (s : Digest → Tail) (f : Coins) : Feed := ⟨f,continuation (extra s) f⟩

theorem exact (s : Digest → Tail) (f : Coins) (d : Digest) (le : n ≤ responseWords)
    (r : Fin n → NativeFields.Goldilocks) :
    (stream s f).get (HayateTape.read n) d = some r ↔
      ∃ j, List.ofFn r <+: keep (words (f d) (s d) j) := by
  rw [← accurate _ _ le]
  change (HayateTape.read n (f d)).or (HayateTape.read n (limit (f d) (s d))) = _ ↔ _
  cases e : HayateTape.read n (f d) with
  | none => rfl
  | some u =>
    have pre := (collected (m := responseWords) (NativeAtomicIndexLaw.blocks responseWords (f d)) u).mp e
    have full : HayateTape.read n (limit (f d) (s d)) = some u := by
      rw [accurate _ _ le]
      exact ⟨0,by simpa [words] using pre⟩
    rw [full]; rfl


end Packed

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
