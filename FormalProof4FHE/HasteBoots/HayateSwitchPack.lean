module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteOracle

@[expose] public section
/-! Only valid Goldilocks words are retained. Pad a short list
with the all-ones word, which is rejected. Insufficient input therefore
cannot create a spurious field sample, even for a nonterminating stream. -/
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


def rejected : Word := fun _ => 255

theorem rejects : candidate rejected = none := by decide +kernel

def pad (xs : List Word) (n : ℕ) : Fin n → Word := fun i => xs[i.val]?.getD rejected

def valid (xs : List Word) := xs.filter fun w => (candidate w).isSome

theorem pad_cons (x : Word) (xs : List Word) (n : ℕ) :
    List.ofFn (pad (x::xs) (n+1)) = x :: List.ofFn (pad xs n) := by
  rw [List.ofFn_succ]
  rfl

theorem pad_nil (n : ℕ) : keep (List.ofFn (pad [] n)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,Stream.cons_none (w := pad [] (n+1) 0) (by simpa [pad] using rejects)]
    exact ih

theorem pad_kept (xs : List Word) (n : ℕ) :
    keep (List.ofFn (pad (valid xs) n)) = (keep xs).take n := by
  induction xs generalizing n with
  | nil => simpa [valid,keep] using pad_nil n
  | cons w ws ih =>
    cases h : candidate w with
    | none =>
      rw [Stream.cons_none h,show valid (w::ws) = valid ws by simp [valid,h]]
      exact ih _
    | some x =>
      rw [Stream.cons_some h,show valid (w::ws) = w::valid ws by simp [valid,h]]
      cases n with
      | zero => rfl
      | succ n =>
        rw [pad_cons,Stream.cons_some h,ih]; rfl

def cap (xs : List Word) := (valid xs).take responseWords

def pack (xs : List Word) : Response := (NativeAtomicIndexLaw.blocks responseWords).symm (pad (cap xs) responseWords)

theorem padded (xs : List Word) : pad (cap xs) responseWords = pad (valid xs) responseWords := by
  funext i
  unfold pad cap
  rw [List.getElem?_take_of_lt i.isLt]

theorem kept (xs : List Word) :
    keep (List.ofFn (α := Word) (NativeAtomicIndexLaw.blocks responseWords (pack xs))) = (keep xs).take responseWords := by
  have h : NativeAtomicIndexLaw.blocks responseWords (pack xs) = (pad (cap xs) responseWords : Fin responseWords → Word) :=
    (NativeAtomicIndexLaw.blocks _).apply_symm_apply _
  rw [h,padded,pad_kept]

theorem enough {v : Fin n → NativeFields.Goldilocks} (le : n ≤ responseWords) (xs : List Word) :
    HayateTape.read n (pack xs) = some v ↔ List.ofFn v <+: keep xs := by
  rw [HayateTape.read,collected (m := responseWords) (NativeAtomicIndexLaw.blocks responseWords (pack xs)) v,kept,List.prefix_take_iff,List.length_ofFn,and_iff_left le]

end Packed

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
