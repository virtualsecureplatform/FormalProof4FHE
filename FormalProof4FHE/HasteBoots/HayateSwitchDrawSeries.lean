module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawGroups

@[expose] public section
/-! Complete a field request from an arbitrary byte buffer. The
iterator interpretation uses a finite list for the pure filter and
passes it to successive calls of the captured element constructor. -/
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

namespace Sampling
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open HayateTape (Word)
open NativeAtomicIndexLaw (blocks)
open CanonicalByteMask (decode)
variable {m n : ℕ}


theorem prefix_exists (xs : List Goldilocks) (len : n ≤ xs.length) :
    ∃ v : Fin n → Goldilocks, List.ofFn v <+: xs := by
  let v := fun i : Fin n => xs[i.val]'(i.isLt.trans_le len)
  refine ⟨v,?_⟩
  rw [List.prefix_iff_eq_take,List.length_ofFn]
  apply List.ext_getElem
  · simp [Nat.min_eq_left len]
  intro i hi hi'
  rw [List.getElem_ofFn,List.getElem_take]

theorem expected_eq (v : Fin m → Word) (n : ℕ) :
    expected n (Stream.keep (List.ofFn v)) =
      ((HayateTape.collect m (n*6) v).map
        (CanonicalExtensionSampler.assemble HayateGoldSix.basis)).map List.ofFn := by
  cases eq : HayateTape.collect m (n*6) v with
  | none =>
    have short : ¬ n*6 ≤ (Stream.keep (List.ofFn v)).length := by
      intro h
      obtain ⟨xs,hxs⟩ := prefix_exists _ h
      exact absurd ((Stream.collected v xs).mpr hxs) (by simp [eq])
    rw [expected,ite_eq_right short]
    rfl
  | some xs =>
    obtain ⟨tail,ht⟩ := (Stream.collected v xs).mp eq
    rw [← ht,expected,ite_eq_left (by simp),groups_prefix]
    rfl

def series (n : ℕ) (r : Fin (m*8) → Byte) : Option (List K) := do
  let ws := List.ofFn (blocks m r)
  let ys ← scan ws.length ws
  many 0 n ys

theorem series_eq (n : ℕ) (r : Fin (m*8) → Byte) :
    series n r = (PublicCoin.fields n r).map List.ofFn := by
  obtain ⟨ys,eq,kept⟩ := scan_eq (List.ofFn (blocks m r))
  unfold series
  dsimp only
  erw [eq]
  change many 0 n ys = _
  rw [many_eq,kept]
  exact expected_eq (blocks m r) n

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
