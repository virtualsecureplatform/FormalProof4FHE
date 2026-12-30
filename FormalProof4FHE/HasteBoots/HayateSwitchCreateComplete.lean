module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateScan

@[expose] public section
/-! A finite prefix with enough accepted words forces a normal, flushed return even when some entire batches are rejected. -/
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
variable (cap : V) (t : Supply) (x : Bytes) (n : ℕ)


def Ends (e : Entry) (buf : Bytes) :=
  ∀ b, ∃ u, sampleVM.reaches Code.sampleSetup (e.start b) (ok .absent) ⟨u,buf,true⟩

theorem after_path {e e' : Entry} {k : ℕ} {buf : Bytes}
    (path : Code.Path sampleVM Code.sampleSetup e k e') (h : Ends e' buf) :
    Ends e buf := by
  intro b
  obtain ⟨b',r⟩ := Code.Entry.restart (path b)
  obtain ⟨u,p⟩ := h b'
  refine ⟨u,?_⟩
  rwa [Machine.advance _ k,r]

theorem remainder {as bs cs : List Goldilocks} (le : as.length ≤ cs.length)
    (pre : cs <+: as ++ bs) : ∃ ys, cs = as ++ ys ∧ ys <+: bs := by
  obtain ⟨ys,h⟩ := List.prefix_of_prefix_length_le (List.prefix_append as bs) pre le
  refine ⟨ys,h.symm,?_⟩
  obtain ⟨zs,eq⟩ := pre
  rw [← h,List.append_assoc] at eq
  exact ⟨zs,List.append_cancel_left eq⟩

theorem completes (f : ℕ) (ys : List Goldilocks)
    (pre : ys <+: accepted t f) (len : ys.length = n) (fit : n ≤ 2^64) :
    Ends (work cap t x n) (x ++ ys.flatMap limb) := by
  induction f using Nat.strong_induction_on generalizing t x n ys with
  | ind f ih =>
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff.mp len,List.flatMap_nil,List.append_nil]
      exact fun b => ⟨t,5,terminate cap t x b⟩
    | succ n =>
      have le : request n ≤ f :=
        (request_bound _).trans (len ▸ pre.length_le.trans (accepted_le t f))
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [accepted_add] at pre
      have bound : (accepted t (request n)).length ≤ ys.length := by
        rw [len]
        exact (accepted_le _ _).trans (request_bound _)
      obtain ⟨zs,rfl,rem⟩ := remainder bound pre
      rw [List.length_append] at len
      rw [List.flatMap_append,← List.append_assoc]
      obtain ⟨_,_,path⟩ := pass cap t x n fit
      refine after_path path (ih j ?_ _ _ _ zs rem (by omega) (by omega))
      have pos := request_pos n
      omega

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
