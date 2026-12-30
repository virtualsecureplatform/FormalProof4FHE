module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateComplete

@[expose] public section
/-! Every finite normal return consumes an exact prefix, flushes the output and writes precisely the requested number of canonical words. -/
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


def Exact (v : V) (s : IOState) :=
  v = ok .absent ∧ ∃ k, (accepted t k).length = n ∧
    s = ⟨later t k,x ++ (accepted t k).flatMap limb,true⟩

theorem later_add (k j : ℕ) : later t (k+j) = later (later t k) j := by
  funext i
  simp only [later,Nat.add_assoc]

theorem pass_back (v : V) (s : IOState)
    (h : Exact (later t (request n)) (x ++ (accepted t (request n)).flatMap limb)
      (n+1-(accepted t (request n)).length) v s) : Exact t x (n+1) v s := by
  obtain ⟨hv,k,len,h⟩ := h
  refine ⟨hv,request n+k,?_,?_⟩
  · rw [accepted_add,List.length_append,len]
    exact Nat.add_sub_of_le ((accepted_le t _).trans (request_bound _))
  · rw [later_add,accepted_add,List.flatMap_append,← List.append_assoc]
    exact h

theorem sound (fit : n ≤ 2^64) (b : Bank Data) (fuel : ℕ) (v : V) (s : IOState)
    (h : sampleVM.run Code.sampleSetup ((work cap t x n).start b) fuel = .returned v s) :
    Exact t x n v s := by
  induction fuel using Nat.strong_induction_on generalizing t x n b with
  | ind fuel ih =>
    cases n with
    | zero =>
      have r : sampleVM.reaches Code.sampleSetup ((work cap t x 0).start b) v s := ⟨fuel,h⟩
      rw [Machine.advance _ 5,terminate,Machine.returned_iff] at r
      refine ⟨r.1.symm,0,rfl,?_⟩
      rw [← r.2]
      have same : later t 0 = t := by funext i; simp [later]
      rw [same,show accepted t 0 = [] from rfl,List.flatMap_nil,List.append_nil]
    | succ n =>
      obtain ⟨k,pos,path⟩ := pass cap t x n fit
      obtain ⟨b',step⟩ := Code.Entry.restart (path b)
      have le : k ≤ fuel := by
        by_contra! early
        obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le early.le
        rw [eq,Machine.run_add,h,Machine.returned] at step
        cases step
      obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le le
      rw [eq,Machine.run_add,step] at h
      exact pass_back t x n v s (ih d (by omega) _ _ _ (by omega) b' h)

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
