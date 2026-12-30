module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawElement

@[expose] public section
/-! The nested callbacks consume the same prefix as the flat
coefficient sampler. This includes calls with no requested elements
and streams that end inside any coordinate group. -/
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


def groups (n : ℕ) (xs : List Goldilocks) : List K :=
  List.ofFn fun i : Fin n => HayateGoldSix.basis.equivFun.symm fun j =>
    xs[6*i.val+j.val]?.getD 0

def expected (n : ℕ) (xs : List Goldilocks) : Option (List K) :=
  if n*6 ≤ xs.length then some (groups n xs) else none

theorem groups_cons (a b c d e f : Goldilocks) (xs : List Goldilocks) :
    groups (n+1) (a::b::c::d::e::f::xs) =
      HayateGoldSix.basis.equivFun.symm ![a,b,c,d,e,f] :: groups n xs := by
  rw [groups,groups,List.ofFn_succ]
  congr 1
  · apply congrArg _
    funext j
    fin_cases j <;> rfl
  · apply congrArg _
    funext i
    apply congrArg _
    funext j
    rw [Fin.val_succ,show 6*(i.val+1)+j.val = (6*i.val+j.val)+6 by omega]
    rfl

theorem many_eq (i n : ℕ) (xs : List ℕ) : many i n xs = expected n (castList xs) := by
  induction n generalizing i xs with
  | zero => simp [many,expected,groups]
  | succ n ih =>
    rw [many,element_eq]
    match xs with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] =>
      simp only [expected,castList,List.map_cons,List.map_nil,List.length_cons,List.length_nil]
      rw [ite_eq_right (by omega)]
      rfl
    | a::b::c::d::e::f::ys =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih,expected,castList,List.map_cons,
        List.length_cons,List.length_map,groups_cons]
      simp only [show ((n+1)*6 ≤ ys.length+1+1+1+1+1+1) ↔ n*6 ≤ ys.length by omega]
      split <;> rfl

theorem groups_prefix (v : Fin (n*6) → Goldilocks) (ys : List Goldilocks) :
    groups n (List.ofFn v ++ ys) =
      List.ofFn (CanonicalExtensionSampler.assemble HayateGoldSix.basis v) := by
  unfold groups CanonicalExtensionSampler.assemble
  apply congrArg _
  funext i
  apply congrArg _
  funext j
  have len : 6*i.val+j.val < n*6 := by omega
  rw [List.getElem?_append_left (by simpa),List.getElem?_ofFn,dite_eq_left len]
  apply congrArg v
  exact Fin.ext (by simp [finProdFinEquiv,Nat.add_comm])

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
