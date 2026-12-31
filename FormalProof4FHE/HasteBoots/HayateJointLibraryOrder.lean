module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryColumn

@[expose] public section
/-! The unrolled sum visits each sorted, distinct column
exactly once. Relate the output indices of the Rust accumulator
to the logical columns of the joint verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

namespace Accumulate
open WhirMultiProof (baseValue)
open Model (elem)
variable {m : ℕ}

theorem vec_eq (x : ℕ → K) (xs : List K) (len : xs.length = n)
    (eq : ∀ k : Fin n, xs[k.val]? = some (x k)) :
    vec (a := a) n x = (Model.vector xs).cell := by
  simp only [vec,Model.vector,ofList,Slice.cell,len]
  congr 1
  funext k
  by_cases hk : k < n
  · simp only [slot,ite_eq_left hk,eq ⟨k,hk⟩,Option.map_some,Option.getD_some]
  simp [slot,hk,List.getElem?_eq_none (by omega : xs.length ≤ k)]

theorem ordered (mix : Scales (w.val+1) K) (ids : (P a j).Draws) :
    vec (a := a) (Wire.positions ids).length (total c u mix c.layout.groups) =
      (Model.vector (Model.requested (p := P a j) ids
        (Vectors.combined (i := j) c u ids mix))).cell := by
  erw [Vectors.combine_eq (i := j) (ids := ids) (c := c) (u := u) mix]
  refine vec_eq _ _ ?_ ?_
  · erw [Model.requested,position_order,List.length_map,List.length_map]
  intro i
  let ix := (picks ids).sort (· ≤ ·)
  have here : i.val < ix.length := by
    simpa only [position_order,List.length_map] using i.isLt
  have col : (Wire.positions ids).get i = (ix[i.val]).val := by
    have eq := congrArg (fun xs => xs[i.val]?) (position_order ids)
    change (Wire.positions ids)[i.val]? = (ix.map Fin.val)[i.val]? at eq
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_map,List.getElem?_eq_getElem here,
      Option.map_some,Option.some.injEq] at eq
    exact eq
  erw [Model.requested,List.getElem?_map,List.getElem?_eq_getElem here,Option.map_some]
  have pos := Vectors.at_position i
  erw [col] at pos
  erw [← all (a := a) (j := j) mix ids (ix[i.val]),pos]

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
