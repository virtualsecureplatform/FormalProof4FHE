module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryOuter

@[expose] public section
/-! The nested loops of the extracted helper implement the
prefix sums of the physical groups. A successful sparse check
already supplies each chunk length used by Opening::values. -/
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

variable (c : Vectors.Claim w) (u : Vectors.Authentication) (ids : (P a j).Draws)
    (mix : Scales (w.val+1) K)


theorem group_row (g : Fin c.layout.groups)
    (ok : Vectors.valid (i := j) c u ids) :
    (code a).leads ⟨16,selectedPair (j := j) c u ids mix g,()⟩
      (combineAt (outer (j := j) c u ids mix (g.val+1)) (Wire.positions ids).length
        (total c u mix g.val) (term c u mix g)) := by
  let v := values (a := a) (Vectors.base c u g) (c.layout.width g)
    (gathered c.layout mix g) (Wire.positions ids).length
  let s : Site (Atom a) Unit :=
    ⟨27,(37,v)::(31,.iter (Wire.positions ids).length (fun j => .subptr 5 [j]) 0)::
      (5,vec (Wire.positions ids).length (total c u mix g.val))::
      (outer (j := j) c u ids mix (g.val+1)).locals,()⟩
  have move : (code a).leads ⟨16,selectedPair (j := j) c u ids mix g,()⟩ s :=
    Code.path 8 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have len : (Vectors.base c u g).symbols.length =
      c.layout.width g * (Wire.positions ids).length := by
    simp only [Vectors.base,Vectors.Opening.sparse,List.length_map]
    exact ok g
  have value : v = .present (vec (Wire.positions ids).length (term c u mix g)) := by
    dsimp only [v,values]
    rw [ite_eq_left len,score_eq]
  dsimp only [s] at move
  rw [value] at move
  exact move

theorem one (g : Fin c.layout.groups) (ok : Vectors.valid (i := j) c u ids) :
    (code a).leads (stageAt (j := j) c u ids mix g.val)
      (stageAt (j := j) c u ids mix (g.val+1)) := by
  have step := (pick (j := j) c u ids mix g).trans (group_row (j := j) c u ids mix g ok)
  refine step.trans ?_
  rw [stageAt,add mix g]
  exact added _ _ _ _

theorem through (ok : Vectors.valid (i := j) c u ids) (i : ℕ) (lt : i ≤ c.layout.groups) :
    (code a).leads (stageAt (j := j) c u ids mix 0) (stageAt (j := j) c u ids mix i) := by
  induction i with
  | zero => exact Code.path 0 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  | succ i ih => exact (ih (by omega)).trans (one (j := j) c u ids mix ⟨i,lt⟩ ok)

end Accumulate

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
