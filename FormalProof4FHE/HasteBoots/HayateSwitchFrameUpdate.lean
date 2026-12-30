module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameOffer

@[expose] public section
/-! Mutable residual calls. Recover the points from the nested
vector, use the stage code and the batched indices and coefficients,
and check both dimension equations before shrinking to the next plan. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


def matrix (x : Slot a) (t m : ℕ) (i : Fin t) : Fin m → K :=
  Rust.takeN m 0 ((collect elements x)[i.val]?.getD [])

theorem matrix_eq (z : (P a j).Points) :
    matrix (points z).cell (P a j).t (P a j).m = z := by
  funext i
  simp only [matrix,points,collect_ofList,List.getElem?_map,List.getElem?_ofFn,
    i.isLt,↓reduceDIte,Option.map_some,Option.getD_some,Function.comp_apply,
    elements_coords,take_ofFn]

def addAt (a : Setup) (j : Fin 6) (r : Residual Goldilocks (P a j))
    (b : Slot a) (ids : (P a j).Draws) (β : (P a j).Coeff ids) :=
  let z := matrix (b.field 1) (P a j).t (P a j).m
  let enc := encoding (E := K) liveRoots a j
  r.add (β none) (List.ofFn fun i => equalityTerm (z i) (β (some (.inl i)))) (enc.columns ids β)

def add (r b code β : Slot a) : Option (Slot a) :=
  match r,β with
  | .custom (.residual l u),.custom (.coeff j ids bs) =>
    if h : l = j then
      if code = (stageAt a j).cell.field 0 ∧ b.field 2 = .custom (.index j ids) then
        some (.custom (.residual j (addAt a j (h ▸ u) b ids bs)))
      else none
    else none
  | _,_ => none

theorem add_eq (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws)
    (β : (P a j).Coeff ids) :
    add (.custom (.residual j v.residual)) (bundle v y ids).cell ((stageAt a j).cell.field 0)
      (.custom (.coeff j ids β)) =
    some (.custom (.residual j
      ((encoding liveRoots a j).update v.residual (v.sparse y) ids β))) := by
  simp only [add,↓reduceDIte,bundle,Bundle.cell,Cell.field,and_self,↓reduceIte,addAt,matrix_eq]
  rfl

def nextStage (j : Fin 6) : Fin 6 := ⟨(j.val+1)%6,by omega⟩

def foldAt (a : Setup) (j k : Fin 6) (r : Residual Goldilocks (P a j))
    (n : ℕ) (g : Slot a) : Option (Slot a) :=
  if size : (P a j).k = 2^(P a k).d * (P a k).k then
    if len : (P a j).m = (P a k).m + (P a k).d then
      if n = (P a k).k then
        some (.custom (.residual k
          (r.shrink size len (Rust.takeN (P a k).d 0 (elements g)))))
      else none
    else none
  else none

def fold (r : Slot a) (n : ℕ) (g : Slot a) :=
  match r with
  | .custom (.residual j u) => foldAt a j (nextStage j) u n g
  | _ => none

theorem fold_eq (next : nextStage j = k)
    (size : (P a j).k = 2^(P a k).d * (P a k).k)
    (len : (P a j).m = (P a k).m + (P a k).d)
    (r : Residual Goldilocks (P a j)) (γ : Fin (P a k).d → K) :
    fold (.custom (.residual j r)) (P a k).k (coords (a := a) γ).cell =
      some (.custom (.residual k (r.shrink size len γ))) := by
  rw [fold,next,foldAt,dite_eq_left size,dite_eq_left len,ite_eq_left rfl,elements_coords,take_ofFn]

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
