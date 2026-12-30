module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameShape
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameReturn

@[expose] public section
/-! Shared list layouts for the projected verifier. The vector
grown by successive push operations has the same size and backing
function as a freshly loaded vector, including unused offsets. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
open HayateDesign
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
variable {H : Type}


variable {Y Z : Type}

theorem ofList_get (put : Y → Cell X) (xs : List Y) {i : Nat} {y : Y}
    (h : xs[i]? = some y) : (ofList put xs).get i = put y := by
  simp only [ofList,h,Option.map_some,Option.getD_some]

theorem ofList_map (f : Y → Z) (put : Z → Cell X) (xs : List Y) :
    ofList put (xs.map f) = ofList (put ∘ f) xs := by
  simp only [ofList,List.length_map,List.getElem?_map,Option.map_map]

theorem ofList_snoc (put : Y → Cell X) (xs : List Y) (y : Y) :
    (ofList put xs).snoc (put y) = ofList put (xs ++ [y]) := by
  unfold Slice.snoc ofList
  dsimp only
  rw [List.length_append]
  change Slice.mk (xs.length+1) (fun k => if k = xs.length then put y
    else (xs[k]?.map put).getD .empty) = _
  congr 1
  funext i
  by_cases h : i < xs.length
  · rw [ite_eq_right (Nat.ne_of_lt h),List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega : xs.length ≤ i)]
  by_cases he : i = xs.length
  · simp [he]
  rw [List.getElem?_eq_none (by omega : xs.length ≤ i),
    List.getElem?_eq_none (by simp; omega : [y].length ≤ i-xs.length)]
  simp [he]

def collect (get : Cell X → Y) (s : Cell X) : List Y :=
  match s with
  | .vector n v => List.ofFn fun i : Fin n => get (v i)
  | _ => []

theorem collect_ofList (get : Cell X → Z) (put : Y → Cell X) (xs : List Y) :
    collect get (ofList put xs).cell = xs.map (get ∘ put) := by
  simp only [ofList,Slice.cell,collect]
  refine List.ext_getElem (by simp) ?_
  intro i _ h
  simp only [List.length_map] at h
  simp only [List.getElem_ofFn,List.getElem_map,List.getElem?_eq_getElem h,Option.map_some,
    Option.getD_some,Function.comp_apply]

theorem take_ofFn (z : Y) {n : ℕ} (f : Fin n → Y) :
    Rust.takeN n z (List.ofFn f) = f := by
  funext i
  simp [Rust.takeN,i.isLt]

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
