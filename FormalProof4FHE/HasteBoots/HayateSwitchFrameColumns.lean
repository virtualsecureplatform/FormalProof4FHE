module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameClaims

@[expose] public section
/-! The final predicate enumerates the indicated degree range, forms
the base-field coordinates of the final table, and zips increasing
indices with the suffix after the point values. Its successful result
checks every requested column in every coordinate. -/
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


def coordinate (x : K) (d : Fin 6) := HayateGoldSix.basis.equivFun x d

def checkLane {p : Plan K} (enc : Encoder p) (table : p.Message)
    (ids : p.Draws) (xs : List K) (d : Fin 6) : Bool :=
  let code := fun i => projected enc.g enc.a i (fun l => coordinate (table l) d)
  (((picks ids).sort (· ≤ ·)).zip xs).all fun ix => decide (code ix.1 = coordinate ix.2 d)

def checkColumns {p : Plan K} (enc : Encoder p) (table : p.Message)
    (ids : p.Draws) (xs : List K) (n : ℕ) : Bool :=
  (List.range n).all fun d => if lt : d < 6 then checkLane enc table ids xs ⟨d,lt⟩ else false

theorem paired {T : Type} (xs : List T) (f : T → K) :
    xs.zip (xs.map f) = xs.map fun i => (i,f i) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem lane_iff {p : Plan K} (enc : Encoder p) (table : p.Message)
    (ids : p.Draws) (y : p.Col → K) (d : Fin 6) :
    checkLane enc table ids (requested (p := p) ids y) d = true ↔
      ∀ i ∈ picks ids,
        projected enc.g enc.a i (fun l => coordinate (table l) d) = coordinate (y i) d := by
  simp only [checkLane,requested,paired,List.all_eq_true,List.forall_mem_map,mem_sort,
    decide_eq_true_eq]

theorem columns_iff {p : Plan K} (enc : Encoder p) (table : p.Message)
    (ids : p.Draws) (v : View p) (y : p.Col → K) :
    checkColumns enc table ids ((claimValues (v.sparse y) ids).drop p.t) 6 = true ↔
      ∀ d : Fin 6, ∀ i ∈ picks ids,
        projected enc.g enc.a i (fun l => coordinate (table l) d) = coordinate (y i) d := by
  rw [suffix,← requested_order,checkColumns,List.all_eq_true]
  constructor
  · intro h d
    have got := h d (List.mem_range.mpr d.isLt)
    rw [dite_eq_left d.isLt] at got
    exact (lane_iff _ _ _ _ _).mp got
  intro h d hd
  have lt := List.mem_range.mp hd
  rw [dite_eq_left lt]
  exact (lane_iff _ _ _ _ _).mpr (h ⟨d,lt⟩)

def count : Slot a → ℕ
  | .vector n _ => n
  | _ => 0

def lanes (n : ℕ) (cap : Slot a) : Option Bool :=
  match cap.field 3 with
  | .custom (.index j ids) =>
    if stageKey (cap.field 1) = some j ∧ n = 6 ∧
        (elements (cap.field 0)).length = (P a j).k ∧
        count (cap.field 2) ≤ (elements (cap.field 4)).length then
      let table := Rust.takeN (P a j).k 0 (elements (cap.field 0))
      let xs := (elements (cap.field 4)).drop (count (cap.field 2))
      some (checkColumns (encoding liveRoots a j) table ids xs n)
    else none
  | _ => none

theorem lanes_eq (b : Args (Atom a)) (i : ℕ) (stage : b.stage i = stageAt a j)
    (xs : List Sextic) (last : b.last = fields xs) (len : xs.length = (P a j).k)
    (ids : (P a j).Draws)
    (v : View (P a j)) (y : (P a j).Col → K) :
    lanes 6 ((bundle v y ids).capture b i) =
      some (checkColumns (encoding liveRoots a j) (Rust.elems (P a j).k xs) ids
        ((claimValues (v.sparse y) ids).drop (P a j).t) 6) := by
  have enough : (P a j).t ≤ (claimValues (v.sparse y) ids).length := by
    simp [claimValues]
  simp only [lanes,Bundle.capture,bundle,Cell.field,stage,key,last,elements_fields,
    elements_vector,List.length_map,len]
  simp only [count,points,ofList,Slice.cell,List.length_ofFn,enough,and_self,↓reduceIte]
  rfl

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
