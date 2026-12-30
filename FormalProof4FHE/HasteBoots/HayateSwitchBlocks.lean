module
public import FormalProof4FHE.HasteBoots.HayateSwitchGame

@[expose] public section
/-! Positive-width chunks and an eight-lane hashing loop. Full groups have global block numbers and a final short block uses the scalar loop. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Blocks
variable {A B C : Type}

def chunks (k : ℕ) (xs : List A) : List (List A) :=
  if xs = [] then [] else xs.take (k+1) :: chunks k (xs.drop (k+1))
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have : xs.length > 0 := List.length_pos_iff.mpr (by assumption)
  omega


theorem flatten (k : ℕ) (xs : List A) : (chunks k xs).flatten = xs := by
  induction xs using (measure (List.length (α := A))).wf.induction with
  | h xs ih =>
    rw [chunks]
    split
    · rename_i h
      simp [h]
    · rename_i h
      have pos := List.length_pos_iff.mpr h
      rw [List.flatten_cons,ih (xs.drop (k+1)) (by
        show (xs.drop (k+1)).length < xs.length
        rw [List.length_drop]; omega), List.take_append_drop]

def lanes (k n : ℕ) (xs : List A) : List (List A) :=
  List.ofFn fun j : Fin n => (xs.drop (j.val*(k+1))).take (k+1)

theorem lanes_length (k n : ℕ) (xs : List A) : (lanes k n xs).length = n := by
  simp [lanes]

theorem lanes_cons (k n : ℕ) (xs : List A) :
    lanes k (n+1) xs = xs.take (k+1) :: lanes k n (xs.drop (k+1)) := by
  rw [lanes,List.ofFn_succ,lanes]
  simp [List.drop_drop,Nat.succ_mul,add_comm]

theorem split (k n : ℕ) (xs : List A) (full : n*(k+1) ≤ xs.length) :
    chunks k xs = lanes k n xs ++ chunks k (xs.drop (n*(k+1))) := by
  induction n generalizing xs with
  | zero => simp [lanes]
  | succ n ih =>
    rw [Nat.succ_mul] at full
    have ne : xs ≠ [] := List.length_pos_iff.mp (by omega)
    rw [chunks,ite_eq_right ne,lanes_cons,List.cons_append,ih (xs.drop (k+1))
      (by rw [List.length_drop]; omega),List.drop_drop,Nat.succ_mul,add_comm (k+1)]

def serial (f : ℕ → List A → B) (offset k : ℕ) (xs : List A) :=
  (chunks k xs).mapIdx fun j b => f (offset+j) b

def parallel (f : ℕ → List A → B) (hash : B → C) (batch : List B → List C)
    (group k : ℕ) (xs : List A) : List C :=
  if full : 8*(k+1) ≤ xs.length then
    batch ((lanes k 8 xs).mapIdx fun j b => f (group*8+j) b) ++
      parallel f hash batch (group+1) k (xs.drop (8*(k+1)))
  else (serial f (group*8) k xs).map hash
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem parallel_serial (f : ℕ → List A → B) (hash : B → C) (batch : List B → List C)
    (law : ∀ b : List B, b.length = 8 → batch b = b.map hash) (group k : ℕ) (xs : List A) :
    parallel f hash batch group k xs = (serial f (group*8) k xs).map hash := by
  induction xs using (measure (List.length (α := A))).wf.induction generalizing group with
  | h xs ih =>
    rw [parallel]
    split
    · rename_i full
      rw [law _ (by rw [List.length_mapIdx,lanes_length]),
        ih (xs.drop (8*(k+1))) (by
          show (xs.drop _).length < _
          rw [List.length_drop]; omega)]
      rw [serial,serial,split k 8 xs full,List.mapIdx_append,lanes_length,List.map_append]
      simp only [Nat.succ_mul,add_assoc,add_comm 8]
    · rfl

end Blocks


end
end FormalProof4FHE.HasteBoots.HayateSwitch
