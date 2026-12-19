module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionShiftTotals

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInsert

open NativeIndexRequest (distinct mem_distinct distinct_sorted distinct_nodup)
noncomputable section

/-- Advance through the already sorted cells, carrying the larger value. -/
def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x = y then y :: ys else min x y :: place (max x y) ys

theorem placeMem (a x : ℕ) (xs : List ℕ) :
    a ∈ place x xs ↔ a = x ∨ a ∈ xs := by
  induction xs generalizing x with
  | nil => simp [place]
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [eq,place]
    rw [place,ite_eq_right eq,List.mem_cons,ih,List.mem_cons]
    by_cases h : x ≤ y
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]
      tauto

theorem placeSorted (x : ℕ) (xs : List ℕ) (h : xs.Pairwise (· < ·)) :
    (place x xs).Pairwise (· < ·) := by
  induction xs generalizing x with
  | nil => simp [place]
  | cons y ys ih =>
    rw [place]
    split
    · exact h
    · rename_i ne
      obtain ⟨low,rest⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨?_,ih _ rest⟩
      intro a ha
      rcases (placeMem _ _ _).mp ha with rfl | mem
      · omega
      · have := low a mem
        omega

theorem strict (xs : List ℕ) : (distinct xs).Pairwise (· < ·) :=
  (distinct_sorted xs).and (distinct_nodup xs) |>.imp fun h => lt_of_le_of_ne h.1 h.2

theorem placeNext (xs : List ℕ) (x : ℕ) :
    place x (distinct xs) = distinct (xs ++ [x]) := by
  have h := placeSorted x (distinct xs) (strict xs)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (h.imp fun e => e.le) (distinct_sorted _)
  rw [List.perm_ext_iff_of_nodup h.nodup (distinct_nodup _)]
  intro a
  rw [placeMem,mem_distinct,mem_distinct,List.mem_append,List.mem_singleton,or_comm]

theorem distinctSize (xs : List ℕ) : (distinct xs).length ≤ xs.length := by
  rw [distinct]
  exact (List.dedup_sublist _).length_le.trans (List.length_insertionSort ..).le

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInsert
