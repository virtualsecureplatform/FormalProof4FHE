module
public import FormalProof4FHE.HasteBoots.WhirSharedShake

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirCosetFold
open Finset
variable {F : Type} [Field F]

/-- Pair update in pcs/src/whir.rs fold_block_ext. -/
def pair (xInv a b α : F) := ((a+b) + α*(a-b)*xInv) * (2:F)⁻¹

theorem recover (two : (2:F) ≠ 0) {x a b c d α β : F} (nz : x ≠ 0) (diff : α ≠ β)
    (ha : pair x a b α = pair x c d α) (hb : pair x a b β = pair x c d β) :
    a = c ∧ b = d := by
  unfold pair at ha hb
  have u := mul_right_cancel₀ (inv_ne_zero two) ha
  have v := mul_right_cancel₀ (inv_ne_zero two) hb
  have h : a-b = c-d := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr diff) nz)
    rw [mul_zero]
    linear_combination u - v
  rw [h] at u
  have s := add_right_cancel u
  constructor
  · apply mul_left_cancel₀ two
    linear_combination s + h
  · apply mul_left_cancel₀ two
    linear_combination s - h

abbrev Block (F : Type) (k : ℕ) := Fin (2^k) → F
def even {k : ℕ} (j : Fin (2^k)) : Fin (2^(k+1)) :=
  ⟨2*j.val,by rw [pow_succ]; omega⟩
def odd {k : ℕ} (j : Fin (2^k)) : Fin (2^(k+1)) :=
  ⟨2*j.val+1,by rw [pow_succ]; omega⟩

def layer {k : ℕ} (x : Block F k) (v : Block F (k+1)) (α : F) : Block F k :=
  fun j => pair (x j) (v (even j)) (v (odd j)) α

theorem layer_unique {k : ℕ} (two : (2:F) ≠ 0) (x : Block F k) (nz : ∀ j, x j ≠ 0)
    (v w : Block F (k+1)) (diff : v ≠ w) (α β : F)
    (a : layer x v α = layer x w α) (b : layer x v β = layer x w β) : α = β := by
  by_contra h
  apply diff
  funext i
  have hi := i.isLt.trans_eq (pow_succ 2 k)
  let j : Fin (2^k) := ⟨i.val/2,by omega⟩
  have both := recover two (nz j) h (congrFun a j) (congrFun b j)
  have cases : i = even j ∨ i = odd j := by
    simp only [Fin.ext_iff, even, odd, j]
    omega
  rcases cases with e | e
  · rw [e]; exact both.1
  · rw [e]; exact both.2

/-- The inverse points are fixed before the challenges. Their precise
permutation is immaterial as long as every entry is nonzero. -/
abbrev Points (F : Type) := ∀ k, Block F k

def fold (xs : Points F) : (k : ℕ) → Block F k → (Fin k → F) → F
  | 0, v, _ => v 0
  | k+1, v, α => fold xs k (layer (xs k) v (α 0)) (Fin.tail α)

variable [Fintype F] [DecidableEq F]

def bad (xs : Points F) (k : ℕ) (v w : Block F k) :=
  univ.filter fun α => fold xs k v α = fold xs k w α

/-- Count ordered challenge tuples on which distinct pre-challenge blocks
give the same final opening. At most one first challenge can collapse
the entire remaining vector. Other branches recurse on unequal vectors. -/
theorem bad_bound (two : (2:F) ≠ 0) (xs : Points F) (nz : ∀ k j, xs k j ≠ 0)
    (k : ℕ) (v w : Block F k) (diff : v ≠ w) :
    (bad xs k v w).card * Fintype.card F ≤ k * Fintype.card F ^ k := by
  induction k with
  | zero =>
    have e : bad xs 0 v w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro α ha
      have h : v 0 = w 0 := (mem_filter.mp ha).2
      apply diff
      funext i
      rw [show i = 0 by omega]
      exact h
    simp [e]
  | succ k ih =>
    let N := Fintype.card F
    let a := layer (xs k) v
    let b := layer (xs k) w
    let hits := univ.filter fun x => a x = b x
    have one : hits.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      layer_unique two _ (nz k) v w diff x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
    let ext := fun x => (bad xs k (a x) (b x)).image
      (fun tail => (Fin.cons x tail : Fin (k+1) → F))
    have sub : bad xs (k+1) v w ⊆ univ.biUnion ext := by
      intro α h
      refine mem_biUnion.mpr ⟨α 0,mem_univ _,mem_image.mpr ⟨Fin.tail α,?_,Fin.cons_self_tail α⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have cost (x : F) :
        (ext x).card * N ≤ (if x ∈ hits then N^k*N else 0) + k*N^k := by
      apply le_trans (Nat.mul_le_mul_right N card_image_le)
      split
      · apply le_add_right
        apply Nat.mul_le_mul_right
        simpa [N, Fintype.card_fun] using card_le_univ (bad xs k (a x) (b x))
      · rename_i miss
        rw [zero_add]
        exact ih _ _ (fun eq => miss (mem_filter.mpr ⟨mem_univ _,eq⟩))
    calc
      _ ≤ (∑ x : F, (ext x).card) * N :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ ≤ ∑ x : F, ((if x ∈ hits then N^k*N else 0) + k*N^k) := by
        rw [sum_mul]
        exact sum_le_sum fun x _ => cost x
      _ = hits.card * (N^k*N) + N * (k*N^k) := by
        rw [sum_add_distrib, ← sum_filter]
        simp [N]
      _ ≤ 1 * (N^k*N) + N * (k*N^k) := Nat.add_le_add_right (Nat.mul_le_mul_right _ one) _
      _ = _ := by unfold N; ring


open WhirSharedShake WhirJointQueries WhirMachinePrefixes InputIndexedOracle

/-- For fixed blocks, outside one exceptional set of challenge vectors
every successful folded comparison implies full agreement on that block.
The inverse point in each stage may be any power of a nonzero generator. -/
theorem folded_search {S : Type} (step : S → OracleMachine.Command S Bool) (start : S)
    (two : (2:F) ≠ 0) (ω : F) (nonzero : ω ≠ 0)
    (bits k : ℕ) (fits : bits ≤ 64)
    (exponent : Fin (2^bits) → ∀ r, Fin (2^r) → ℕ)
    (v w : Fin (2^bits) → Block F k)
    (agr : ℚ)
    (far : (((univ.filter fun jk : Fin (2^bits) × Fin (2^k) =>
      v jk.1 jk.2 = w jk.1 jk.2).card : ℕ) : ℚ) / ((2^bits : ℚ)*2^k) ≤ agr) :
    let xs : Fin (2^bits) → Points F := fun j r i => ω ^ exponent j r i
    ∃ exceptional : Finset (Fin k → F),
      exceptional.card * Fintype.card F ≤ 2^bits * (k * Fintype.card F ^ k) ∧
      ∀ α ∉ exceptional, ∀ (s : Seed), s.1.length = 32 →
        ∀ (q t b : ℕ), b = 17 ∨ b = 18 → ∀ out : Log (S ⊕ Bool) → Nonce,
        law {u | let a := out (past step start q u).run
                 powPass (2^(24-b)) (block u (powInput s a) 0 64) ∧
                 ∀ j ∈ (positions s a bits t u).mergeSort.dedup,
                   ∃ i : Fin (2^bits), i.val = j ∧
                     fold (xs i) k (v i) α = fold (xs i) k (w i) α} ≤
          ((q+1 : ℕ) : ENNReal) *
            ENNReal.ofReal ((agr^t / ((2^b : ℕ) : ℚ) : ℚ) : ℝ) := by
  intro xs
  let differs := univ.filter fun i => v i ≠ w i
  let failures := fun j => bad (xs j) k (v j) (w j)
  refine ⟨differs.biUnion failures,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul]
    have sz : differs.card ≤ 2^bits := by simpa using card_le_univ differs
    calc
      _ ≤ ∑ _j ∈ differs, k * Fintype.card F ^ k := by
        apply sum_le_sum
        intro j hj
        exact bad_bound two _ (fun _ _ => pow_ne_zero _ nonzero) _ _ _ (mem_filter.mp hj).2
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (k * Fintype.card F ^ k) sz
  intro α hα s hs q t b hb out
  let L : Fin (2^bits) × Fin (2^k) ≃ Fin (2^bits * 2^k) := finProdFinEquiv
  let coords := univ.filter fun jk : Fin (2^bits) × Fin (2^k) =>
      v jk.1 jk.2 = w jk.1 jk.2
  have frac : ((coords.image L).card : ℚ) / ((2^bits * 2^k : ℕ) : ℚ) ≤ agr := by
    rw [card_image_of_injective _ L.injective, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact far
  refine (MeasureTheory.measure_mono ?_).trans (shared_far_search step s t start hs (by positivity)
    L (coords.image L) agr frac q b fits hb out)
  rintro u ⟨hp,hq⟩
  refine ⟨hp,?_⟩
  intro j hj
  obtain ⟨i,rfl,eq⟩ := hq j hj
  have same : v i = w i := by
    by_contra ne
    exact hα (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩,
      mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  apply mem_image.mpr
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  intro l
  exact mem_image_of_mem L (mem_filter.mpr ⟨mem_univ _,congrFun same l⟩)

end FormalProof4FHE.HasteBoots.WhirCosetFold
