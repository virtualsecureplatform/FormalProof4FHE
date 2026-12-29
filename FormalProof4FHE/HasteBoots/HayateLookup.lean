module
public import FormalProof4FHE.HasteBoots.HayateSumcheck

@[expose] public section
/-!
# Tuple compression and grand products for multiplicative GKR

The first point compresses all columns of a request using consecutive
powers. For a false request fix one invalid tuple and count collisions
with every row in the public table. The second point checks equality
of two monic products of equal degree. The right product is indexed by
table position, so duplicate compressed entries need no special case.

The verifier resamples a zero point or a zero public denominator. We
charge the first such occurrence as a loss, even if the retry would
succeed. No assumption on the distribution after a rejection is used.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookup

open HayateCandidates.Book (unionRisk union_count)
open HayateSumcheck (either_le)
open WhirAuxLinear (combine trap)
open Protocol16VirtualAndQromSecurity (lookupExtra)
open Polynomial Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {F : Type} [Field F] [Fintype F] {k t N : ℕ}

/-- A power table of width k+1. -/
abbrev Rows (F : Type) (N k : ℕ) := Fin N → Fin (k+1) → F

def contains (T : Rows F t k) (a : Rows F N k) := ∀ i, ∃ j, a i = T j

def compressed (T : Rows F t k) (a : Rows F N k) (y : F) :=
  ∀ i, ∃ j, combine (a i) y = combine (T j) y

def lost (T : Rows F t k) (a : Rows F N k) (y : F) :=
  ¬ contains T a ∧ compressed T a y

theorem hash_count (T : Rows F t k) (a : Rows F N k) :
    (univ.filter (lost T a)).card ≤ t*k := by
  by_cases good : contains T a
  · rw [show univ.filter (lost T a) = ∅ from
      eq_empty_of_forall_notMem (fun _ h => (mem_filter.mp h).2.1 good)]
    exact Nat.zero_le _
  unfold contains at good
  push Not at good
  obtain ⟨i,hi⟩ := good
  let err := fun j => trap (a i - T j)
  have cap := union_count univ err k (fun _ _ => WhirAuxLinear.count _)
  rw [card_univ,Fintype.card_fin] at cap
  refine le_trans (card_le_card ?_) cap
  intro y hy
  obtain ⟨j,hj⟩ := (mem_filter.mp hy).2.2 i
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (hi j)
  refine mem_filter.mpr ⟨mem_univ _,j,mem_univ _,?_,l,sub_ne_zero.mpr hl⟩
  simp only [combine,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero]
  exact hj

def left (a : Fin N → F) : F[X] := ∏ i, (X + C (a i))
def right (b : Fin t → F) (m : Fin t → ℕ) : F[X] := ∏ j, (X + C (b j))^(m j)

theorem roots (a : Fin N → F) (b : Fin t → F) (m : Fin t → ℕ)
    (size : ∑ j, m j = N) (invalid : ∃ i, ∀ j, a i ≠ b j) :
    (univ.filter fun z => (left a).eval z = (right b m).eval z).card ≤ N := by
  obtain ⟨i,hi⟩ := invalid
  have ne : left a - right b m ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have he := congrArg (fun p : F[X] => p.eval (-a i)) h
    simp only [left,right,eval_prod,eval_pow,eval_add,eval_X,eval_C] at he
    rw [prod_eq_zero (f := fun j => -a i + a j) (mem_univ i) (neg_add_cancel _)] at he
    exact (prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (by
      rw [neg_add_eq_sub]
      exact sub_ne_zero.mpr (hi j).symm))) he.symm
  have da : (left a).natDegree ≤ N := by
    exact (natDegree_prod_le univ _).trans (by simp)
  have db : (right b m).natDegree ≤ N := by
    refine (natDegree_prod_le _ _).trans (le_trans ?_ size.le)
    apply sum_le_sum
    intro j _
    exact natDegree_pow_le.trans (by simp)
  refine (card_le_degree_of_subset_roots (p := left a - right b m) ?_).trans
    ((natDegree_sub_le _ _).trans (max_le da db))
  intro z hz
  exact (mem_roots ne).mpr (by rw [Polynomial.IsRoot,eval_sub,sub_eq_zero]; exact (mem_filter.mp hz).2)

variable (T : Rows F t k) (a : Rows F N k) (m : Fin t → ℕ) (y : F)

def rejected (z : F) := z = 0 ∨ ∃ j, z + combine (T j) y = 0

theorem reject_count : (univ.filter (rejected T y)).card ≤ t+1 := by
  refine (card_le_card (show univ.filter (rejected T y) ⊆
    insert 0 (univ.image (fun j => - combine (T j) y)) from ?_)).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1))
  intro z hz
  rcases (mem_filter.mp hz).2 with rfl | ⟨j,h⟩
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,(eq_neg_of_add_eq_zero_left h).symm⟩)

def equation (z : F) :=
  (∏ i, (z + combine (a i) y)) = ∏ j, (z + combine (T j) y)^(m j)

def merged (z : F) := ¬ compressed T a y ∧ equation T a m y z

theorem product_count (size : ∑ j, m j = N) :
    (univ.filter (merged T a m y)).card ≤ N := by
  by_cases all : compressed T a y
  · rw [show univ.filter (merged T a m y) = ∅ from
      eq_empty_of_forall_notMem (fun _ h => (mem_filter.mp h).2.1 all)]
    exact Nat.zero_le _
  have miss := all
  unfold compressed at miss
  push Not at miss
  have h := roots (fun i => combine (a i) y) (fun j => combine (T j) y) m size miss
  refine (card_le_card ?_).trans h
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [left,right,eval_prod,eval_add,eval_X,eval_C,eval_pow]
  exact (mem_filter.mp hz).2.2

def bad (z : F) := rejected T y z ∨ merged T a m y z

theorem second_count (size : ∑ j, m j = N) :
    (univ.filter (bad T a m y)).card ≤ t+1+N :=
  (either_le _ _ _ (fun _ h => h)).trans
    (Nat.add_le_add (reject_count T y) (product_count T a m y size))

omit [Fintype F] in
theorem recover {z : F} (hy : ¬ lost T a y) (hz : ¬ bad T a m y z)
    (pass : equation T a m y z) : contains T a := by
  by_contra no
  exact hz (Or.inr ⟨fun h => hy ⟨no,h⟩,pass⟩)

theorem total (size : ∑ j, m j = N) (columns : k ≤ 2) (entries : t ≤ 1024) :
    (univ.filter (lost T a)).card + (univ.filter (bad T a m y)).card ≤ N + lookupExtra := by
  refine (Nat.add_le_add (hash_count _ _) (second_count _ _ _ _ size)).trans ?_
  have h := Nat.mul_le_mul entries columns
  unfold lookupExtra
  omega

end
end FormalProof4FHE.HasteBoots.HayateLookup
