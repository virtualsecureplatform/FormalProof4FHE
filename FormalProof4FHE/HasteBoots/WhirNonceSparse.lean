module
public import FormalProof4FHE.HasteBoots.WhirNoncePosterior

@[expose] public section
/-! Evaluate the nonce likelihood using a single power for all
unobserved earlier attempts and explicit factors for the rest. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceSparse
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace seen)
open WhirJointQueries (Seed)
open WhirPowRetries (cycle miss)
open WhirNonceOverlap (test rejects)
open WhirNoncePosterior (chance likelihood rest)
open WhirNonceBill (indices decode_cycle)
open WhirInputSwitch (key)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (r : Trace)

theorem free (grind : b = 17 ∨ b = 18) {j : ℕ}
    (dis : Disjoint (test b (cycle s) j).coords (seen r)) :
    chance b s r j = 1 / 2^b := by
  have ok : ¬ rejects b (cycle s) r j := by
    rintro ⟨x,h,_⟩
    exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h).2
  rw [chance,ite_eq_right ok,← WhirSelectionBits.box_mass]
  have eq : rest b s r j = test b (cycle s) j := by
    unfold rest
    rw [Finset.sdiff_eq_self_of_disjoint dis]
  rw [eq]
  exact WhirSearchWork.exact_rate b grind _

theorem fixed {j : ℕ} (all : (test b (cycle s) j).coords ⊆ seen r) :
    chance b s r j = if rejects b (cycle s) r j then 0 else 1 := by
  simp [chance,rest,Finset.sdiff_eq_empty_iff_subset.mpr all,WhirSelectionBits.weight]

def touched (i : ℕ) := (indices s r).filter fun j =>
  j < i ∧ ¬ Disjoint (test b (cycle s) j).coords (seen r)

theorem member_through {i j : ℕ} (hi : i ≤ 2^64) :
    j ∈ touched b s r i ↔ j < i ∧ ¬ Disjoint (test b (cycle s) j).coords (seen r) := by
  rw [touched,Finset.mem_filter]
  apply and_iff_right_of_imp
  rintro ⟨lt,h⟩
  obtain ⟨x,a,m⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨k,hx⟩ := WhirAdaptiveInputs.pow_local _ _ x a
  have eq : key x = cycle s j := by rw [hx]; rfl
  exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨x,m,eq⟩,decode_cycle s (lt.trans_le hi)⟩

theorem member {i j : ℕ} (hi : i < 2^64) :
    j ∈ touched b s r i ↔ j < i ∧ ¬ Disjoint (test b (cycle s) j).coords (seen r) :=
  member_through b s r hi.le

def survival (i : ℕ) :=
  miss b ^ (i - (touched b s r i).card) *
    (∏ j ∈ touched b s r i, (1 - chance b s r j))

def score (i : ℕ) := survival b s r i * chance b s r i

theorem survival_eq (grind : b = 17 ∨ b = 18) {i : ℕ} (hi : i ≤ 2^64) :
    ∏ j ∈ Finset.range i, (1 - chance b s r j) = survival b s r i := by
  have sub : touched b s r i ⊆ Finset.range i :=
    fun _ m => Finset.mem_range.mpr ((member_through b s r hi).mp m).1
  have eq : ∏ j ∈ Finset.range i \ touched b s r i, (1 - chance b s r j) =
      ∏ _j ∈ Finset.range i \ touched b s r i, miss b := by
    apply Finset.prod_congr rfl
    intro j m
    obtain ⟨a,n⟩ := Finset.mem_sdiff.mp m
    have dis : Disjoint (test b (cycle s) j).coords (seen r) :=
      by_contra fun bad => n ((member_through b s r hi).mpr ⟨Finset.mem_range.mp a,bad⟩)
    rw [free b s r grind dis]
    rfl
  rw [← Finset.prod_sdiff sub,eq,Finset.prod_const,Finset.card_sdiff_of_subset sub,
    Finset.card_range,survival]

theorem exact (grind : b = 17 ∨ b = 18) {i : ℕ} (hi : i < 2^64) :
    likelihood b s r i = score b s r i := by
  rw [likelihood,survival_eq b s r grind hi.le,score]

end
end FormalProof4FHE.HasteBoots.WhirNonceSparse
