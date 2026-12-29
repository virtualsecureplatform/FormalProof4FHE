import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree
import FormalProof4FHE.LWE.GSWOneCircularProjectionTestSecurity
import FormalProof4FHE.LWE.GSWOneCircularIntervalDepthSecurity
import FormalProof4FHE.LWE.GSWOneCircularSparseCliqueSignal

/-! # A lower bound on the number of independent sets of a given size -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreeSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open PrecisionGates (Positions Avoids heavy count_heavy)
open PrecisionBudget (span limit)

/-! ## Counting extensions of independent sets -/

section

variable {n m : ℕ}
local notation "P" => Fin n
local notation "Rows" => Finset (Fin n)
variable (E : Finset (Triangle.Index n))

def nearby (i : P) : Rows :=
  insert i (((E.filter fun u ↦ (Half.pair u).1 = i).image fun u ↦ (Half.pair u).2) ∪
    ((E.filter fun u ↦ (Half.pair u).2 = i).image fun u ↦ (Half.pair u).1))

theorem total_degree : (∑ i, (nearby E i).card) ≤ 2*E.card + n := by
  have h (f : Triangle.Index n → P) : (∑ i, (E.filter fun u ↦ f u = i).card) = E.card := by
    simpa using Finset.sum_fiberwise E f (fun _ ↦ (1:ℕ))
  refine le_trans (Finset.sum_le_sum (g := fun i ↦
    (E.filter fun u ↦ (Half.pair u).1 = i).card +
    (E.filter fun u ↦ (Half.pair u).2 = i).card + 1) ?_) ?_
  · intro i _
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
        le_rfl)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h (fun u ↦ (Half.pair u).1),
    h (fun u ↦ (Half.pair u).2)]
  simp [two_mul]

def low (m : ℕ) : Rows := Finset.univ.filter fun i ↦ 4*m*(nearby E i).card ≤ n

def Sparse (m : ℕ) := 8*m*(2*E.card+n) ≤ n*n

theorem half (h : Sparse E m) : n ≤ 2*(low E m).card := by
  by_cases hn : n = 0
  · simp [hn]
  have hu : (low E m)ᶜ.card * n ≤ 4*m*(2*E.card+n) := by
    calc
      _ = ∑ _ ∈ (low E m)ᶜ, n := by simp
      _ ≤ ∑ i ∈ (low E m)ᶜ, 4*m*(nearby E i).card := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hh := Finset.mem_compl.mp hi
        simp only [low,Finset.mem_filter,Finset.mem_univ,true_and,not_le] at hh
        exact hh.le
      _ ≤ ∑ i, 4*m*(nearby E i).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (total_degree E)
  have hl : 2*(low E m)ᶜ.card ≤ n := by
    apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
    refine le_trans ?_ h
    nlinarith only [hu]
  rw [Finset.card_compl,Fintype.card_fin] at hl
  omega
end

/-! ## Many choices of a new position -/

section

variable {n m : ℕ}
local notation "P" => Fin n
local notation "Rows" => Finset (Fin n)
variable (E : Finset (Triangle.Index n))

def sets (m l : ℕ) : Finset (Finset (Fin n)) :=
  (low E m).powerset.filter fun A ↦ A.card = l ∧
    ∀ u ∈ E, (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A

theorem mem_sets {l : ℕ} {A : Rows} :
    A ∈ sets E m l ↔ A ⊆ low E m ∧ A.card = l ∧
      ∀ u ∈ E, (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A := by
  simp [sets]

def choices (m : ℕ) (A : Rows) := low E m \ A.biUnion (nearby E)

theorem supply {l : ℕ} (h : Sparse E m) (hl : l < m) {A : Rows} (ha : A ∈ sets E m l) :
    n ≤ 4*(choices E m A).card := by
  obtain ⟨hs,he,_⟩ := (mem_sets E).mp ha
  have hb : 4*(A.biUnion (nearby E)).card ≤ n := by
    apply le_of_mul_le_mul_left _ (Nat.zero_le l |>.trans_lt hl)
    rw [← mul_assoc,mul_comm m]
    calc
      _ ≤ 4*m*(∑ i ∈ A, (nearby E i).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ A, n := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun _ hi ↦ (Finset.mem_filter.mp (hs hi)).2
      _ ≤ _ := by simpa only [Finset.sum_const,smul_eq_mul,he] using Nat.mul_le_mul_right n hl.le
  unfold choices
  have hd := Finset.le_card_sdiff (A.biUnion (nearby E)) (low E m)
  have hh := half E h
  omega

theorem extend {l : ℕ} {A : Rows} (ha : A ∈ sets E m l) {i : P}
    (hi : i ∈ choices E m A) : insert i A ∈ sets E m (l+1) ∧ i ∉ A := by
  obtain ⟨hs,he,hg⟩ := (mem_sets E).mp ha
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  have h (j : P) (hj : j ∈ A) : i ∉ nearby E j :=
    fun hv ↦ hn (Finset.mem_biUnion.mpr ⟨j,hj,hv⟩)
  have hx : i ∉ A := fun ha ↦ h i ha (Finset.mem_insert_self _ _)
  refine ⟨(mem_sets E).mpr ⟨Finset.insert_subset hi hs,by rw [Finset.card_insert_of_notMem hx,he],?_⟩,hx⟩
  intro u hu ha hb
  rcases Finset.mem_insert.mp ha with h₁|h₁ <;> rcases Finset.mem_insert.mp hb with h₂|h₂
  · obtain ⟨a,b,hab,rfl⟩ := Triangle.covers u
    exact hab.ne (by simpa [Half.pair_rank] using h₁.trans h₂.symm)
  · exact h _ h₂ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩,h₁⟩)))
  · exact h _ h₁ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩,h₂⟩)))
  exact hg u hu h₁ h₂

end

/-! ## Lower bound on the number of independent sets -/

section

variable {n m : ℕ}
local notation "P" => Fin n
local notation "Rows" => Finset (Fin n)
variable (E : Finset (Triangle.Index n))

theorem count_step {l : ℕ} (h : Sparse E m) (hl : l < m) :
    (sets E m l).card*n ≤ (sets E m (l+1)).card*(4*m) := by
  let left := (sets E m l).sigma (fun A ↦ choices E m A)
  let right := (sets E m (l+1)).sigma (fun A ↦ A)
  let f : (Σ _ : Rows, P) → (Σ _ : Rows, P) := fun a ↦ ⟨insert a.2 a.1,a.2⟩
  have ht : left.card ≤ right.card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      obtain ⟨ha,hx⟩ := Finset.mem_sigma.mp ha
      exact Finset.mem_sigma.mpr ⟨(extend E ha hx).1,Finset.mem_insert_self _ _⟩
    intro a ha b hb he
    let g : (Σ _ : Rows, P) → (Σ _ : Rows, P) := fun z ↦ ⟨z.1.erase z.2,z.2⟩
    have hh (z) (hz : z ∈ left) : g (f z) = z := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp hz
      simp [g,f,Finset.erase_insert (extend E h₁ h₂).2]
    exact (hh a ha).symm.trans ((congrArg g he).trans (hh b hb))
  calc
    _ = ∑ _ ∈ sets E m l, n := by simp
    _ ≤ 4*left.card := by
      unfold left
      rw [Finset.card_sigma,Finset.mul_sum]
      exact Finset.sum_le_sum fun _ ha ↦ supply E h hl ha
    _ ≤ 4*right.card := Nat.mul_le_mul_left _ ht
    _ ≤ 4*(∑ _ ∈ sets E m (l+1), m) := by
      unfold right
      rw [Finset.card_sigma]
      refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun A ha ↦ ?_)
      rw [((mem_sets E).mp ha).2.1]
      exact hl
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]; ring

theorem number {b : ℕ} (h : Sparse E m) (hb : b*(4*m) ≤ n) {l : ℕ} (hl : l ≤ m) :
    b^l ≤ (sets E m l).card := by
  induction l with
  | zero =>
    rw [pow_zero]
    exact Finset.card_pos.mpr ⟨∅,(mem_sets E).mpr (by simp)⟩
  | succ l ih =>
    apply le_of_mul_le_mul_right _ (show 0 < 4*m by omega)
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul (ih (by omega)) hb).trans (count_step E h hl)
end

end FormalProof4FHE.LWE.GSWOneCircular.FreeSet
