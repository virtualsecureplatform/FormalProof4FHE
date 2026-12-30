import FormalProof4FHE.LWE.GSWOneCircularNativeCubeQueries

/-! # Reduction of monomials on odd Boolean blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityBasis
open Finset

/-! ## A Boolean majority basis on each odd block

We use the XOR-of-majorities argument of Chattopadhyay, Hatami, Lee, Lovett, Tal and
Viola (arXiv:2609.28839v2, Section 3). For the binary field a single powerset
identity suffices for the local basis reduction. -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))

def bit (j : Fin (2*m+1)) (x : Block) : K := if j ∈ x then 1 else 0

def maj (x : Block) : K := if m < x.card then 1 else 0

def mono (a x : Block) : K := ∏ j ∈ a, bit j x

theorem twice (z : K) : z+z = 0 := by
  rw [← two_mul,show (2:K) = 0 by decide,zero_mul]

theorem bit_sq (j : Fin (2*m+1)) (x : Block) : bit j x * bit j x = bit j x := by
  simp [bit]

theorem maj_sq (x : Block) : maj x * maj x = maj x := by simp [maj]

theorem mono_mem (a x : Block) : mono a x = if a ⊆ x then 1 else 0 := by
  by_cases h : a ⊆ x
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi ↦ by simp [bit,h hi]
  rw [ite_eq_right h]
  obtain ⟨i,hi,hh⟩ := not_subset.mp h
  exact prod_eq_zero hi (by simp [bit,hh])

theorem mul_bit (a x : Block) (j : Fin (2*m+1)) :
    mono a x * bit j x = mono (insert j a) x := by
  by_cases hj : j ∈ x <;> simp [mono_mem,bit,insert_subset_iff,hj]

/-- A block of size 2m+1 with a majority of ones intersects every
(m+1)-set. This gives the boundary reduction directly in characteristic two. -/
theorem cross {a x : Block} (ha : a.card = m+1) (hx : m < x.card) :
    ∑ b ∈ a.powerset, mono b x = 0 := by
  have h : ¬Disjoint a x := by
    intro h
    have hh := card_le_univ (a ∪ x)
    rw [card_union_of_disjoint h,Fintype.card_fin] at hh
    omega
  obtain ⟨j,hj,hx⟩ := not_disjoint_iff.mp h
  unfold mono
  rw [← prod_one_add]
  exact prod_eq_zero hj (by simp only [bit,hx,↓reduceIte]; exact twice _)

theorem boundary {a : Block} (ha : a.card = m+1) (x : Block) :
    mono a x = (∑ b ∈ a.powerset.erase a, mono b x) * maj x := by
  by_cases hx : m < x.card
  · rw [maj,ite_eq_left hx,mul_one,sum_erase_eq_sub (mem_powerset.mpr (Subset.refl _)),
      cross ha hx,zero_sub]
    exact eq_neg_of_add_eq_zero_left (twice _)
  have hh : ¬a ⊆ x := fun h ↦ by have := card_le_card h; omega
  simp [maj,hx,mono_mem,hh]

end

/-! ## Products of monomials and majority bits on disjoint blocks -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

def Small (A : Point) : Prop := ∀ i, (A i).card ≤ m

def marks (S : Tag) (X : Point) : K := ∏ i ∈ S, maj (X i)
def term (A : Point) (S : Tag) (X : Point) : K := (∏ i, mono (A i) (X i)) * marks S X

def input (i : I) (j : Fin (2*m+1)) (X : Point) := bit j (X i)

theorem unit (X : Point) : term (fun _ ↦ ∅) ∅ X = 1 := by simp [term,mono,marks]

theorem tag_mul (X : Point) (S : Tag) (i : I) :
    marks S X * maj (X i) = marks (insert i S) X := by
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h,marks,← prod_erase_mul _ _ h,mul_assoc,maj_sq]
  rw [marks,marks,prod_insert h,mul_comm]

theorem term_tag (X A : Point) (S : Tag) (i : I) :
    term A S X * maj (X i) = term A (insert i S) X := by
  rw [term,term,mul_assoc,tag_mul]

theorem replace (X A : Point) (S : Tag) (i : I) (a : Block) :
    term (Function.update A i a) S X =
      (∏ l ∈ (univ : Tag).erase i, mono (A l) (X l)) * mono a (X i) * marks S X := by
  rw [term,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 2
  exact prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1]

theorem multiply (X A : Point) (S : Tag) (i : I) (j : Fin (2*m+1)) :
    term A S X * input i j X = term (Function.update A i (insert j (A i))) S X := by
  rw [replace,← mul_bit,input,term,← prod_erase_mul _ _ (mem_univ i)]
  ring

theorem expansion (X A : Point) (S : Tag) (i : I) {a : Block} (ha : a.card = m+1) :
    term (Function.update A i a) S X =
      ∑ b ∈ a.powerset.erase a, term (Function.update A i b) (insert i S) X := by
  simp only [replace,← tag_mul,boundary ha,sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  ring

end

/-! ## Weight accounting for low and high blocks -/

section
variable {m t : ℕ}
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

/-- Each low block contributes an extra 2d+1 to the weight. -/
def score (m d r : ℕ) := 2*r + if r + 2*d ≤ m then 2*d+1 else 0
def weight (d : ℕ) (A : Point) := ∑ i, score m d (A i).card
def low (d : ℕ) (A : Point) : Tag := univ.filter fun i ↦ (A i).card + 2*d ≤ m

theorem mem_low (d : ℕ) (A : Point) (i : I) : i ∈ low d A ↔ (A i).card + 2*d ≤ m := by
  simp [low]

/-- Relations preserved by multiplication by a polynomial of degree r. -/
structure Reach (d r : ℕ) (A : Point) (S : Tag) (B : Point) (T : Tag) : Prop where
  degree : ∀ i, (B i).card ≤ (A i).card + r
  growth : weight d B ≤ weight d A + 2*r
  change : low d B ≠ low d A → weight d B + (2*d+1) ≤ weight d A + 2*r
  safe : ∀ i, i ∉ S → (A i).card + r ≤ m → i ∉ T

theorem stay (d r : ℕ) (A : Point) (S : Tag) : Reach d r A S A S := by
  constructor
  · exact fun _ ↦ Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact fun h ↦ False.elim (h rfl)
  exact fun _ h _ ↦ h

theorem trans {d r u : ℕ} {A B C : Point} {S T U : Tag}
    (h : Reach d r A S B T) (g : Reach d u B T C U) : Reach d (r+u) A S C U := by
  have hf := h.growth
  have hg := g.growth
  constructor
  · intro i
    have := g.degree i
    have := h.degree i
    omega
  · omega
  · intro hn
    by_cases he : low d B = low d A
    · have := g.change (by rwa [he])
      omega
    have := h.change he
    omega
  intro i hi hu
  have := h.degree i
  exact g.safe i (h.safe i hi (by omega)) (by omega)

theorem score_step {r s d : ℕ} (hle : s ≤ r+1) (h : s < r → r = m) :
    score m d s ≤ score m d r + 2 ∧
    ((¬(s+2*d ≤ m ↔ r+2*d ≤ m)) → score m d s + (2*d+1) ≤ score m d r + 2) := by
  unfold score
  split_ifs <;> constructor <;> intros <;> omega

end

/-! ## Changing one block costs at most two units of weight -/

section
variable {m t : ℕ}
local notation "Block" => Finset (Fin (2*m+1))
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

theorem adjust {A : Point} (ha : Small A) (i : I) (a : Block) (h : a.card ≤ m) :
    Small (Function.update A i a) := by
  intro l
  by_cases hl : l = i
  · simpa only [hl,Function.update_self] using h
  rw [Function.update_of_ne hl]
  exact ha _

theorem move (d : ℕ) (A : Point) (S : Tag) (i : I) {a : Block} {T : Tag}
    (hs : a.card ≤ (A i).card+1) (hf : a.card < (A i).card → (A i).card = m)
    (ht : ∀ l ∈ T, l ∈ S ∨ l = i ∧ (A i).card = m) :
    Reach d 1 A S (Function.update A i a) T := by
  have hh := score_step (d := d) hs hf
  have eq : weight d (Function.update A i a) + score m d (A i).card =
      weight d A + score m d a.card := by
    unfold weight
    rw [← sum_erase_add _ _ (mem_univ i),Function.update_self]
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ i),add_right_comm]
    congr 2
    exact sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1]
  constructor
  · intro l
    by_cases he : l = i
    · rwa [he,Function.update_self]
    rw [Function.update_of_ne he]
    omega
  · omega
  · intro hn
    have h := hh.2 (by
      intro he
      apply hn
      ext l
      rw [mem_low,mem_low]
      by_cases hl : l = i
      · rwa [hl,Function.update_self]
      rw [Function.update_of_ne hl])
    omega
  intro l hl he hv
  obtain hh | ⟨rfl,h⟩ := ht l hv
  · contradiction
  omega

theorem small_step (d : ℕ) (A : Point) (S : Tag) (i : I) (j : Fin (2*m+1)) :
    Reach d 1 A S (Function.update A i (insert j (A i))) S :=
  move d A S i (card_insert_le _ _) (fun h ↦ False.elim
    (Nat.not_lt.mpr (card_le_card (subset_insert _ _)) h)) (fun _ he ↦ Or.inl he)

theorem large_step (d : ℕ) (A : Point) (S : Tag) (i : I) (hi : (A i).card = m)
    {a : Block} (ha : a.card ≤ m) :
    Reach d 1 A S (Function.update A i a) (insert i S) := by
  refine move d A S i (by omega) (fun _ ↦ hi) ?_
  intro l hl
  rcases mem_insert.mp hl with rfl|h
  · exact Or.inr ⟨rfl,hi⟩
  exact Or.inl h

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityBasis
