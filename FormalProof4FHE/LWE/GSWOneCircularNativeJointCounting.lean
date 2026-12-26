import FormalProof4FHE.LWE.GSWOneCircularNativeSizeSecurity
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstKernelBasis

/-! # Joint binary sums and short lists of representatives -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeJoint
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit

open StoredParity.Circuit.Correction.Worst.Disclosure (deficient deficient_card)

/-! ## Independent binary selectors on a module over a power of two -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G]
local notation "K" => Bits n
local notation "Table" => Fin n → G

/-- A binary secret adds the selected rows of a table. -/
def mix (s : K) : (Table) →+ G where
  toFun X := ∑ i, if s i then X i else 0
  map_zero' := by simp
  map_add' X Y := by
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

def Free (G : Type) [AddCommGroup G] {r : ℕ} (S : Fin r → K) :=
  ∀ y : Fin r → G, ∃ X : Fin n → G, ∀ j, mix (S j) X = y j

variable {q : ℕ} [NeZero q] [Module (ZMod q) G]
local notation "R" => ZMod q

omit [NeZero q] in
theorem mix_line (s : K) (u : Fin n → R) (v : G) :
    mix s (fun i ↦ u i • v) = (binaryEmbed s ⬝ᵥ u) • v := by
  change (∑ i, if s i then u i • v else 0) = _
  unfold dotProduct
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> simp [binaryEmbed,hs]

omit [NeZero q] in
theorem extend {r : ℕ} {S : Fin r → K} (hS : Free G S) (s : K)
    (hs : ¬ deficient (fun j ↦ (binaryEmbed (S j) : Fin n → R)) s) :
    Free G (Fin.cons s S) := by
  obtain ⟨u,hu,h⟩ := not_not.mp hs
  intro y
  obtain ⟨X,hX⟩ := hS (fun j ↦ y j.succ)
  obtain ⟨v,hv⟩ := h.smul_bijective.surjective (y 0 - mix s X)
  refine ⟨X + (fun i ↦ u i • v),?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,map_add,mix_line]
    change (binaryEmbed s ⬝ᵥ u) • v = y 0 - mix s X at hv
    rw [hv,add_sub_cancel]
  | succ j =>
    rw [Fin.cons_succ,map_add,mix_line,hu,zero_smul,add_zero,hX]

theorem choose_free (hq : ∃ w, q = 2^w) (B : Finset K) (r : ℕ)
    (hb : ∀ j < r, 2^j < B.card) :
    ∃ S : Fin r → K, (∀ j, S j ∈ B) ∧ Free G S := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0,fun j ↦ Fin.elim0 j,?_⟩
    exact fun _ ↦ ⟨0,fun j ↦ Fin.elim0 j⟩
  | succ r ih =>
    obtain ⟨S,hS,hf⟩ := ih (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj))
    let W := fun j ↦ (binaryEmbed (S j) : Fin n → R)
    have h : ¬ B ⊆ Finset.univ.filter (deficient W) := fun hn ↦
      (hb r (Nat.lt_succ_self _)).not_ge ((Finset.card_le_card hn).trans (deficient_card hq W))
    obtain ⟨s,hs,hn⟩ := Finset.not_subset.mp h
    refine ⟨Fin.cons s S,?_,extend hf s (q := q) (by simpa [W] using hn)⟩
    intro j
    cases j using Fin.cases <;> simp [hs,hS]

end

/-! ## A single index bound for all binary sums of rows -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G]
local notation "K" => Bits n
local notation "Table" => Fin n → G

variable [Finite G] (H : AddSubgroup (Fin n → G))

def fibre (s : K) : AddSubgroup G := H.map (mix s)

theorem joint_bound {r : ℕ} {S : Fin r → K} (h : Free G S) :
    ∏ i, (fibre H (S i)).index ≤ H.index := by
  choose rep hrep using (QuotientAddGroup.mk_surjective (s := H))
  let F : (Table) ⧸ H → ∀ i, G ⧸ fibre H (S i) :=
    fun u i ↦ QuotientAddGroup.mk (mix (S i) (rep u))
  have hs : Function.Surjective F := by
    intro y
    choose z hz using fun i ↦ QuotientAddGroup.mk_surjective (y i)
    obtain ⟨X,hX⟩ := h z
    refine ⟨QuotientAddGroup.mk X,funext fun i ↦ ?_⟩
    unfold F
    rw [← hz i,← hX,QuotientAddGroup.eq_iff_sub_mem,← map_sub]
    exact AddSubgroup.mem_map.mpr ⟨_,QuotientAddGroup.eq_iff_sub_mem.mp
      (hrep (QuotientAddGroup.mk X)),rfl⟩
  simpa only [AddSubgroup.index_eq_card,Nat.card_pi] using Nat.card_le_card_of_surjective F hs

noncomputable def bad (B : ℕ) : Finset K :=
  Finset.univ.filter fun s ↦ B < (fibre H s).index

variable {q : ℕ} [NeZero q] [Module (ZMod q) G]

theorem few_bad (hq : ∃ w, q = 2^w) {B d : ℕ} (h : H.index ≤ B^(d+1)) :
    (bad H B).card ≤ 2^d := by
  by_contra! hb
  obtain ⟨S,hS,hf⟩ := choose_free (G := G) hq (bad H B) (d+1) fun j hj ↦
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hb
  have hl : (B+1)^(d+1) ≤ ∏ i, (fibre H (S i)).index := by
    have hl := Finset.prod_le_prod (s := Finset.univ) (f := fun _ ↦ B+1)
      (g := fun i ↦ (fibre H (S i)).index) (fun i _ ↦ (Finset.mem_filter.mp (hS i)).2)
    simpa using hl
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self B) (Nat.succ_ne_zero d)).not_ge
    (hl.trans ((joint_bound H hf).trans h))

end

/-! ## Hitting a coset of small index -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G]
local notation "K" => Bits n

variable [Fintype G] (H : AddSubgroup (Fin n → G)) (B : ℕ) (x : Bits n → G)

theorem hit (L : AddSubgroup G) (v : G) (hi : L.index ≤ B) :
    (B : ℝ)⁻¹ ≤ 𝔼 z : G, if v - z ∈ L then (1 : ℝ) else 0 := by
  have h : (Nat.card L : ℝ) * B ≥ Nat.card G := by
    exact_mod_cast (show Nat.card L * B ≥ Nat.card G from
      calc
        Nat.card G = L.index * Nat.card L := L.index_mul_card.symm
        _ ≤ B * Nat.card L := Nat.mul_le_mul_right _ hi
        _ = _ := mul_comm _ _)
  have hg : 0 < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos
  have hb : 0 < (B : ℝ) := pos_of_mul_pos_right (hg.trans_le h) (by positivity)
  rw [Fintype.expect_equiv (Equiv.subLeft v) (fun z ↦ if v - z ∈ L then (1 : ℝ) else 0)
    (fun u ↦ if u ∈ L then (1 : ℝ) else 0)
    (fun _ ↦ rfl),Finset.expect_eq_sum_div_card,Finset.sum_boole,Finset.card_univ,
    ← Fintype.card_subtype,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  rw [← one_div,div_le_div_iff₀ hb hg,one_mul]
  exact h

noncomputable def miss (s : K) (z : G) : ℝ :=
  if (fibre H s).index ≤ B then 1 - (if x s - z ∈ fibre H s then 1 else 0) else 0

omit [Fintype G] in
theorem miss_nonneg (s : K) (z : G) : 0 ≤ miss H B x s z := by
  unfold miss
  split_ifs <;> norm_num

theorem miss_le (hp : 0 < B) (s : K) :
    (𝔼 z, miss H B x s z) ≤ 1 - (B : ℝ)⁻¹ := by
  unfold miss
  by_cases h : (fibre H s).index ≤ B
  · simp only [ite_eq_left h,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    exact sub_le_sub_left (hit B _ _ h) _
  simp only [ite_eq_right h,Finset.expect_const Finset.univ_nonempty]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))

end

/-! ## One list for all the secret-dependent cosets -/

section

variable {n : ℕ} {G : Type} [AddCommGroup G]
local notation "K" => Bits n

variable [Fintype G] (H : AddSubgroup (Fin n → G)) (B : ℕ) (x : Bits n → G)

theorem shrink (hp : 0 < B) (m : ℕ) :
    ∃ z : Fin m → G, (∑ s : K, ∏ i, miss H B x s (z i)) ≤
      (2:ℝ)^n * (1 - (B:ℝ)⁻¹)^m := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [Bits]
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    let a := fun s ↦ ∏ i, miss H B x s (z i)
    let g := fun t ↦ ∑ s, miss H B x s t * a s
    obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    refine ⟨Fin.cons t z,?_⟩
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,pow_succ,← mul_assoc]
    have hr : 0 ≤ 1 - (B:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
    refine le_trans (b := 𝔼 u, g u) (Finset.le_expect Finset.univ_nonempty ht) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hr)
    unfold g
    rw [Finset.expect_sum_comm,Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← Finset.expect_mul,mul_comm (∏ i, _)]
    exact mul_le_mul_of_nonneg_right (miss_le H B x hp s)
      (Finset.prod_nonneg fun _ _ ↦ miss_nonneg _ _ _ _ _)

theorem cover (k : ℕ) (L : AddSubgroup (Fin (dimension k) → G)) (hp : 0 < B)
    (a : Bits (dimension k) → G) :
    ∃ (z : Fin (B*(dimension k+1)) → G) (j : Bits (dimension k) → Fin (B*(dimension k+1))),
      ∀ s, s ∉ bad L B → a s - z (j s) ∈ fibre L s := by
  obtain ⟨z,hz⟩ := shrink L B a hp (B*(dimension k+1))
  have hs (s : Bits (dimension k)) :
      ∃ i, s ∉ bad L B → a s - z i ∈ fibre L s := by
    by_cases hb : s ∈ bad L B
    · exact ⟨⟨0,by positivity⟩,fun h ↦ (h hb).elim⟩
    have hi : (fibre L s).index ≤ B := le_of_not_gt fun h ↦
      hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    by_contra! h
    have he (i) : miss L B a s (z i) = 1 := by simp [miss,hi,(h i).2]
    have hu := Finset.single_le_sum (f := fun u ↦ ∏ i, miss L B a u (z i))
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ miss_nonneg _ _ _ _ _) (Finset.mem_univ s)
    rw [show (∏ i, miss L B a s (z i)) = 1 by simp [he]] at hu
    exact (Correction.Worst.decay k B hp).not_ge (hu.trans hz)
  choose j hj using hs
  exact ⟨z,j,hj⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeJoint
