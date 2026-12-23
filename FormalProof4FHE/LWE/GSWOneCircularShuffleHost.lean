import FormalProof4FHE.LWE.GSWOneCircularShuffleRestrict

/-! # Simultaneous control of all interactions inside a quadratic number of rows -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction

variable {d : ℕ} (m r c u : ℕ)

theorem host_cap (A : Groups (d.choose 2)) (hr : 8 ≤ r) (hu : (3*u)^2 ≤ r)
    (hs : A.card ≤ u*r^2) : cap (r^2) r A * (r:ℝ)^r ≤ 1 := by
  classical
  have hp : 0 < r := by omega
  have hm : (matchings r A).card ≤ A.card.choose (2*r) := by
    rw [← Finset.card_powersetCard]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hn : (A.card:ℝ) ≤ ((u:ℝ)*r) * ((2*r : ℕ) : ℝ) := by
    have h : (A.card:ℝ) ≤ (u:ℝ)*r^2 := by exact_mod_cast hs
    push_cast
    nlinarith
  have hx : ((matchings r A).card:ℝ) ≤ ((u:ℝ)*r*3)^(2*r) :=
    (show ((matchings r A).card:ℝ) ≤ (A.card.choose (2*r):ℝ) by exact_mod_cast hm).trans
      (scaled_choose _ _ _ (by positivity) hn)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity :
    (0:ℝ) ≤ (r:ℝ)^r)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ (r:ℝ)^r)).trans ?_
  rw [pow_mul, ← mul_pow, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have h : (3*(u:ℝ))^2 ≤ (r:ℝ) := by exact_mod_cast hu
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (r:ℝ)^3)]

noncomputable def localSum (F : Groups (d.choose 2) → ℝ) :=
  Color.sumOn (filtered r (r^2) m (rounds c) (coeff F))

theorem host_bound (F : Groups (d.choose 2) → ℝ) (hf : ∀ A, |F A| ≤ 1)
    (hm : 0 < m) (hr : 8 ≤ r) (hu : (3*u)^2 ≤ r) (hd : r^2*m + 4*r ≤ d)
    (B : Groups (d.choose 2)) (hs : B.card ≤ u*r^2) :
    |localSum m r c F B| ≤ 1 / ((r:ℝ)^12)^(c*r) * (1/2:ℝ)^r := by
  have hp : 0 < r := by omega
  refine (contract_all r (r^2) m F hf B (by positivity) hm hp (by simp) hd (rounds c)
    B (Finset.Subset.refl B)).trans ?_
  exact power_decay r c _ (by unfold cap; positivity) hr
    (cap_pair r B hr (host_cap r u B hr hu hs))

def induced (U : Groups d) :=
  Finset.univ.filter fun z : Triangle.Index d ↦ withinBlock U z

theorem induced_card (U : Groups d) : (induced U).card ≤ U.card^2 := by
  rw [sq, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn Half.pair
  · exact fun _ h ↦ Finset.mem_product.mpr (Finset.mem_filter.mp h).2
  · intro x _ y _ he
    obtain ⟨i,j,h,rfl⟩ := Triangle.covers x
    obtain ⟨u,v,h',rfl⟩ := Triangle.covers y
    rw [Half.pair_rank, Half.pair_rank, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl

theorem inside_iff (A : Groups (d.choose 2)) (U : Groups d) :
    A ⊆ induced U ↔ vertices A ⊆ U := by
  constructor
  · intro h x hx
    rcases Finset.mem_union.mp hx with h₁ | h₂
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h₁
      exact (Finset.mem_filter.mp (h hz)).2.1
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h₂
      exact (Finset.mem_filter.mp (h hz)).2.2
  · intro h z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)),
      h (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩))⟩

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
