import FormalProof4FHE.LWE.GSWOneCircularNativeDenseDistance

/-! # A fresh GSW comparison with O(log² n) groups -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDense
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeShort (dist ratio price)
open NativeXor (Layout Label roots record code pad actual code_at code_outside anchor parity second)
open NativeBalance (sign sign_xor sign_sq walk part total)

/-! ## The correlation of one group of parity bits -/

section

variable {n b d : ℕ}
local notation "Point" => Option (Fin d)
local notation "Slot" => Fin b × Option (Fin d) × Option (Fin d)
local notation "Seeds" => Fin b → Bits d
variable (ι : Layout n b d)

theorem diag (v : Bits d) (x y : Point) :
    sign (entry v x y) = sign (get v x) * sign (get v y) +
      if x = y then sign (get v x) - 1 else 0 := by
  by_cases h : x = y
  · subst y
    rw [entry,NativeXor.second,ite_eq_left rfl,ite_eq_left rfl,sign_sq]
    change sign (get v x ^^ false) = _
    rw [Bool.xor_false]
    ring
  rw [entry,NativeXor.second,ite_eq_right h,ite_eq_right h,add_zero,sign_xor]

theorem sum_sign (v : Bits d) : ∑ x : Point, sign (get v x) = 1+walk v := by
  rw [Fintype.sum_option]
  rfl

theorem one_group (v : Bits d) :
    ∑ x : Point, ∑ y : Point, sign (entry v x y) = part v := by
  have h (x : Point) :
      (∑ y : Point, sign (entry v x y)) =
        sign (get v x) * (1+walk v) + (sign (get v x)-1) := by
    simp only [diag,Finset.sum_add_distrib,← Finset.mul_sum,sum_sign]
    simp
  simp only [h,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,sum_sign,
    Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,part]
  ring

theorem all_groups (u : Seeds) : (∑ p : Slot, sign (cell u p)) = total u := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact one_group (u i)

theorem exact_total (u : Seeds) :
    ((b*(d+1)^2:ℕ):ℝ) - 2*radius u = total u := by
  have hs (p : Slot) : sign (cell u p) = 1 - 2*↑(if cell u p then 1 else (0:ℕ)) := by
    cases cell u p <;> norm_num [sign]
  rw [← all_groups,radius,changes,Finset.card_filter]
  simp only [hs,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sum,mul_one,sq]

end

/-! ## Security for top responses grouped into O(log² n) blocks -/

section

open NativeLogGroups (blocks axes)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

theorem full_price :
    ∃ J : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ ι : Layout (dimension i) (blocks i) (axes i),
        (𝔼 l, price (fun u ↦ encode ι (l,u)) (dimension (atRoot i))) ≤ J.eval i := by
  obtain ⟨J,hJ⟩ := NativeLogGroups.price_bound
  refine ⟨J,?_⟩
  filter_upwards [hJ] with i hi
  intro ι
  simp only [mean,Finset.expect_const Finset.univ_nonempty]
  exact hi radius (fun u ↦ exact_total u)

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P)
    (h : ∀ᶠ i in atTop, ∃ ι : Layout (dimension i) (blocks i) (axes i), NativeXor.Reads i ι (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨J,hJ⟩ := full_price
  apply NativeLift.secure hl P J f hf
  filter_upwards [hJ,h] with i h₁ h₂
  obtain ⟨ι,hι⟩ := h₂
  exact NativeLift.parity_groups i ι (encode ι) (label_eq ι) _ hι (h₁ ι)

theorem dense_top :
    ∀ᶠ i in atTop, ∃ ι : Layout (dimension i) (blocks i) (axes i),
      ∀ T : Finset (Fin (dimension i)), blocks i < T.card →
        ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ NativeXor.Keep i ι (levelRow i (u,v.succ) (NativeXor.top i)) := by
  filter_upwards [NativeLogGroups.layouts,eventually_ge_atTop 1] with i hi hk
  obtain ⟨ι⟩ := hi
  have hb := NativeLogGroups.side_large (c := 486) (by decide) (dimension i)
  refine ⟨ι,NativeXor.pair_in i ι hk ?_⟩
  rw [blocks,NativeLogGroups.groups]
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDense
