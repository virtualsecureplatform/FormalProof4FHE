import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyShift

/-! # Uniform resampling within a fiber -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

variable {α β γ δ : Type} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem square_mean {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    (𝔼 x ∈ s, f x)^2 ≤ 𝔼 x ∈ s, (f x)^2 := by
  let m := 𝔼 x ∈ s, f x
  have hh := Finset.expect_nonneg (s := s) (fun x _ ↦ sq_nonneg (f x - m))
  simp only [sub_sq,Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.expect_mul,
    ← Finset.mul_expect,Finset.expect_const hs] at hh
  unfold m at hh
  linarith only [hh]

noncomputable def fiber (g : α → γ) (t : γ) := Finset.univ.filter fun y ↦ g y = t

theorem has_point (g : α → γ) (x : α) : (fiber g (g x)).Nonempty :=
  ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

noncomputable def resample (g : α → γ) (f : α → α → ℝ) :=
  𝔼 x, 𝔼 y ∈ fiber g (g x), f x y

theorem resample_le {f h : α → α → ℝ} {g : α → γ}
    (hh : ∀ x y, g x = g y → f x y ≤ h x y) : resample g f ≤ resample g h := by
  refine Finset.expect_le_expect fun x _ ↦ Finset.expect_le_expect fun y hy ↦ ?_
  exact hh x y (Finset.mem_filter.mp hy).2.symm

theorem resample_const [Nonempty α] (g : α → γ) (a : ℝ) :
    resample g (fun _ _ ↦ a) = a := by
  unfold resample
  simp only [Finset.expect_const (has_point g _),Finset.expect_const Finset.univ_nonempty]

theorem resample_first (g : α → γ) (f : α → ℝ) :
    resample g (fun x _ ↦ f x) = 𝔼 x, f x := by
  exact Finset.expect_congr rfl fun x _ ↦ Finset.expect_const (has_point g x) _

theorem resample_add (g : α → γ) (f h : α → α → ℝ) :
    resample g (fun x y ↦ f x y + h x y) = resample g f + resample g h := by
  simp only [resample,Finset.expect_add_distrib]

theorem resample_square [Nonempty α] (g : α → γ) (f : α → α → ℝ) :
    (resample g f)^2 ≤ resample g (fun x y ↦ (f x y)^2) := by
  refine (square_mean Finset.univ_nonempty _).trans ?_
  exact Finset.expect_le_expect (fun x _ ↦ square_mean (has_point g x) _)

theorem resample_comm (g : α → γ) (f : α → α → β → ℝ) :
    resample g (fun x y ↦ 𝔼 z, f x y z) = 𝔼 z, resample g (fun x y ↦ f x y z) := by
  unfold resample
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun _ _ ↦ Finset.expect_comm _ _ _)
noncomputable def conditionalMean (g : α → γ) (f : α → ℝ) (x : α) :=
  𝔼 y ∈ fiber g (g x), f y

variable [Fintype γ]

theorem condition_mul (g : α → γ) (f : α → ℝ) (h : γ → ℝ) :
    (𝔼 x, conditionalMean g f x * h (g x)) = 𝔼 x, f x * h (g x) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ g,← Finset.sum_fiberwise Finset.univ g
    (fun x ↦ f x * h (g x))]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ x ∈ fiber g t, _) = ∑ x ∈ fiber g t, _
  calc
    _ = ∑ _ ∈ fiber g t, (𝔼 y ∈ fiber g t, f y) * h t := by
      exact Finset.sum_congr rfl fun x hx ↦ by rw [conditionalMean,(Finset.mem_filter.mp hx).2]
    _ = (∑ x ∈ fiber g t, f x) * h t := by
      by_cases ha : (fiber g t).Nonempty
      · rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,Finset.expect_eq_sum_div_card,
          mul_div_cancel₀ _ (by exact_mod_cast ha.card_pos.ne')]
      simp [Finset.not_nonempty_iff_eq_empty.mp ha]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

theorem resample_product [Nonempty α] (g : α → γ) (f : α → ℝ) :
    (𝔼 x, f x)^2 ≤ resample g (fun x y ↦ f x * f y) := by
  have he : (𝔼 x, conditionalMean g f x) = 𝔼 x, f x := by
    simpa only [mul_one] using condition_mul g f (fun _ ↦ 1)
  rw [← he]
  refine (square_mean Finset.univ_nonempty _).trans_eq ?_
  simp only [sq,resample,← Finset.mul_expect]
  exact condition_mul g f (fun t ↦ 𝔼 y ∈ fiber g t, f y)

/-- Any relation with few choices in its second argument is unlikely
after conditional resampling. Each fiber costs at most one copy of
the bound on the number of choices. -/
theorem resample_few [Nonempty α] (g : α → γ) (P : α → α → Prop) (b : ℕ)
    (hp : ∀ x, (Finset.univ.filter (P x)).card ≤ b) :
    resample g (fun x y ↦ flag (P x y)) ≤ ((Fintype.card γ : ℝ) * b) / Fintype.card α := by
  unfold resample
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_fiberwise Finset.univ g,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t _
  change (∑ x ∈ fiber g t, _) ≤ (b:ℝ)
  by_cases ha : (fiber g t).Nonempty
  · calc
      _ ≤ ∑ _ ∈ fiber g t, (b:ℝ) / (fiber g t).card := by
        apply Finset.sum_le_sum
        intro x hx
        rw [(Finset.mem_filter.mp hx).2,Finset.expect_eq_sum_div_card]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        simp only [flag,Finset.sum_boole]
        exact Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_univ _))).trans (hp x))
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast ha.card_pos.ne')]
  simp [Finset.not_nonempty_iff_eq_empty.mp ha]

end

/-! ## Four simultaneous successes with a common projection -/

section

variable {α β γ δ : Type} [Fintype α] [Fintype β]
variable (g : α → γ) (h : β → δ)
noncomputable def grid (T : α → α → β → β → ℝ) :=
  resample g (fun x x' ↦ resample h (T x x'))

theorem grid_mono {S T : α → α → β → β → ℝ}
    (ht : ∀ x x' y y', g x = g x' → h y = h y' → S x x' y y' ≤ T x x' y y') :
    grid g h S ≤ grid g h T :=
  resample_le fun x x' hx ↦ resample_le fun y y' hy ↦ ht x x' y y' hx hy

theorem grid_first (f : α → β → ℝ) :
    grid g h (fun x _ y _ ↦ f x y) = 𝔼 x, 𝔼 y, f x y := by
  simp only [grid,resample_first]

theorem grid_add (S T : α → α → β → β → ℝ) :
    grid g h (fun x x' y y' ↦ S x x' y y' + T x x' y y') = grid g h S + grid g h T := by
  simp only [grid,resample_add]

variable [Fintype γ] [Fintype δ] [Nonempty α] [Nonempty β]

theorem fourth (f : α → β → ℝ) :
    (𝔼 x, 𝔼 y, f x y)^4 ≤
      grid g h (fun x x' y y' ↦ (f x y * f x' y) * (f x y' * f x' y')) := by
  have ha : (𝔼 x, 𝔼 y, f x y)^2 ≤ resample g (fun x x' ↦ 𝔼 y, f x y * f x' y) := by
    rw [Finset.expect_comm,resample_comm]
    refine (square_mean Finset.univ_nonempty _).trans (Finset.expect_le_expect fun y _ ↦ ?_)
    exact resample_product g fun x ↦ f x y
  rw [show 4 = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans ((resample_square g _).trans ?_)
  exact resample_le fun x x' _ ↦ resample_product h fun y ↦ f x y * f x' y

noncomputable def full (P : α → β → Prop) (L : α → α → Prop) (R : β → β → Prop)
    (x x' : α) (y y' : β) :=
  flag (P x y ∧ P x' y ∧ P x y' ∧ P x' y' ∧ ¬ L x x' ∧ ¬ R y y')

omit [Fintype γ] [Fintype δ] [Nonempty α] [Nonempty β] in
theorem grid_upper (P : α → β → Prop) (L : α → α → Prop) (R : β → β → Prop) :
    grid g h (full P L R) ≤ 𝔼 x, 𝔼 y, flag (P x y) := by
  rw [← grid_first g h]
  apply grid_mono
  intro x x' y y' _ _
  unfold full flag
  split_ifs <;> norm_num
  tauto

theorem grid_lower (P : α → β → Prop) (L : α → α → Prop) (R : β → β → Prop)
    (a b : ℕ) (hl : ∀ x, (Finset.univ.filter (L x)).card ≤ a)
    (hr : ∀ y, (Finset.univ.filter (R y)).card ≤ b) :
    (𝔼 x, 𝔼 y, flag (P x y))^4 ≤ grid g h (full P L R) +
      ((Fintype.card γ : ℝ) * a / Fintype.card α + (Fintype.card δ : ℝ) * b / Fintype.card β) := by
  have ht := fourth g h (fun x y ↦ flag (P x y))
  let L' := fun x x' (_ _ : β) ↦ flag (L x x')
  let R' := fun (_ _ : α) y y' ↦ flag (R y y')
  have he : grid g h L' = resample g (fun x x' ↦ flag (L x x')) := by
    simp only [grid,L',resample_const]
  have hf : grid g h R' = resample h (fun y y' ↦ flag (R y y')) := by
    unfold grid R'
    exact resample_const g (resample h (fun y y' ↦ flag (R y y')))
  refine ht.trans (le_trans (b := grid g h (full P L R) + (grid g h L' + grid g h R')) ?_
    (add_le_add le_rfl (add_le_add
      (he.le.trans (resample_few g L a hl)) (hf.le.trans (resample_few h R b hr)))))
  rw [← grid_add,← grid_add]
  refine grid_mono g h fun x x' y y' _ _ ↦ ?_
  have hn (A : Prop) : 0 ≤ flag A := by unfold flag; split <;> norm_num
  have hu (A : Prop) : flag A ≤ 1 := by unfold flag; split <;> norm_num
  have hm {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hz : y ≤ 1) : x*y ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hy).trans (by simpa only [one_mul] using hz)
  have hb : (flag (P x y) * flag (P x' y)) * (flag (P x y') * flag (P x' y')) ≤ 1 :=
    hm (hm (hu _) (hn _) (hu _)) (mul_nonneg (hn _) (hn _))
      (hm (hu _) (hn _) (hu _))
  unfold L' R' full
  by_cases hi : L x x'
  · simp only [show flag (L x x') = 1 by simp [flag,hi]]
    exact hb.trans ((le_add_of_nonneg_right (hn _)).trans (le_add_of_nonneg_left (hn _)))
  by_cases hj : R y y'
  · simp only [show flag (R y y') = 1 by simp [flag,hj]]
    exact hb.trans ((le_add_of_nonneg_left (hn _)).trans (le_add_of_nonneg_left (hn _)))
  have ha (A B : Prop) : flag (A ∧ B) = flag A * flag B := by
    by_cases hA : A <;> by_cases hB : B <;> simp [flag,hA,hB]
  simp only [hi,hj,not_false_eq_true,and_self,and_true,ha,show flag False = 0 by simp [flag],
    add_zero,mul_assoc,le_refl]

end

/-! ## Two independently resampled parts of the native secret -/

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k

open LeftoverHash (binarySubsetSum)
abbrev blockDim (j : ℕ) := (j+1)^5
abbrev Half (j : ℕ) := Bits (blockDim j)
abbrev Split (j : ℕ) :=
  (Fin (blockDim j) ⊕ Fin (blockDim j)) ≃ Fin (dimension j)

variable (π : Split k)

noncomputable def defaultSplit (j : ℕ) : Split j :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,dim_formula,two_mul,blockDim])

def assemble : (Half k × Half k) ≃ Bits N :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (π.arrowCongr (Equiv.refl Bool))

def firstImage (C : Projection k) (x : Half k) : Image k :=
  binarySubsetSum (fun a ↦ C (π (.inl a))) x

def secondImage (C : Projection k) (y : Half k) : Image k :=
  binarySubsetSum (fun a ↦ C (π (.inr a))) y

theorem split_sum (C : Projection k) (x y : Half k) :
    binaryEmbed (assemble k π (x,y)) ᵥ* C = firstImage k π C x + secondImage k π C y := by
  funext i
  simp only [vecMul,dotProduct,Pi.add_apply,firstImage,secondImage,binarySubsetSum,
    Finset.sum_apply,ite_apply,Pi.zero_apply]
  rw [← π.sum_comp,Fintype.sum_sum_type]
  simp [binaryEmbed,assemble,ite_mul]

theorem shared (C : Projection k) {x x' y y' : Half k}
    (hx : firstImage k π C x = firstImage k π C x')
    (hy : secondImage k π C y = secondImage k π C y') :
    binaryEmbed (assemble k π (x,y)) ᵥ* C = binaryEmbed (assemble k π (x',y')) ᵥ* C := by
  rw [split_sum,split_sum,hx,hy]

def allowance (j : ℕ) :=
  2 ^ (blockDim j - (width (atRoot j) * dimension (atRoot j) + j))

def SmallSet (j : ℕ) (P : Half j → Half j → Prop) :=
  ∀ x, (Finset.univ.filter (P x)).card ≤ allowance j

theorem equality_small : SmallSet k Eq := by
  suffices ∀ P : Half k → Half k → Prop, (∀ x y, P x y → y = x) → SmallSet k P from
    this Eq (fun _ _ he ↦ he.symm)
  intro P hp x
  apply le_trans (b := ({x} : Finset (Half k)).card)
  · apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_filter] at hy
    exact Finset.mem_singleton.mpr (hp x y hy.2)
  rw [Finset.card_singleton]
  unfold allowance
  exact Nat.one_le_two_pow

noncomputable def repeatLoss (j : ℕ) : ℝ :=
  (Fintype.card (Image j) : ℝ) * allowance j / Fintype.card (Half j)

theorem repeat_small : negligible (fun j ↦ ENNReal.ofReal (repeatLoss j)) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [half_space] with j hj
  have hb : (modulus (atRoot j) ^ dimension (atRoot j):ℕ) * allowance j * 2^j ≤ 2^blockDim j := by
    rw [show modulus (atRoot j) = 2^width (atRoot j) by unfold modulus; rfl,← pow_mul,
      allowance,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold blockDim
    omega
  apply ENNReal.ofReal_le_ofReal
  rw [repeatLoss,div_pow,one_pow,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  simp only [Image,Half,Bits,Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_bool]
  exact_mod_cast hb

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
