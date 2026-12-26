import FormalProof4FHE.LWE.GSWOneCircularNativeMomentLevel

/-! # High moments of weighted binary subset sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
open Prediction
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)

section

variable {n r t : ℕ}
variable {I : Type} [Fintype I]
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "A" => Fin n → I → Bool
local notation "sz" => Fintype.card I

omit [Fintype G] in
theorem shift_row (T : Rows) (c : ℕ) (x : A) (i : Fin n) (z : G) :
    image (T + Pi.single i z) c x = image T c x + weight c x i • z := by
  simp only [image,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem zero_row (hG : Covers r G) (c : ℕ) (x : A)
    (f : G → ℝ) (hf : Balanced r f) (i : Fin n) (hi : weight c x i ≠ 0)
    (hb : (weight c x i).natAbs ≤ 2^r) : (𝔼 T : Rows, f (image T c x)) = 0 := by
  have he (y : G) : (𝔼 T : Rows, f (image T c x)) =
      𝔼 T : Rows, f (image T c x + (2^r:ℕ) • y) := by
    obtain ⟨z,hz⟩ := hG _ hi hb y
    symm
    apply Fintype.expect_equiv (Equiv.addRight (Pi.single i z))
    intro T
    rw [Equiv.coe_addRight,shift_row,hz]
  conv_lhs => rw [← Finset.expect_const (s := Finset.univ (α := G))
    Finset.univ_nonempty (𝔼 T : Rows, f (image T c x))]
  calc
    _ = 𝔼 y : G, 𝔼 T : Rows, f (image T c x + (2^r:ℕ) • y) :=
      Finset.expect_congr rfl (fun y _ ↦ he y)
    _ = 0 := by
      rw [Finset.expect_comm]
      unfold NativeCube.Balanced at hf
      simp only [hf,Finset.expect_const Finset.univ_nonempty]

theorem base_level (hG : Covers r G) (c a : ℕ) (hc : c ≤ sz) (ha : 0 < a)
    (hs : sz = (2^a)^2) (hr : sz ≤ 2^r) (F : (A) → G → ℝ)
    (hf : ∀ x z, |F x z| ≤ 1) (hb : ∀ x, Balanced r (F x)) :
    (𝔼 T : Rows, mean c F T) ≤ (1/(2:ℝ)^a)^n := by
  simp only [mean]
  rw [Finset.expect_comm]
  refine le_trans (Finset.expect_le_expect fun x _ ↦ ?_) (levels a c ha hs)
  split
  · exact Finset.expect_le Finset.univ_nonempty fun T _ ↦ (le_abs_self _).trans (hf _ _)
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hl := ones_le (x i)
    have hn : weight c x i ≠ 0 := by unfold weight; omega
    exact le_of_eq (zero_row hG c x _ (hb _) i hn (by unfold weight; omega))

theorem iterated (hG : Covers r G) (a : ℕ) (ha : 0 < a) (hr : (2^a)^2 ≤ 2^r)
    (h : ℕ) (hs : 2^h * sz = (2^a)^2) (c : ℕ) (hc : c ≤ sz)
    (F : (A) → G → ℝ) (hf : ∀ x z, |F x z| ≤ 1) (hb : ∀ x, Balanced r (F x)) :
    (𝔼 T : Rows, mean c F T ^ (2^h)) ≤ K^(2^h-1) * (1/(2:ℝ)^a)^n := by
  induction h generalizing I c with
  | zero =>
    rw [pow_zero,one_mul] at hs
    simpa using base_level hG c a hc ha hs (hs.le.trans hr) F hf hb
  | succ h ih =>
    have hj : 2^h * Fintype.card (I ⊕ I) = (2^a)^2 := by
      rw [← hs,Fintype.card_sum,pow_succ]; ring
    have hu := ih hj (Fintype.card I) (by rw [Fintype.card_sum]; omega) (merge F)
      (fun x ↦ auto_bound _ _ (hf _) (hf _))
      (fun x ↦ auto_balanced _ _ (hb _))
    calc
      _ ≤ 𝔼 T : Rows, (K * mean (Fintype.card I) (merge F) T)^(2^h) := by
        apply Finset.expect_le_expect
        intro T _
        rw [pow_succ',pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (square _ _ _) _
      _ = K^(2^h) * (𝔼 T : Rows, mean (Fintype.card I) (merge F) T ^ (2^h)) := by
        simp only [mul_pow,← Finset.mul_expect]
      _ ≤ K^(2^h) * (K^(2^h-1) * (1/(2:ℝ)^a)^n) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by
        rw [← mul_assoc,← pow_add,pow_succ 2 h,show 2^h+(2^h-1) = 2^h*2-1 from by
          have : 0 < 2^h := by positivity
          omega]

def singletonRow : Bits n ≃ (Fin n → Unit → Bool) where
  toFun x i _ := x i
  invFun x i := x i ()
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype G] in
theorem image_singleton (T : Rows) (x : Bits n) :
    image T 0 (singletonRow x) = -binarySubsetSum T x := by
  unfold image binarySubsetSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [weight,ones,singletonRow,h]

theorem moment (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (f : Bits n → G → ℝ) (hf : ∀ x z, |f x z| ≤ 1)
    (hb : ∀ x, Balanced (2*a) (f x)) :
    (𝔼 T : Rows, (𝔼 x, f x (-binarySubsetSum T x)) ^ (2^(2*a))) ≤
      K^(2^(2*a)-1) * (1/(2:ℝ)^a)^n := by
  let F := fun x : Fin n → Unit → Bool ↦ f (singletonRow.symm x)
  have he : (2:ℕ)^(2*a) = (2^a)^2 := by rw [mul_comm 2 a,pow_mul]
  refine le_trans ?_ (iterated hG a ha he.ge (2*a) (by rw [Fintype.card_unit,mul_one,he])
    0 (Nat.zero_le _) F (fun _ ↦ hf _) (fun _ ↦ hb _))
  apply le_of_eq
  apply Finset.expect_congr rfl
  intro T _
  apply congrArg (· ^ (2^(2*a)))
  have hu := Fintype.expect_equiv singletonRow
    (fun x ↦ f x (-binarySubsetSum T x)) (fun w ↦ F w (image T 0 w)) (by
      intro x
      rw [image_singleton]
      rfl)
  rw [hu]
  unfold mean
  exact expect_same

open NativeBias (sampleAt table_add)
open NativeCube (PullsBack)
variable {m : ℕ} {ι : Bits n → Bits m}
local notation "AllRows" => Fin m → G

theorem restricted (a : ℕ) (ha : 0 < a) (hG : Covers (2*a) G)
    (hι : PullsBack G ι) (f : G → ℝ) (hf : ∀ z, |f z| ≤ 1)
    (hb : Balanced (2*a) f) (W : Bits m → ℝ) (hw : ∀ s, |W s| ≤ 1) :
    (𝔼 T : AllRows, 𝔼 z, (𝔼 x, sampleAt f T z (ι x) * W (ι x)) ^ (2^(2*a))) ≤
      K^(2^(2*a)-1) * (1/(2:ℝ)^a)^n := by
  let V := fun (T : AllRows) z (x : Bits n) (y : G) ↦
    f (z - binarySubsetSum T (ι x) + y) * W (ι x)
  let H := fun (T : AllRows) z (U : Rows) ↦
    (𝔼 x, V T z x (-binarySubsetSum U x)) ^ (2^(2*a))
  have he (U : Rows) : (𝔼 T : AllRows, 𝔼 z, H T z U) =
      𝔼 T : AllRows, 𝔼 z, (𝔼 x, sampleAt f T z (ι x) * W (ι x)) ^ (2^(2*a)) := by
    obtain ⟨Δ,c,hc⟩ := hι U
    apply Fintype.expect_equiv (Equiv.addRight Δ)
    intro T
    apply Fintype.expect_equiv (Equiv.addRight c)
    intro z
    apply congrArg (· ^ (2^(2*a)))
    apply Finset.expect_congr rfl
    intro x _
    simp only [Equiv.coe_addRight,V,sampleAt,table_add,hc]
    rw [show z+c - (binarySubsetSum T (ι x) + (binarySubsetSum U x+c)) =
      z - binarySubsetSum T (ι x) + -binarySubsetSum U x from by abel]
  have hu (T : AllRows) (z : G) :
      (𝔼 U : Rows, H T z U) ≤ K^(2^(2*a)-1) * (1/(2:ℝ)^a)^n := by
    apply moment a ha hG (V T z)
    · intro x y
      unfold V
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (hf _)
    intro x y
    unfold V
    rw [← Finset.expect_mul]
    simp only [← add_assoc,hb _,zero_mul]
  refine le_trans (b := 𝔼 U : Rows, 𝔼 T : AllRows, 𝔼 z, H T z U) ?_ ?_
  · simp only [he,Finset.expect_const Finset.univ_nonempty,le_refl]
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦ hu T z

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
