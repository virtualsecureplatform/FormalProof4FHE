import FormalProof4FHE.LWE.GSWOneCircularNativeOrientationSecurity

/-! # Repeated squaring and bounds on the levels of a Boolean cube -/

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
local notation "B" => Fin n → (I ⊕ I) → Bool
local notation "sz" => Fintype.card I

def ones (x : I → Bool) : ℕ := ∑ i, if x i then 1 else 0

theorem ones_le (x : I → Bool) : ones x ≤ sz := by
  simp only [ones,Finset.sum_boole,Nat.cast_id]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

theorem level_card (m : ℕ) :
    (Finset.univ.filter (fun x : I → Bool ↦ ones x = m)).card ≤ (Fintype.card I).choose m := by
  let supp := fun x : I → Bool ↦ Finset.univ.filter (fun i ↦ x i)
  have hm (x : I → Bool) : (supp x).card = ones x := by simp [supp,ones,Finset.sum_boole]
  have hi : Function.Injective supp := by
    intro x y h
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa [supp] using (show i ∈ supp x ↔ i ∈ supp y from by rw [h])
  rw [← Finset.card_univ (α := I),← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn supp _ hi.injOn
  intro x hx
  exact Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(hm x).trans (Finset.mem_filter.mp hx).2⟩

theorem central_bound (m : ℕ) :
    (2*m+1) * (Nat.centralBinom m)^2 ≤ (4^m)^2 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
    calc
      _ = (2*m+3) * ((m+1) * Nat.centralBinom (m+1))^2 := by ring
      _ = (2*m+3) * 4 * (2*m+1) * ((2*m+1) * (Nat.centralBinom m)^2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((m+1)^2 * 16) * (4^m)^2 := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by rw [pow_succ]; ring

theorem level_mean (a m : ℕ) (ha : 0 < a) (he : sz = (2^a)^2) :
    (𝔼 x : I → Bool, if ones x = m then (1:ℝ) else 0) ≤ 1/(2:ℝ)^a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let z := 2^b * 2^(b+1)
  have hh : sz = 2*z := by unfold z; rw [he,pow_succ 2 b]; ring
  have h₁ : 2^(b+1) * (Nat.centralBinom z) ≤ 2^sz := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (Nat.zero_le _)
    rw [mul_pow,← he,hh,pow_mul,show (2:ℕ)^2 = 4 by decide]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (central_bound z)
  have h₂ := (level_card (I := I) m).trans
    (show (Fintype.card I).choose m ≤ Nat.centralBinom z from by
      rw [hh]; exact Nat.choose_le_centralBinom _ _)
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,Fintype.card_fun]
  simp only [Fintype.card_bool]
  rw [mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left _ h₂).trans h₁

theorem levels (a m : ℕ) (ha : 0 < a) (he : sz = (2^a)^2) :
    (𝔼 x : A, if ∀ i, ones (x i) = m then (1:ℝ) else 0) ≤ (1/(2:ℝ)^a)^n := by
  let F := fun _ : Fin n ↦ fun u : I → Bool ↦ if ones u = m then (1:ℝ) else 0
  have hp (x : A) : (if ∀ i, ones (x i) = m then (1:ℝ) else 0) =
      ∏ i, F i (x i) := by
    by_cases h : ∀ i, ones (x i) = m
    · simp [F,h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F,hi])).symm
  simp only [hp]
  have h₀ : 0 ≤ 𝔼 x : I → Bool, (if ones x = m then (1:ℝ) else 0) := by
    exact Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num
  refine le_trans ?_ (pow_le_pow_left₀ h₀ (level_mean a m ha he) n)
  rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum F]
  simp only [F,Fintype.expect_eq_sum_div_card]
  simp [div_pow]

def pair : (A) × (A) ≃ (B) where
  toFun p i := Sum.elim (p.1 i) (fun j ↦ !(p.2 i j))
  invFun z := (fun i j ↦ z i (.inl j),fun i j ↦ !(z i (.inr j)))
  left_inv := by intro p; simp
  right_inv := by
    intro z
    funext i j
    cases j <;> simp

theorem ones_pair (x y : A) (i : Fin n) :
    ones (pair (x,y) i) + ones (y i) = ones (x i) + sz := by
  unfold ones
  rw [Fintype.sum_sum_type,add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← Finset.sum_add_distrib]
  convert Finset.sum_const (s := Finset.univ (α := I)) (1:ℕ) using 1
  · apply Finset.sum_congr rfl
    intro j _
    cases h : y i j <;> simp [pair,h]
  · simp

def weight (c : ℕ) (x : A) (i : Fin n) : ℤ := (c:ℤ) - ones (x i)

def image (T : Rows) (c : ℕ) (x : A) : G := ∑ i, weight c x i • T i

omit [Fintype G] in
theorem image_pair (T : Rows) (c : ℕ) (x y : A) :
    image T sz (pair (x,y)) = image T c x - image T c y := by
  unfold image
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul]
  exact congrArg (fun z : ℤ ↦ z • T i) (by unfold weight; have := ones_pair x y i; omega)

noncomputable def auto (f g : G → ℝ) (a : G) := 𝔼 z, f (a+z) * g z

theorem auto_bound (f g : G → ℝ) (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1)
    (a : G) : |auto f g a| ≤ 1 := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _)

theorem auto_balanced (f g : G → ℝ) (hf : Balanced r f) :
    Balanced r (auto f g) := by
  intro y
  simp only [auto]
  rw [Finset.expect_comm]
  have he (z a : G) : y + (2^r:ℕ) • a + z = y+z + (2^r:ℕ) • a := add_right_comm _ _ _
  unfold NativeCube.Balanced at hf
  simp only [he,← Finset.expect_mul,hf,zero_mul,Finset.expect_const Finset.univ_nonempty]

noncomputable def merge (F : (A) → G → ℝ) (w : B) : G → ℝ :=
  auto (F (pair.symm w).1) (F (pair.symm w).2)

noncomputable def mean (c : ℕ) (F : (A) → G → ℝ) (T : Rows) :=
  𝔼 x, F x (image T c x)

theorem expect_same {X : Type} {d e : Fintype X} {f : X → ℝ} :
    (𝔼 x ∈ @Finset.univ X d, f x) = 𝔼 x ∈ @Finset.univ X e, f x := by
  rw [Subsingleton.elim d e]

theorem square (c : ℕ) (F : (A) → G → ℝ) (T : Rows) :
    mean c F T ^ 2 ≤ K * mean sz (merge F) T := by
  let V := fun z ↦ 𝔼 x, F x (image T c x + z)
  have he : (𝔼 z, V z ^ 2) = mean sz (merge F) T := by
    have hp := Fintype.expect_equiv (pair (I := I) (n := n))
      (fun p ↦ auto (F p.1) (F p.2) (image T c p.1 - image T c p.2))
      (fun w ↦ merge F w (image T sz w)) (by
        rintro ⟨x,y⟩
        simp only [merge,Equiv.symm_apply_apply,image_pair _ c])
    rw [← Finset.univ_product_univ,Finset.expect_product] at hp
    have hu : (𝔼 w : B, merge F w (image T sz w)) = mean sz (merge F) T := by
      unfold mean
      exact expect_same
    rw [← hu,← hp]
    simp only [V,sq,Finset.expect_mul,Finset.mul_expect]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    apply Fintype.expect_equiv (Equiv.addLeft (image T c y))
    intro z
    rw [Equiv.coe_addLeft,show image T c x - image T c y + (image T c y + z) =
      image T c x + z from by abel]
    exact mul_comm _ _
  rw [← he,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity : K ≠ 0)]
  have h₀ : mean c F T = V 0 := by simp [mean,V]
  rw [h₀]
  exact Finset.single_le_sum (f := fun z ↦ V z ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

/-- Multiplication by a nonzero coefficient of bounded magnitude reaches
every multiple of 2^r in a finite group of exponent a power of two. -/
def Covers (r : ℕ) (G : Type) [AddCommGroup G] :=
  ∀ b : ℤ, b ≠ 0 → b.natAbs ≤ 2^r → ∀ y : G, ∃ z : G, b • z = (2^r:ℕ) • y

omit [Fintype G] in
theorem of_exponent (q : ℕ) (hq : ∀ x : G, (2^q : ℕ) • x = 0) :
    Covers r G := by
  intro b hb hl y
  let v : ℤ := ↑(2^q : ℕ)
  have hd : Int.gcd b v ∣ 2^q := by
    simpa only [v,Int.gcd,Int.natAbs_natCast] using Nat.gcd_dvd_right b.natAbs v.natAbs
  have hg : Int.gcd b v ∣ 2^r := by
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hh := (Int.gcd_le_natAbs_left v hb).trans hl
    rw [hu] at hh ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)
  obtain ⟨c,hc⟩ := hg
  have hv : v • (Int.gcdB b v • c • y) = 0 := by
    rw [show v = ↑(2^q : ℕ) from rfl, Nat.cast_smul_eq_nsmul ℤ,hq]
  refine ⟨Int.gcdA b v • c • y,?_⟩
  calc
    _ = (Int.gcd b v) • c • y := by
      rw [← Nat.cast_smul_eq_nsmul ℤ (Int.gcd b v),Int.gcd_eq_gcd_ab,add_smul,
        mul_smul,mul_smul,hv,add_zero]
    _ = _ := by rw [← mul_smul,hc]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
