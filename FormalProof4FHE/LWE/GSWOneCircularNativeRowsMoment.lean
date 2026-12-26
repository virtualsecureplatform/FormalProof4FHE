import FormalProof4FHE.LWE.GSWOneCircularNativeAdviceStored

/-! # Conditional moments for a selected block of mask rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRows
open Prediction NativeMoment
open NativeCube (Balanced mean_power)
open NativeBias (sampleAt table_add)
open LeftoverHash (binarySubsetSum)

section

variable {n u w a b : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "π₀" => (Fin u ⊕ Fin w) ≃ Fin n
local notation "Rows" => Fin n → G
local notation "Part" => Fin u → G
local notation "J₀" => (Fin n → G) → G → Bits n → ℝ

def chosen (π : π₀) : Finset (Fin n) :=
  Finset.univ.image (fun i ↦ π (.inl i))

theorem chosen_card (π : π₀) : (chosen π).card = u := by
  have ht : Function.Injective (fun i : Fin u ↦ π (.inl i)) :=
    π.injective.comp Sum.inl_injective
  rw [chosen,Finset.card_image_of_injective _ ht,Finset.card_univ,Fintype.card_fin]

def put (π : π₀) (y : Bits w) (x : Bits u) := NativeSlice.join π (x,y)

theorem outside (π : π₀) (y : Bits w) (x x' : Bits u) (i : Fin n)
    (hi : i ∉ chosen π) : put π y x i = put π y x' i := by
  obtain ⟨j,rfl⟩ := π.surjective i
  cases j with
  | inl t => exact (hi (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)).elim
  | inr t => simp [put,NativeSlice.join]

theorem average (π : π₀) (f : Bits n → ℝ) :
    (𝔼 s, f s) = 𝔼 y, 𝔼 x, f (put π y x) := by
  have he := Fintype.expect_equiv (NativeSlice.join π)
    (fun p ↦ f (NativeSlice.join π p)) f (fun _ ↦ rfl)
  rw [← he,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  rfl

omit [Fintype G] in
def insertRows (π : π₀) (U : Part) : Rows :=
  ∑ i, fun j ↦ if j = π (.inl i) then U i else 0

omit [Fintype G] in
theorem insert_outside (π : π₀) (U : Part) (j : Fin n) (hj : j ∉ chosen π) :
    insertRows π U j = 0 := by
  rw [insertRows,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
  exact fun h ↦ hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)

omit [Fintype G] in
theorem subset (π : π₀) (y : Bits w) (x : Bits u) (U : Part) :
    binarySubsetSum (insertRows π U) (put π y x) = binarySubsetSum U x := by
  rw [insertRows,NativeCube.table_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold binarySubsetSum
  rw [Finset.sum_eq_single (π (.inl i))]
  · simp [put,NativeSlice.join]
  · intro j _ hj
    simp [hj]
  · simp

/-- Only the rows in the selected block are varied. All others and the
reported group element are fixed before the responses are chosen. -/
def Limited {X : Type} (b : ℕ) (F : X → Bits u → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (c : X → I) (V : I → Bits u → ℝ),
    Fintype.card I ≤ 2^b ∧ (∀ i x, |V i x| ≤ 1) ∧ ∀ t x, F t x = V (c t) x

def Responses {X : Type} (b : ℕ) (F : X → Bits u → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → X → Bits u → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Limited b (B i)) ∧
    ∀ t x, F t x = ∑ i, p i * B i t x

theorem Limited.responses {X : Type} {F : X → Bits u → ℝ} (h : Limited b F) :
    Responses b F :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,fun _ ↦ zero_le_one,by simp,fun _ ↦ h,by simp⟩

def Pass (r k : ℕ) (F : (Fin u → G) → Bits u → ℝ) :=
  ∀ f : Bits u → G → ℝ, (∀ x z, |f x z| ≤ 1) → (∀ x, Balanced r (f x)) →
    (Fintype.card G : ℝ) * (𝔼 U : Part, 𝔼 x, f x (-binarySubsetSum U x) * F U x) ≤ (1/2:ℝ)^k

def Restricted (π : π₀) (r k : ℕ) (J : J₀) :=
  ∀ (T : Rows) (z : G) (y : Bits w),
    Pass r k (fun (U : Part) x ↦ J (T + insertRows π U) z (put π y x))

end

/-! ## Weighted moments when the remaining rows are public -/

section

variable {n u w a b : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "π₀" => (Fin u ⊕ Fin w) ≃ Fin n
local notation "Part" => Fin u → G
local notation "K" => (Fintype.card G : ℝ)
local notation "J₀" => (Fin n → G) → G → Bits n → ℝ
local notation "Test" => (Fin u → G) → Bits u → ℝ

local notation "Φ" => Bits u → G → ℝ
local notation "m" => 2^(2*a)

theorem choose_moment (ha : 0 < a) (hG : Covers (2*a) G)
    (f : Φ) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced (2*a) (f x))
    {F : Test} (h : Limited b F) :
    (𝔼 U : Part, 𝔼 x, f x (-binarySubsetSum U x) * F U x)^m ≤
      (2:ℝ)^b * (K^(m-1) * (1/(2:ℝ)^a)^u) := by
  obtain ⟨I,hI,c,V,hi,hv,he⟩ := h
  refine (mean_power _ _).trans ?_
  let H := fun i (U : Part) ↦ (𝔼 x, f x (-binarySubsetSum U x)*V i x)^m
  calc
    _ ≤ 𝔼 U : Part, ∑ i, H i U := by
      apply Finset.expect_le_expect
      intro U _
      simp_rw [he]
      exact Finset.single_le_sum (f := fun i ↦ H i U)
        (fun i _ ↦ by unfold H; rw [← abs_power _ a ha]; positivity) (Finset.mem_univ (c U))
    _ ≤ ∑ _ : I, K^(m-1) * (1/(2:ℝ)^a)^u := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_le_sum
      intro i _
      apply moment a ha hG (fun x z ↦ f x z * V i x)
      · intro x z
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hv i x)).trans (hf x z)
      intro x z
      rw [← Finset.expect_mul,hb x z,zero_mul]
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)

variable {g k : ℕ}

theorem fixed_bound (ha : 0 < a) (hG : Covers (2*a) G) (hg : Fintype.card G = 2^g)
    (hp : b+m*(2*g+k) ≤ a*u)
    (f : Φ) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced (2*a) (f x))
    {F : Test} (h : Limited b F) :
    (Fintype.card G : ℝ) * (𝔼 U : Part, 𝔼 x, f x (-binarySubsetSum U x) * F U x) ≤ (1/2:ℝ)^k := by
  apply le_of_pow_le_pow_left₀ (by positivity : m ≠ (0:ℕ)) (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (choose_moment ha hG f hf hb h) (by positivity :
    0 ≤ K^m)).trans ?_
  have h' : u.choose u * 2^b * 2^(m*(2*g+k)) ≤ 2^(a*u) := by
    rw [Nat.choose_self,one_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hp
  rw [hg,Nat.cast_pow,Nat.cast_ofNat]
  simpa only [Nat.choose_self,Nat.cast_one,one_mul] using NativeAdvice.small h'

theorem average_bound (ha : 0 < a) (hG : Covers (2*a) G) (hg : Fintype.card G = 2^g)
    (hp : b+m*(2*g+k) ≤ a*u)
    (f : Φ) (hf : ∀ x z, |f x z| ≤ 1) (hb : ∀ x, Balanced (2*a) (f x))
    {F : Test} (h : Responses b F) :
    (Fintype.card G : ℝ) * (𝔼 U : Part, 𝔼 x, f x (-binarySubsetSum U x) * F U x) ≤ (1/2:ℝ)^k := by
  obtain ⟨I,hI,p,B,hp',hs,hl,he⟩ := h
  simp only [he,Finset.mul_sum,mul_left_comm (f _ _) (p _),Finset.expect_sum_comm,
    ← Finset.mul_expect,mul_left_comm K (p _)]
  calc
    _ ≤ ∑ i, p i * (1/2:ℝ)^k := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (fixed_bound ha hG hg hp f hf hb (hl i)) (hp' i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem resample (π : π₀) (F : J₀) :
    (𝔼 T, 𝔼 z, 𝔼 s, F T z s) =
      𝔼 T, 𝔼 z, 𝔼 y, 𝔼 U : Part, 𝔼 x, F (T+insertRows π U) z (put π y x) := by
  have he (U : Part) :
      (𝔼 T, 𝔼 z, 𝔼 y, 𝔼 x, F (T+insertRows π U) z (put π y x)) =
      𝔼 T, 𝔼 z, 𝔼 s, F T z s := by
    apply Fintype.expect_equiv (Equiv.addRight (insertRows π U))
    intro T
    exact Finset.expect_congr rfl fun z _ ↦ (average π _).symm
  conv_rhs =>
    arg 2; ext T
    arg 2; ext z
    rw [Finset.expect_comm]
  conv_rhs => arg 2; ext T; rw [Finset.expect_comm]
  rw [Finset.expect_comm (f := fun T U ↦ 𝔼 z, 𝔼 y, 𝔼 x,
    F (T+insertRows π U) z (put π y x))]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Bounding the conditional projection error -/

section

variable {n u w a b : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "π₀" => (Fin u ⊕ Fin w) ≃ Fin n
local notation "Rows" => Fin n → G
local notation "Part" => Fin u → G
local notation "K" => (Fintype.card G : ℝ)
local notation "J₀" => (Fin n → G) → G → Bits n → ℝ

open NativeBias (deviation deviation_bound correlated independentMean)
open NativeCube (Representative deviation_balanced)
variable {k g : ℕ}

theorem local_bound (π : π₀) {r : ℕ}
    (f : G → ℝ) (hf : ∀ z, |f z| ≤ 1) (hb : Balanced r f)
    (W : Bits n → ℝ) (hw : ∀ s, |W s| ≤ 1)
    (J : J₀) (h : Restricted π r k J) (T : Rows) (z : G) (y : Bits w) :
    K * (𝔼 U : Part, 𝔼 x, sampleAt f (T+insertRows π U) z (put π y x) *
      W (put π y x) * J (T+insertRows π U) z (put π y x)) ≤ (1/2:ℝ)^k := by
  let V := fun x t ↦ f (z - binarySubsetSum T (put π y x) + t) * W (put π y x)
  have hv (x t) : |V x t| ≤ 1 := by
    unfold V
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (hf _)
  have hh (x) : Balanced r (V x) := by
    intro t
    unfold V
    rw [← Finset.expect_mul]
    simp only [← add_assoc,hb _,zero_mul]
  have he (U : Part) (x : Bits u) :
      sampleAt f (T+insertRows π U) z (put π y x) * W (put π y x) =
      V x (-binarySubsetSum U x) := by
    unfold sampleAt V
    rw [table_add,subset,sub_add_eq_sub_sub,sub_eq_add_neg _ (binarySubsetSum U x)]
  simp_rw [he]
  exact h T z y V hv hh

theorem compare (π : π₀) {r : ℕ}
    (D : G → G) (hD : Representative r D) (J : J₀) (h : Restricted π r k J) :
    (𝔼 s, |correlated D J s - independentMean J s|) ≤ (1/2:ℝ)^k := by
  obtain ⟨W,hw,he⟩ := integrate_sign D J
  rw [he,resample π,Finset.mul_expect]
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦ ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  rw [Finset.mul_expect]
  exact Finset.expect_le Finset.univ_nonempty fun y _ ↦
    local_bound π (deviation D) (deviation_bound D)
      (deviation_balanced D hD) W hw J h T z y

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRows
