import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolRobust

/-! # A fourth moment for binary subset sums on the cube -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open Switch.Slice (coefficient)
open Parity (walsh flipBy)
variable {n : ℕ}

theorem character (w s t : Bits n) :
    (walsh w (Parity.combine s t) : ℝ) = walsh w s * (walsh w t : ℝ) := by
  rw [← Int.cast_mul]
  congr 1
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold Parity.combine
  cases w i <;> cases s i <;> cases t i <;> rfl

noncomputable def correlation (f : Bits n → ℝ) (u : Bits n) :=
  𝔼 s, f s * f (Parity.combine s u)

theorem correlation_frequency (f : Bits n → ℝ) (w : Bits n) :
    coefficient (correlation f) w = (coefficient f w)^2 := by
  simp only [coefficient,correlation,Finset.mul_expect]
  rw [Finset.expect_comm,sq,Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.mul_expect]
  apply Fintype.expect_equiv (flipBy s)
  intro u
  change _ = (walsh w s : ℝ) * f s * (walsh w (Parity.combine s u) * f (Parity.combine s u))
  rw [character]
  linear_combination -(walsh w u : ℝ) * f s * f (Parity.combine s u) * NativeSpan.walsh_sq w s

noncomputable def rectangle (f : Bits n → ℝ) (u v s : Bits n) :=
  f s * f (Parity.combine s u) * (f (Parity.combine s v) * f (Parity.combine (Parity.combine s v) u))

theorem correlation_squared (f : Bits n → ℝ) (u : Bits n) :
    (correlation f u)^2 = 𝔼 v, 𝔼 s, rectangle f u v s := by
  rw [Finset.expect_comm,sq,correlation,Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.mul_expect]
  exact Fintype.expect_equiv (flipBy s).symm _ _ fun v ↦ by
    unfold rectangle
    rw [show Parity.combine s ((flipBy s).symm v) = v from (flipBy s).apply_symm_apply v]

theorem fourth (f : Bits n → ℝ) :
    (∑ w, (coefficient f w)^4) = 𝔼 u, 𝔼 v, 𝔼 s, rectangle f u v s := by
  calc
    _ = ∑ w, (coefficient (correlation f) w)^2 := by
      simp only [correlation_frequency,← pow_mul]
    _ = 𝔼 u, (correlation f u)^2 := by
      simp only [coefficient,Fintype.expect_eq_sum_div_card]
      exact SearchFiber.parseval _
    _ = _ := by simp only [correlation_squared]

/-! ## Translating one corner while holding three projected secrets fixed -/

section

open LeftoverHash (binarySubsetSum)
variable {G : Type} [AddCommGroup G]
local notation "Rows" => Fin n → G

theorem table_add (T U : Rows) (s : Bits n) :
    binarySubsetSum (T + U) s = binarySubsetSum T s + binarySubsetSum U s := by
  unfold binarySubsetSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.add_apply,ite_add_ite]

def stepRow (s : Bits n) (i : Fin n) (a : G) : Rows :=
  fun j ↦ if j = i then (if s i then -a else a) else 0

theorem project_step (s t : Bits n) (i : Fin n) (a : G) :
    binarySubsetSum (stepRow s i a) t =
      if t i then (if s i then -a else a) else 0 := by
  rw [binarySubsetSum,Finset.sum_eq_single i]
  · simp [stepRow]
  · intro j _ hji
    simp [stepRow,hji]
  · simp

theorem step_difference (s w : Bits n) (i : Fin n) (a : G) :
    binarySubsetSum (stepRow s i a) (Parity.combine s w) - binarySubsetSum (stepRow s i a) s =
      if w i then a else 0 := by
  rw [project_step,project_step]
  unfold Parity.combine
  cases s i <;> cases w i <;> simp

def present (u v : Bits n) (x y : Bool) := ∃ i, u i = x ∧ v i = y

def Good (u v : Bits n) :=
  present u v true false ∧ present u v false true ∧ present u v true true

theorem translate_three (s u v : Bits n) (h : Good u v) (a : G) :
    ∃ Δ : Rows, ∃ z : G, z - binarySubsetSum Δ s = a+a ∧
      binarySubsetSum Δ (Parity.combine s u) = z ∧
      binarySubsetSum Δ (Parity.combine s v) = z ∧
      binarySubsetSum Δ (Parity.combine (Parity.combine s v) u) = z := by
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩,⟨l,hl,hl'⟩⟩ := h
  let Δ := stepRow s i a + stepRow s j a + stepRow s l a
  have he (w : Bits n) :
      binarySubsetSum Δ (Parity.combine s w) - binarySubsetSum Δ s =
      (if w i then a else 0) + (if w j then a else 0) + (if w l then a else 0) := by
    simp only [Δ,table_add,← step_difference s w _ a]
    abel
  refine ⟨Δ,a+a+binarySubsetSum Δ s,add_sub_cancel_right _ _,?_,?_,?_⟩
  · exact sub_eq_iff_eq_add.mp (by simpa [hi,hj,hl] using he u)
  · exact sub_eq_iff_eq_add.mp (by simpa [hi',hj',hl'] using he v)
  · rw [show Parity.combine (Parity.combine s v) u = Parity.combine s (Parity.combine v u) by
      funext b; simp [Parity.combine]]
    exact sub_eq_iff_eq_add.mp (by
      have hb := he (Parity.combine v u)
      simpa [Parity.combine,hi,hj,hl,hi',hj',hl'] using hb)

variable [Fintype G]

def Balanced (f : G → ℝ) := ∀ x, (𝔼 a, f (x + (a + a))) = 0

def sampleAt (f : G → ℝ) (T : Rows) (z : G) (s : Bits n) :=
  f (z - binarySubsetSum T s)

theorem vanish (f : G → ℝ) (hf : Balanced f) (s u v : Bits n) (h : Good u v) :
    (𝔼 T : Rows, 𝔼 z, rectangle (sampleAt f T z) u v s) = 0 := by
  let R := fun (T : Rows) z ↦ sampleAt f T z (Parity.combine s u) *
    (sampleAt f T z (Parity.combine s v) * sampleAt f T z (Parity.combine (Parity.combine s v) u))
  have e (a : G) : (𝔼 T : Rows, 𝔼 z, f (z - binarySubsetSum T s + (a+a)) * R T z) =
      𝔼 T : Rows, 𝔼 z, rectangle (sampleAt f T z) u v s := by
    obtain ⟨Δ,b,h0,h1,h2,h3⟩ := translate_three s u v h a
    apply Fintype.expect_equiv (Equiv.addRight Δ)
    intro T
    apply Fintype.expect_equiv (Equiv.addRight b)
    intro z
    simp only [Equiv.coe_addRight,R,rectangle,sampleAt,table_add,h1,h2,h3,
      add_sub_add_right_eq_sub,add_sub_add_comm z b _ (binarySubsetSum Δ s),h0,mul_assoc]
  have hh := congrArg (fun g : G → ℝ ↦ 𝔼 a, g a) (funext e)
  rw [Finset.expect_const Finset.univ_nonempty] at hh
  rw [← hh]
  rw [Finset.expect_comm]
  have ht (T : Rows) : (𝔼 a, 𝔼 z, f (z - binarySubsetSum T s + (a+a)) * R T z) = 0 := by
    rw [Finset.expect_comm]
    simp [← Finset.expect_mul,hf _]
  simp [ht]

end

/-! ## Counting the pairs of directions that miss a prescribed bit pattern -/

section

noncomputable def missing (x y : Bool) (u v : Bits n) : ℝ :=
  if present u v x y then 0 else 1

theorem missing_as_product (x y : Bool) (u v : Bits n) :
    missing x y u v = ∏ i, if (u i,v i) = (x,y) then (0:ℝ) else 1 := by
  rw [missing]
  split
  · rename_i h
    obtain ⟨i,hi,hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hj])).symm
  · rename_i h
    symm
    apply Finset.prod_eq_one
    intro i _
    have hi : ¬ (u i,v i) = (x,y) := fun he ↦ h ⟨i,Prod.mk.inj he⟩
    exact ite_eq_right hi

theorem missing_count (x y : Bool) :
    (∑ u : Bits n, ∑ v, missing x y u v) = (3:ℝ)^n := by
  let b := fun p : Bool × Bool ↦ if p = (x,y) then (0:ℝ) else 1
  have hb : (∑ a, b a) = 3 := by
    rw [Fintype.sum_prod_type]
    cases x <;> cases y <;> norm_num [Fintype.sum_bool,b]
  calc
    _ = ∑ p : Bits n × Bits n, missing x y p.1 p.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ p : Fin n → Bool × Bool, ∏ i, b (p i) := by
      symm
      apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n)
        (fun _ ↦ Bool) (fun _ ↦ Bool))
      intro p
      rw [missing_as_product]
      rfl
    _ = ∏ _ : Fin n, ∑ a, b a := (Fintype.prod_sum (κ := fun _ : Fin n ↦ Bool × Bool)
      (fun _ a ↦ b a)).symm
    _ = _ := by simp [hb]

theorem missing_mean (x y : Bool) :
    (𝔼 u : Bits n, 𝔼 v, missing x y u v) = (3/4:ℝ)^n := by
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div,missing_count, Bits,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    div_pow]
  rw [div_div,← mul_pow]; norm_num

theorem good_average (f : Bits n → Bits n → ℝ) (hb : ∀ u v, f u v ≤ 1)
    (hz : ∀ u v, Good u v → f u v = 0) :
    (𝔼 u, 𝔼 v, f u v) ≤ 3 * (3/4:ℝ)^n := by
  calc
    _ ≤ 𝔼 u : Bits n, 𝔼 v, (missing true false u v + missing false true u v + missing true true u v) := by
      apply Finset.expect_le_expect
      intro u _
      apply Finset.expect_le_expect
      intro v _
      have hf := hb u v
      unfold missing
      split_ifs with h₁ h₂ h₃
      · rw [hz u v ⟨h₁,h₂,h₃⟩]; norm_num
      all_goals linarith
    _ = _ := by simp only [Finset.expect_add_distrib,missing_mean]; ring

theorem swap_pair {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, f a b c) = 𝔼 c, 𝔼 a, 𝔼 b, f a b c := by
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun a _ ↦ Finset.expect_comm _ _ (f a)

theorem swap_pairs {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f a b c d) = 𝔼 c, 𝔼 d, 𝔼 a, 𝔼 b, f a b c d := by
  rw [swap_pair]
  exact Finset.expect_congr rfl fun _ _ ↦ swap_pair _

theorem rectangle_le (f : Bits n → ℝ) (hf : ∀ x, |f x| ≤ 1) (u v s : Bits n) :
    rectangle f u v s ≤ 1 := by
  apply (le_abs_self _).trans
  simp only [rectangle,abs_mul]
  calc
    _ ≤ (1:ℝ) * 1 * (1 * 1) := by gcongr <;> exact hf _
    _ = _ := by norm_num

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G

theorem rectangle_mul (f W : Bits n → ℝ) (u v s : Bits n) :
    rectangle (fun t ↦ f t * W t) u v s = rectangle f u v s * rectangle W u v s := by
  unfold rectangle
  ring

theorem moment (f : G → ℝ) (hf : Balanced f) (hb : ∀ x, |f x| ≤ 1)
    (W : Bits n → ℝ) (hw : ∀ s, |W s| ≤ 1) :
    (𝔼 T : Rows, 𝔼 z, ∑ w, (coefficient (fun s ↦ sampleAt f T z s * W s) w)^4) ≤ 3 * (3/4:ℝ)^n := by
  simp_rw [fourth]
  rw [swap_pairs]
  apply good_average
  · intro u v
    exact Finset.expect_le Finset.univ_nonempty fun T _ ↦
      Finset.expect_le Finset.univ_nonempty fun z _ ↦
        Finset.expect_le Finset.univ_nonempty fun s _ ↦
          rectangle_le _ (fun t ↦ by
            rw [abs_mul]
            exact (mul_le_mul (hb _) (hw t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) u v s
  · intro u v h
    rw [swap_pair]
    simp [rectangle_mul,← Finset.expect_mul,vanish f hf _ u v h]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
