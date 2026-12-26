import FormalProof4FHE.LWE.GSWOneCircularNativeCubeDirections

/-! # A uniform bound on the projected cube moment -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCube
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

open Parity (walsh flipBy)
variable {n r : ℕ}
local notation "Layout" => Fin n → Bits r
local notation "Fn" => Bits n → ℝ

open LeftoverHash (binarySubsetSum)
open NativeBias (stepRow step_difference table_add sampleAt)
variable {G : Type} [AddCommGroup G]
local notation "Rows" => Fin n → G

section

theorem sign_sum (w : Bits r) (h : w ≠ zeroBits r) :
    (∑ p, walsh w p) = 0 := by
  have hz (p) : (walsh p (zeroBits r) : ℝ) = 1 := by
    simp [walsh,zeroBits,Parity.bitSign]
  have hu := SearchFiber.orthogonal w (zeroBits r)
  simp only [hz,mul_one,ite_eq_right h] at hu
  simp_rw [NativeSpan.walsh_swap w]
  exact_mod_cast hu

theorem table_sum {I : Type} [Fintype I] (T : I → Rows) (s : Bits n) :
    binarySubsetSum (∑ i, T i) s = ∑ i, binarySubsetSum (T i) s := by
  let a : (Rows) →+ G :=
    { toFun := fun X ↦ binarySubsetSum X s
      map_zero' := by simp [binarySubsetSum]
      map_add' := fun x y ↦ table_add x y _ }
  exact map_sum a _ _

theorem move_pattern (A : Layout) (i : Bits r → Fin n)
    (hi : ∀ p, A (i p) = p) (s : Bits n) (a : G) (w p : Bits r) :
    let Δ := stepRow s (i p) (a+a)
    binarySubsetSum Δ (corner A s w) - binarySubsetSum Δ s = a - walsh w p • a := by
  have hh := step_difference s (fun j ↦ testBit w (A j)) (i p) (a+a)
  rw [hi] at hh
  refine hh.trans ?_
  rcases Parity.unit w p with he|he <;> simp [testBit,he]

theorem translate (A : Layout) (h : Function.Surjective A) (s : Bits n) (a : G) :
    ∃ Δ : Rows, ∃ b : G, b - binarySubsetSum Δ s = (2^r : ℕ) • a ∧
      ∀ w, w ≠ zeroBits r → binarySubsetSum Δ (corner A s w) = b := by
  choose i hi using h
  let Δ := ∑ p, stepRow s (i p) (a+a)
  refine ⟨Δ,(2^r : ℕ) • a + binarySubsetSum Δ s,add_sub_cancel_right _ _,?_⟩
  intro w hw
  apply sub_eq_iff_eq_add.mp
  simp only [Δ,table_sum,← Finset.sum_sub_distrib]
  have he := move_pattern A i hi s a w
  dsimp only at he
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_smul,sign_sum w hw,
    zero_smul,sub_zero,Finset.sum_const,Finset.card_univ,Bits,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

/-- Every linear form in the free bits is an affine form in their encoding.
For example one coordinate per free bit suffices. All other coordinates
may be arbitrary functions of those bits. -/
def PullsBack (A : Type) [AddCommGroup A] {u v : ℕ} (ι : Bits u → Bits v) :=
  ∀ T : Fin u → A, ∃ U : Fin v → A, ∃ c : A, ∀ x,
    binarySubsetSum U (ι x) = binarySubsetSum T x + c

theorem pullsBack_id (A : Type) [AddCommGroup A] (n : ℕ) :
    PullsBack A (id : Bits n → Bits n) :=
  fun T ↦ ⟨T,0,fun _ ↦ (add_zero _).symm⟩

variable {m : ℕ} {ι : Bits n → Bits m}
local notation "AllRows" => Fin m → G

theorem lift_translation (hι : PullsBack G ι)
    (A : Layout) (h : Function.Surjective A) (s : Bits n) (a : G) :
    ∃ Δ : AllRows, ∃ b : G, b - binarySubsetSum Δ (ι s) = (2^r : ℕ) • a ∧
      ∀ w, w ≠ zeroBits r → binarySubsetSum Δ (ι (corner A s w)) = b := by
  obtain ⟨T,b,h0,hb⟩ := translate A h s a
  obtain ⟨U,c,he⟩ := hι T
  refine ⟨U,b+c,by rw [he,add_sub_add_right_eq_sub,h0],fun w hw ↦ ?_⟩
  rw [he,hb w hw]

variable [Fintype G]

def Balanced (r : ℕ) (f : G → ℝ) := ∀ y, (𝔼 a, f (y + (2^r : ℕ) • a)) = 0

theorem vanish (hι : PullsBack G ι) (f : G → ℝ) (hf : Balanced r f)
    (A : Layout) (h : Function.Surjective A) (s : Bits n) :
    (𝔼 T : AllRows, 𝔼 z, cube (fun x ↦ sampleAt f T z (ι x)) A s) = 0 := by
  let R := fun (T : AllRows) z ↦
    ∏ w ∈ Finset.univ.erase (zeroBits r), sampleAt f T z (ι (corner A s w))
  have he (a : G) : (𝔼 T : AllRows, 𝔼 z, f (z - binarySubsetSum T (ι s) + (2^r : ℕ) • a) * R T z) =
      𝔼 T : AllRows, 𝔼 z, cube (fun x ↦ sampleAt f T z (ι x)) A s := by
    obtain ⟨Δ,b,h0,hb⟩ := lift_translation hι A h s a
    apply Fintype.expect_equiv (Equiv.addRight Δ)
    intro T
    apply Fintype.expect_equiv (Equiv.addRight b)
    intro z
    rw [cube,← Finset.mul_prod_erase _ _ (Finset.mem_univ (zeroBits r)),origin,
      Equiv.coe_addRight,Equiv.coe_addRight]
    apply congrArg₂ (· * ·)
    · rw [sampleAt,table_add,add_sub_add_comm,h0]
    · apply Finset.prod_congr rfl
      intro w hw
      rw [sampleAt,sampleAt,table_add,hb w (Finset.mem_erase.mp hw).1,add_sub_add_right_eq_sub]
  have hh := congrArg (fun g : G → ℝ ↦ 𝔼 a, g a) (funext he)
  rw [Finset.expect_const Finset.univ_nonempty] at hh
  rw [← hh,Finset.expect_comm]
  have hz (T : AllRows) : (𝔼 a, 𝔼 z, f (z - binarySubsetSum T (ι s) + (2^r : ℕ) • a) * R T z) = 0 := by
    rw [Finset.expect_comm]
    simp [← Finset.expect_mul,hf _]
  simp [hz]

end

/-! ## A uniform bound for weighted cube moments of the projected secret -/

section

noncomputable def avoid (p : Bits r) (A : Layout) :=
  ∏ i, if A i = p then (0:ℝ) else 1

theorem avoid_nonneg (p : Bits r) (A : Layout) : 0 ≤ avoid p A :=
  Finset.prod_nonneg fun _ _ ↦ by split <;> norm_num

theorem avoid_mean (p : Bits r) :
    (𝔼 A : Layout, avoid p A) = (1 - 1/(2:ℝ)^r)^n := by
  let f := fun _ : Fin n ↦ fun a : Bits r ↦ if a = p then (0:ℝ) else 1
  have hs (j : Fin n) : (∑ a, f j a) = (2:ℝ)^r - 1 := by
    have ht (a) : f j a = 1 - (if a = p then (1:ℝ) else 0) := by
      unfold f; split <;> norm_num
    simp [ht,Finset.sum_sub_distrib,Bits]
  rw [Fintype.expect_eq_sum_div_card,show (∑ A : Layout, avoid p A) = _ from
    (Fintype.prod_sum (κ := fun _ ↦ Bits r) f).symm]
  simp only [hs,Finset.prod_const,Finset.card_univ,Bits,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,← div_pow,sub_div]
  norm_num

noncomputable def loss (n r : ℕ) : ℝ := (2:ℝ)^r * (1 - 1/(2:ℝ)^r)^n

theorem bad_mean (F : (Layout) → ℝ) (hb : ∀ A, F A ≤ 1)
    (hz : ∀ A, Function.Surjective A → F A = 0) : (𝔼 A, F A) ≤ loss n r := by
  calc
    _ ≤ 𝔼 A, ∑ p, avoid p A := by
      apply Finset.expect_le_expect
      intro A _
      by_cases h : Function.Surjective A
      · rw [hz A h]
        exact Finset.sum_nonneg fun _ _ ↦ avoid_nonneg _ _
      unfold Function.Surjective at h
      push Not at h
      obtain ⟨p,hp⟩ := h
      have ha : avoid p A = 1 := Finset.prod_eq_one fun i _ ↦ ite_eq_right (hp i)
      exact (hb A).trans (le_trans ha.symm.le
        (Finset.single_le_sum (f := fun y ↦ avoid y A) (fun _ _ ↦ avoid_nonneg _ _)
          (Finset.mem_univ p)))
    _ = _ := by
      simp only [Finset.expect_sum_comm,avoid_mean,Finset.sum_const,Finset.card_univ,Bits,
        Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat,loss]

theorem cube_le (f : Fn) (hf : ∀ s, |f s| ≤ 1) (A : Layout) (s : Bits n) : cube f A s ≤ 1 := by
  apply (le_abs_self _).trans
  rw [cube,Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Bits r, (1:ℝ) := by gcongr; exact hf _
    _ = _ := by simp

variable [Fintype G]

variable {m : ℕ} {ι : Bits n → Bits m}

theorem weighted_bound (hι : PullsBack G ι) (f : G → ℝ) (hf : Balanced r f) (hb : ∀ x, |f x| ≤ 1)
    (W : Fn) (hw : ∀ s, |W s| ≤ 1) :
    (𝔼 T : Fin m → G, 𝔼 z, moment r (fun s ↦ (sampleAt f T z ∘ ι) s * W s)) ≤ loss n r := by
  simp only [moment]
  rw [NativeBias.swap_pair]
  apply bad_mean
  · intro A
    exact Finset.expect_le Finset.univ_nonempty fun T _ ↦
      Finset.expect_le Finset.univ_nonempty fun z _ ↦
        Finset.expect_le Finset.univ_nonempty fun s _ ↦
          cube_le _ (fun t ↦ by
            rw [abs_mul]
            exact (mul_le_mul (hb _) (hw t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) A s
  · intro A h
    rw [NativeBias.swap_pair]
    simp [cube_mul,← Finset.expect_mul,vanish hι f hf A h]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube
