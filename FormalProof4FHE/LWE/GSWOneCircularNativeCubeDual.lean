import FormalProof4FHE.LWE.GSWOneCircularNativeCubeMoment

/-! # Response functions tested against the cube moment -/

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

open BoundedMoment

/-- A phase whose multiplicative derivative vanishes after r+1 differences. -/
def Phase (r : ℕ) (f : Fn) :=
  ∀ (A : Fin n → Bits (r+1)) s, cube f A s = 1

/-- A bound on the dual of the Gowers norm of order r+1. -/
def Dual (r : ℕ) (B : ℝ) (J : Fn) :=
  ∀ (f : Fn) (a : ℝ), 0 ≤ a → moment (r+1) f ≤ a^(2^(r+1)) →
    |𝔼 s, f s * J s| ≤ B * a

theorem phase_moment (f g : Fn) (h : Phase r g) :
    moment (r+1) (fun s ↦ f s * g s) = moment (r+1) f := by
  simp only [moment,cube_mul,h _ _,mul_one]

theorem dual_phase {g : Fn} (h : Phase r g) : Dual r 1 g := by
  intro f a ha he
  rw [one_mul]
  apply le_of_pow_le_pow_left₀ (show 2^(r+1) ≠ (0:ℕ) by positivity) ha
  have hh : Even (2^(r+1) : ℕ) := by rw [pow_succ,mul_two]; exact ⟨_,rfl⟩
  rw [hh.pow_abs]
  exact (power_le _).trans ((phase_moment f g h).le.trans he)

theorem dual_power {J : Fn} {B : ℝ} (h : Dual r B J) (f : Fn) :
    (𝔼 s, f s * J s)^(2^(r+1)) ≤ moment (r+1) f * B^(2^(r+1)) := by
  let a := (moment (r+1) f) ^ (((2^(r+1) : ℕ) : ℝ)⁻¹)
  have ha : 0 ≤ a := Real.rpow_nonneg (moment_nonneg f) _
  have he : a^(2^(r+1)) = moment (r+1) f :=
    Real.rpow_inv_natCast_pow (moment_nonneg f) (by positivity)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h f a ha he.ge) (2^(r+1))
  have hp : Even (2^(r+1) : ℕ) := by rw [pow_succ,mul_two]; exact ⟨_,rfl⟩
  rwa [hp.pow_abs,mul_pow,he,mul_comm (B^_)] at hh

theorem dual_mono {J : Fn} {a b : ℝ} (h : Dual r a J) (hab : a ≤ b) : Dual r b J :=
  fun f x hx hf ↦ (h f x hx hf).trans (mul_le_mul_of_nonneg_right hab hx)

theorem dual_add {J K : Fn} {a b : ℝ} (h : Dual r a J) (h' : Dual r b K) :
    Dual r (a+b) (fun s ↦ J s + K s) := by
  intro f x hx hf
  simp only [mul_add,Finset.expect_add_distrib,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h f x hx hf) (h' f x hx hf))

theorem dual_scale {J : Fn} {a : ℝ} (h : Dual r a J) (b : ℝ) :
    Dual r (|b| * a) (fun s ↦ b * J s) := by
  intro f x hx hf
  simp only [mul_left_comm (f _) b,← Finset.mul_expect,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f x hx hf) (abs_nonneg _)

theorem dual_constant {a : ℝ} (h : |a| ≤ 1) : Dual r 1 (fun _ : Bits n ↦ a) := by
  have he : Phase r (fun _ : Bits n ↦ (1:ℝ)) := fun A s ↦ by simp [cube]
  simpa only [mul_one] using dual_mono (dual_scale (dual_phase he) a) (by simpa using h)

theorem dual_product {J g : Fn} {a : ℝ} (h : Dual r a J) (hp : Phase r g) :
    Dual r a (fun s ↦ g s * J s) := by
  intro f x hx hf
  simpa only [mul_assoc] using
    h (fun s ↦ f s * g s) x hx ((phase_moment f g hp).le.trans hf)

theorem dual_blend {I : Type} [Fintype I] {J : I → Bits n → ℝ} {a : ℝ}
    (μ : ProbComp I) (h : ∀ i, Dual r a (J i)) :
    Dual r a (fun s ↦ expectation μ fun i ↦ J i s) := by
  intro f x hx hf
  simp only [← expectation_const_mul,← HelperEntropy.exchange]
  let y := fun i ↦ 𝔼 s, f s * J i s
  have he := NativeBias.iid_average μ y (fun _ ↦ 0) (fun i _ ↦
    (by rw [sub_zero]; exact h i f x hx hf : |y i - 0| ≤ a*x))
  rwa [expectation_const,sub_zero] at he

theorem corner_flip (A : Layout) (s t : Bits n) (w : Bits r) :
    Parity.combine t (corner A s w) = corner A (Parity.combine t s) w := by
  funext i
  simp [corner,Parity.combine]

theorem translate_moment (t : Bits n) (f : Fn) :
    moment r (fun s ↦ f (Parity.combine t s)) = moment r f := by
  apply Finset.expect_congr rfl
  intro A _
  apply Fintype.expect_equiv (flipBy t)
  intro s
  simp only [cube,corner_flip]
  rfl

theorem dual_translate {J : Fn} {a : ℝ} (h : Dual r a J) (t : Bits n) :
    Dual r a (fun s ↦ J (Parity.combine t s)) := by
  intro f x hx hf
  refine le_trans ?_ (h (fun s ↦ f (Parity.combine t s)) x hx ((translate_moment t f).le.trans hf))
  apply le_of_eq
  congr 1
  apply Fintype.expect_equiv (flipBy t)
  intro s
  rw [show Parity.combine t (flipBy t s) = s from (flipBy t).symm_apply_apply s]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube
