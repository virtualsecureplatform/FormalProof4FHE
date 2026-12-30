import FormalProof4FHE.LWE.GSWOneCircularUniformSignalComparison

/-! # Estimating both moments from a mean square approximation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformMoment
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux)
open RefreshStep (value)
open UniversalShuffle (integrate)
open BoundedMoment
open RandomPhase (top)
open UniformSignal (Fits joint miss)

theorem gain (h x : ℝ) (b g : Bool) :
    3/4*h^2 ≤ h*((LevelAmplitude.sign b:ℝ)*x) +
      (x-h*(LevelAmplitude.sign g:ℝ))^2 + (2*h^2)*miss b g := by
  have he := sq_nonneg (x-h*(LevelAmplitude.sign g:ℝ)+h*(LevelAmplitude.sign b:ℝ)/2)
  cases b <;> cases g <;> norm_num [LevelAmplitude.sign,miss] at he ⊢ <;> linarith only [he]

theorem square (h x : ℝ) (g : Bool) :
    x^2 ≤ 2*(x-h*(LevelAmplitude.sign g:ℝ))^2+2*h^2 := by
  have he := sq_nonneg (x-2*h*(LevelAmplitude.sign g:ℝ))
  cases g <;> norm_num [LevelAmplitude.sign] at he ⊢ <;> linarith only [he]

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
variable {v : ℕ} [NeZero v]
local notation "SmallRow" => (Fin (aux k) → ZMod v) × ZMod v
variable {u : ℕ} [NeZero u]
variable {m : ℕ}
local notation "Item" => Bits (aux k) → IntervalTriangle.Table k → Bool →
  ((Fin (aux k) → ZMod v) × ZMod v) → ℝ
local notation "TestQ" => Bits (aux k) → IntervalTriangle.Table k →
  ((Fin (aux k) → ZMod v) × ZMod v) → ℝ

noncomputable def lossAt (h : ℝ) (f : TestQ) (s : Ks) (X : Tr) (Z : SmallRow) :=
  (f s X Z - h*(LevelAmplitude.sign (top (value s Z)):ℝ))^2

noncomputable def mean (u : ℕ) (c : Col) (f : TestQ) :=
  joint k u c (fun s X b Z ↦ (LevelAmplitude.sign b:ℝ) * f s X Z)

noncomputable def energy (f : TestQ) :=
  UniformSignal.observe k (fun s X Z ↦ (f s X Z)^2)

omit [NeZero u] [NeZero v] in
theorem monotone {c : Col} {F G : Item} (h : ∀ s X b Z, F s X b Z ≤ G s X b Z) :
    joint k u c F ≤ joint k u c G := by
  unfold joint
  exact expect_le_expect fun s _ ↦ integrate _ fun X ↦ expect_le_expect fun _ _ ↦
    expect_le_expect fun b _ ↦ expect_le_expect fun _ _ ↦ h s X b _

omit [NeZero u] [NeZero v] in
theorem add (c : Col) (F G : Item) :
    joint k u c (fun s X b Z ↦ F s X b Z + G s X b Z) = joint k u c F + joint k u c G := by
  simp only [joint,expect_add_distrib,expectation_add]

omit [NeZero u] [NeZero v] in
theorem times (c : Col) (r : ℝ) (F : Item) :
    joint k u c (fun s X b Z ↦ r * F s X b Z) = r * joint k u c F := by
  simp only [joint,← mul_expect,expectation_const_mul]

theorem one (h : Fits k u v m) (c : Col) (r : ℝ) :
    joint k u c (fun _ _ _ (_ : SmallRow) ↦ r) = r := by
  rw [UniformSignal.marginal k h c (fun _ _ _ ↦ r)]
  simp only [UniformSignal.observe,expect_const univ_nonempty,expectation_const]

theorem lower (hf : Fits k u v m) (c : Col) (f : TestQ) (h : ℝ) (hp : 0 < h)
    (ha : 4*UniformSignal.observe k (lossAt k h f) ≤ h^2) :
    h ≤ 4*mean k u c f := by
  let G := fun (s : Ks) (_ : Tr) (b : Bool) (Z : SmallRow) ↦ miss b (top (value s Z))
  let S := fun (s : Ks) (X : Tr) (b : Bool) (Z : SmallRow) ↦ (LevelAmplitude.sign b:ℝ) * f s X Z
  have ht : joint k u c (fun _ _ _ (_ : SmallRow) ↦ 3/4*h^2) ≤
      joint k u c (fun s X b Z ↦ h*S s X b Z + lossAt k h f s X Z + (2*h^2)*G s X b Z) :=
    monotone k (fun s X b Z ↦ gain h (f s X Z) b _)
  rw [one k hf,add,add,times,times,UniformSignal.marginal k hf c (lossAt k h f)] at ht
  have he : joint k u c G ≤ 1/8 := UniformSignal.mismatch k hf c
  apply le_of_mul_le_mul_left _ hp
  change h*h ≤ h*(4*joint k u c S)
  linarith only [ha,ht,mul_le_mul_of_nonneg_left he (sq_nonneg h)]

theorem upper (f : TestQ) (h : ℝ)
    (ha : 4*UniformSignal.observe k (lossAt k h f) ≤ h^2) : energy k f ≤ 4*h^2 := by
  have ht : energy k f ≤ UniformSignal.observe k (fun s X Z ↦ 2*lossAt k h f s X Z + 2*h^2) :=
    expect_le_expect fun _ _ ↦ integrate _ fun _ ↦ expect_le_expect fun _ _ ↦ square h _ _
  simp only [UniformSignal.observe,expect_add_distrib,expectation_add,expect_const univ_nonempty,
    expectation_const,← mul_expect,expectation_const_mul] at ht ha
  linarith only [ha,ht,sq_nonneg h]

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformMoment
