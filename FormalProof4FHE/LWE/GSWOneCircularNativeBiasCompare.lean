import FormalProof4FHE.LWE.GSWOneCircularNativeBiasColumns

/-! # Lifting the column comparison to fresh batches at a fixed secret -/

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

open BoundedMoment FiniteProduct
open Amplify (swapE pure_flag)
open PartialSearch (event)
variable {m n d r u v q : ℕ} [NeZero v]
local notation "V" => ZMod v
local notation "Seeds" => Fin m → Bits d × (Fin r → V) × (Fin r → V)
local notation "Raw" => BatchTranscript V d r

local notation "Tmat" => Fin n → Fin d → V
local notation "Wmat" => Matrix (Fin n) (Fin m) V
local notation "H" => Fin d → V
variable (ι : Fin n ↪ Fin r)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
variable [NeZero u] [NeZero q]
local notation "U" => ZMod u
local notation "Q" => ZMod q
local notation "Low" => Matrix (Fin n) (Fin m) U
local notation "Target" => Matrix (Fin n) (Fin m) Q
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Batch" => BatchTranscript Q n m

def dither (z : H) : H := fun i ↦ ((z i).val % 2 : ℕ)

theorem represents : Representative (dither (d := d) (v := v)) := by
  intro z
  refine ⟨fun i ↦ ((z i).val / 2 : ℕ),?_⟩
  funext i
  simp only [Pi.add_apply,dither,← Nat.cast_add]
  rw [← two_mul,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem dither_bound (z : H) (i : Fin d) : (mag (dither z i)).natAbs ≤ 1 :=
  (centeredRepr_natCast_natAbs_le _).trans (by omega)

omit [NeZero v] in
theorem subset_eq (s : Bits n) (T : Tmat) :
    binaryEmbed s ᵥ* Matrix.of T = binarySubsetSum T s := by
  funext j
  simp only [binarySubsetSum,vecMul,dotProduct,Matrix.of_apply,binaryEmbed,
    Finset.sum_apply,ite_apply,Pi.zero_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

def body (hq : q = u*v) (x : Seeds) (z : H) :=
  high hq ∘ Recycle.mix z (choices x)

def offset (hq : q = u*v) (c : Low) (x : Seeds) (s : Bits n) (b : H) :=
  binaryEmbed s ᵥ* low q c +
    high hq ∘ ((binaryEmbed s ᵥ* errors ι x) - Recycle.mix (dither b) (choices x))

omit [NeZero q] in
theorem decompose (hq : q = u*v) (c : Low) (x : Seeds) (T : Tmat) (s : Bits n) (b : H) :
    binaryEmbed s ᵥ* HelperEntropy.join q c (shortMask ι x T) =
      body hq x (binarySubsetSum T s + dither b) + offset ι hq c x s b := by
  rw [body_join hq,shortMask,vecMul_add,body_mix,subset_eq,body,offset,mix_add]
  funext j
  simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  abel

def radiusCost (n d u B : ℕ) := n*u + u*(n*B + d)

theorem offset_bound (hq : q = u*v) (c : Low) (x : Seeds) {B : ℕ}
    (he : ∀ i j, (mag (errors ι x i j)).natAbs ≤ B) (s : Bits n) (b : H) (j : Fin m) :
    (mag (offset ι hq c x s b j)).natAbs ≤ radiusCost n d u B := by
  refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact inner_bound s (low q c) u
      (fun i j ↦ (centeredRepr_natCast_natAbs_le _).trans (c i j).val_lt.le) j
  · refine (high_bound hq _).trans (Nat.mul_le_mul_left _
      ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (inner_bound s _ B he j) ?_)))
    simpa only [mul_one] using Recycle.mix_bound _ _ (dither_bound b) (choices x) j

theorem errors_bound (η : ProbComp V) {B : ℕ} (h : ∀ z ∈ support η, (mag z).natAbs ≤ B)
    (x : Seeds) (hx : x ∈ support (ProbComp.sampleIID m (coins d r η))) (i : Fin n) (j : Fin m) :
    (mag (errors ι x i j)).natAbs ≤ B := by
  have hs := mem_support_fin_mOfFn_apply m _ x hx j
  simp only [coins,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hs
  obtain ⟨a,_,e,he,z,_,hz⟩ := hs
  change (mag ((x j).2.1 (ι i))).natAbs ≤ B
  rw [hz]
  exact h _ (mem_support_fin_mOfFn_apply r _ e he (ι i))

/-! ## Absorbing the bounded disturbance into the fresh body error -/

theorem iid_average {α : Type} [Fintype α] (μ : ProbComp α)
    (f g : α → ℝ) {D : ℝ} (h : ∀ a ∈ support μ, |f a - g a| ≤ D) :
    |expectation μ f - expectation μ g| ≤ D := by
  refine (abs_average _ f g).trans ?_
  refine le_trans ?_ (expectation_const μ D).le
  unfold expectation
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ support μ
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  rw [probOutput_eq_zero_of_not_mem_support ha,ENNReal.toReal_zero,zero_mul,zero_mul]

theorem uniform_average {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ)
    {D : ℝ} (h : ∀ a, |f a - g a| ≤ D) :
    |(𝔼 a, f a) - 𝔼 a, g a| ≤ D := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun a _ ↦ h a)

def evaluate (s : Bits n) (F : Batch → Bool) (c : Low) (e : Fin m → Q) (Z : Wmat) :=
  let A := HelperEntropy.join q c Z
  F (A,binaryEmbed s ᵥ* A + e)

def lifted (hq : q = u*v) (c : Low) (x : Seeds) (T : Tmat) (e : Fin m → Q)
    (z : H) : Batch := (HelperEntropy.join q c (shortMask ι x T),body hq x z + e)

theorem absorb (hq : q = u*v) (c : Low) (x : Seeds) {B : ℕ}
    (he : ∀ i j, (mag (errors ι x i j)).natAbs ≤ B)
    (T : Tmat) (b : H) (s : Bits n) (t l : ℕ) (F : Batch → Bool) :
    |(expectation (ProbComp.sampleIID m (UniformInterval.sample q t l)) fun e ↦
      flag (evaluate s F c e (shortMask ι x T) = true)) -
      expectation (ProbComp.sampleIID m (UniformInterval.sample q t l)) (fun e ↦
        flag (F (lifted ι hq c x T e (binarySubsetSum T s + dither b)) = true))| ≤
      Reduction.loss m t l (radiusCost n d u B) := by
  have hh := Affine.Lossy.flood t l _ (body hq x (binarySubsetSum T s + dither b)) _
    (offset_bound ι hq c x he s b)
    (fun y ↦ pure (F (HelperEntropy.join q c (shortMask ι x T),y)))
  have hu := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh
  simp only [evaluate,lifted,decompose ι hq c x T s b]
  simpa only [event,pure_flag] using hu

noncomputable def point (hq : q = u*v) (d : ℕ) (χ : ProbComp Q) (η : ProbComp V)
    (s : Bits n) (F : Batch → Bool) : ℝ :=
  𝔼 c : Low, expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦
    𝔼 T, 𝔼 b, expectation (ProbComp.sampleIID m χ) fun e ↦
      flag (F (lifted ι hq c x T e (binarySubsetSum T s + dither b)) = true)

/-! ## Comparing the standard batch at any fixed secret with its compressed version -/

def reduction (s : Bits n) (F : Batch → Bool) (c : Low) (e : Fin m → Q)
    (j : Fin m) (x : Seeds) (Y : Raw) := evaluate s F c e (window ι (replace j x Y))

noncomputable def intermediate (d : ℕ) (χ : ProbComp Q) (η : ProbComp V)
    (s : Bits n) (F : Batch → Bool) (c : Low) :=
  expectation (ProbComp.sampleIID m (coins d r η)) fun x ↦
    𝔼 T, expectation (ProbComp.sampleIID m χ) fun e ↦
      flag (evaluate s F c e (shortMask ι x T) = true)

omit [NeZero u] in
theorem compare_mask (χ : ProbComp Q) (η : ProbComp V)
    (s : Bits n) (F : Batch → Bool) (c : Low) {δ : ℝ}
    (hd : ∀ e (j : Fin m) (x : Seeds), LearningWithErrors.realAdvantage (binary d r η)
      (fun Y ↦ pure (reduction ι s F c e j x Y)) ≤ δ) :
    |(𝔼 Z : Wmat, expectation (ProbComp.sampleIID m χ) (fun e ↦ flag (evaluate s F c e Z = true))) -
      intermediate ι d χ η s F c| ≤ m * δ := by
  have hh := iid_average (ProbComp.sampleIID m χ) _ _ (fun e _ ↦
    mask_bound ι η (evaluate s F c e) (hd e))
  rw [exchange,swapE] at hh
  simp only [exchange] at hh
  simpa only [intermediate,exchange] using hh

theorem compare_noise (hq : q = u*v) (t l B : ℕ) (η : ProbComp V)
    (he : ∀ z ∈ support η, (mag z).natAbs ≤ B) (s : Bits n) (F : Batch → Bool) (c : Low) :
    |intermediate ι d (UniformInterval.sample q t l) η s F c -
      expectation (ProbComp.sampleIID m (coins d r η)) (fun x ↦
        𝔼 T, 𝔼 b, expectation (ProbComp.sampleIID m (UniformInterval.sample q t l)) fun e ↦
          flag (F (lifted ι hq c x T e (binarySubsetSum T s + dither b)) = true))| ≤
        Reduction.loss m t l (radiusCost n d u B) := by
  refine iid_average _ _ _ fun x hx ↦ uniform_average _ _ fun T ↦ ?_
  have hh := uniform_average _ _ (fun b ↦
    absorb ι hq c x (errors_bound ι η he x hx) T b s t l F)
  rw [Finset.expect_const Finset.univ_nonempty] at hh
  exact hh

theorem finite (hq : q = u*v) (t l B : ℕ) (η : ProbComp V)
    (he : ∀ z ∈ support η, (mag z).natAbs ≤ B)
    (s : Bits n) (F : Batch → Bool) {δ : ℝ}
    (hd : ∀ (c : Low) e (j : Fin m) (x : Seeds), LearningWithErrors.realAdvantage (binary d r η)
      (fun Y ↦ pure (reduction ι s F c e j x Y)) ≤ δ) :
    |(𝔼 A : Target, expectation (ProbComp.sampleIID m (UniformInterval.sample q t l))
      (fun e ↦ flag (F (A,binaryEmbed s ᵥ* A + e) = true))) -
      NativeBias.point ι hq d (UniformInterval.sample q t l) η s F| ≤
      m * δ + Reduction.loss m t l (radiusCost n d u B) := by
  rw [HelperEntropy.uniform hq]
  refine uniform_average _ _ fun c ↦ (abs_sub_le _ (intermediate ι d _ η s F c) _).trans
    (add_le_add (compare_mask _ _ _ _ _ _ (hd c)) (compare_noise _ hq _ _ _ _ he s F c))

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
