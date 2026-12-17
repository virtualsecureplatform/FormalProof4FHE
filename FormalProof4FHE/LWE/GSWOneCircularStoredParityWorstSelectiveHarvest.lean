import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCrowd

/-! # Probability of many recoverable secrets sharing a code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "V" => Fin D → R

variable {U : Type} [Fintype U] (tag : Secret k → U) (P : U → Table k) (out : U → Body k)
    (ht : ∀ s j, I j = true → signal (native k) (publicSamples k) s j =
      (binaryEmbed s ᵥ* P (tag s)) j + out (tag s) j)


noncomputable def chanceAt (H : HType) (C : CType) (E : AType) (x : Body k) (s : Secret k) :=
  score k (advice k I f P out H C E x (code k tag C s)) s

noncomputable def harvest (ε : ℝ) (m : ℕ) :=
  expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ HType) fun H ↦
    expectation Z fun E ↦ expectation err fun x ↦
      fraction (code k tag C) (chanceAt k I f tag P out H C E x) ε m

include ht in
theorem harvest_bounds (ε : ℝ) (he : 0 ≤ ε) (m : ℕ) :
    ε * harvest k I f tag P out ε m ≤ adjustedRate k I f (slope k I tag P) ∧
    adjustedRate k I f (slope k I tag P) ≤ harvest k I f tag P out ε m + ε +
      (Fintype.card (V × U) : ℝ) * m / 2^N := by
  rw [fiber_law k I f tag P out ht]
  have hc : Fintype.card (Secret k) = 2^N := by simp [Secret]
  have h (H : HType) (C : CType) (E : AType) (x : Body k) :
      ε * fraction (code k tag C) (chanceAt k I f tag P out H C E x) ε m ≤
        byCode k I f tag P out H C E x ∧
      byCode k I f tag P out H C E x ≤
        fraction (code k tag C) (chanceAt k I f tag P out H C E x) ε m + ε +
          (Fintype.card (V × U) : ℝ) * m / 2^N := by
    have hb := crowd_bounds (code k tag C) (chanceAt k I f tag P out H C E x) ε m he
      (fun s ↦ Worst.bounds k _ s)
    rw [hc,Nat.cast_pow,Nat.cast_ofNat] at hb
    rw [byCode,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact hb
  have hl := Span.mono_E ($ᵗ CType) (fun C ↦ Span.mono_E ($ᵗ HType) (fun H ↦
    Span.mono_E Z (fun E ↦ Span.mono_E err (fun x ↦ (h H C E x).1))))
  have hu := Span.mono_E ($ᵗ CType) (fun C ↦ Span.mono_E ($ᵗ HType) (fun H ↦
    Span.mono_E Z (fun E ↦ Span.mono_E err (fun x ↦ (h H C E x).2))))
  simpa only [harvest,expectation_add,expectation_const_mul,expectation_const] using And.intro hl hu

theorem penalty {u h : ℕ} (hu : Fintype.card U ≤ 2^u) (hr : u+h+k ≤ scale k^5) :
    (Fintype.card (V × U) : ℝ) * ↑(2^h : ℕ) / 2^N ≤ (1/2:ℝ)^k := by
  rw [Fintype.card_prod,hash_card,one_div,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hb : 2^(scale k^5)*Fintype.card U * 2^h * 2^k ≤ 2^N := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))) ?_
    rw [←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
