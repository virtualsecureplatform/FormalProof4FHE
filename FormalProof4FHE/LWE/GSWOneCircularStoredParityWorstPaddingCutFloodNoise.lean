import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodMean

/-! # Replacing correlated subset-sum errors by fresh interval noise -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

noncomputable def fee (l : ℕ) :=
  Reduction.loss (count l) (ρ.bound l) (retries l) (count l * narrowPrecision l)

theorem small_fee : negligible (fun i ↦ ENNReal.ofReal (fee ρ i)) := by
  refine negligible_of_le ?_ (scaled (rowPolynomial * (rowPolynomial *
    (Polynomial.X+1)^4 + 2)) DiscreteGaussianTail.half_pow_negligible)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  unfold fee Reduction.loss
  rw [mul_assoc,add_mul,mul_assoc,Nat.cast_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have he := moment_fraction_le i
    simp only [scale,Nat.cast_add,Nat.cast_one] at he
    refine le_trans ?_ he
    rw [narrowPrecision,Nat.cast_pow]
    have := ρ.enough i
    gcongr
    simp [scale]
  exact mul_le_mul_of_nonneg_left (retry_error_le_half_pow i) (by norm_num)

theorem absorb (s : Secret l) (A : Pad l) (e : Err) (he : e ∈ support thin)
    (c : Tape) (P : Batch l → Prop) :
    expectation wide (fun u ↦ flag (P (observation s A (Recycle.mix e c + u)))) ≤
    expectation wide (fun u ↦ flag (P (observation s A u))) + fee ρ l := by
  let K := fun y : Err ↦ (pure (decide (P (A,y))) : ProbComp Bool)
  have hb (i : Fin (count l)) := narrow_support_bound l _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Correction.Affine.Lossy.flood (ρ.bound l) (retries l) _
      (binaryEmbed s ᵥ* A) _ (Recycle.mix_bound e _ hb c) K)
  have hk (y : Err) : Pr[= true | K y].toReal = flag (P (A,y)) := by
    by_cases hy : P (A,y) <;> simp [K,hy,flag]
  rw [PartialSearch.event,PartialSearch.event] at h
  simp only [hk,add_assoc] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
