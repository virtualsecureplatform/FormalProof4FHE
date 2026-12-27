import FormalProof4FHE.LWE.GSWOneCircularSpareColumnsSecurity
import FormalProof4FHE.LWE.GSWOneCircularHintWordsSecurity

/-! # Missing rows selected using a short random projection of the same secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectedEvents
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

open ErasedRows (Off adv)
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

open UniformCover (Free)
open Internal.Shuffle (small_card)
open FreeColumns (Flat fee)

open SpareColumns (Limited Plan Valid Missed Good price miss pieces report risk)
open NativeAux (bits)
open NativeHints (restore)
open LeftoverHash (leftover_hash_lemma)

/-! ## The uniform projection after prescribing zero secret bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Seed" => HelperEntropy.Projection k
local notation "Img" => HelperEntropy.Image k
local notation "MapC" => Fin (dimension k) → HelperEntropy.Image k
local notation "LabelAt" U:arg => NativeHints.Label k U

variable (U : Finset (Fin (dimension k)))

noncomputable def lossAt (k r : ℕ) :=
  Real.sqrt ((Fintype.card (HelperEntropy.Image k) : ℝ) / (2:ℝ)^(dimension k - r))

theorem space : (Fintype.card (LabelAt U) : ℝ) = (2:ℝ)^(N - U.card) := by
  simp only [NativeHints.Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Finset.card_compl,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

theorem universal : LeftoverHash.IsTwoUniversal (MapC) (LabelAt U) (Img)
    (fun C x ↦ binarySubsetSum C (restore k U x)) := by
  intro x y h
  exact LeftoverHash.binarySubsetSum_isTwoUniversal _ _ ((ErasedRows.injective k U).ne h)

theorem restricted (f : (Seed) → (Img) → ℝ) (hf : ∀ C z, |f C z| ≤ 1) :
    |(𝔼 C, 𝔼 x : LabelAt U, f C (binaryEmbed (restore k U x) ᵥ* C)) -
      𝔼 C, 𝔼 z, f C z| ≤ lossAt k U.card := by
  let g (t : (MapC) × (Img)) := f (Matrix.of t.1) t.2
  have hh := (abs_expectation_sub_le_two_mul_bound_mul_tvDist _ _ g 1 (fun _ ↦ hf _ _)).trans
    (mul_le_mul_of_nonneg_left (leftover_hash_lemma _ (universal k U)) (by norm_num))
  simp only [LeftoverHash.hashed,LeftoverHash.ideal,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at hh
  rw [← Finset.univ_product_univ,Finset.expect_product,space] at hh
  simp only [g,HelperEntropy.subset_eq,mul_one] at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · apply congrArg abs
    congr 1
  unfold lossAt
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension]

theorem projected (f : (Seed) → (Img) → ℝ) :
    (𝔼 C : Seed, 𝔼 s : Ks, if Off k U s then f C (binaryEmbed s ᵥ* C) else 0) =
      (1/2:ℝ)^U.card * (𝔼 C, 𝔼 x, f C (binaryEmbed (restore k U x) ᵥ* C)) := by
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro C _
  rw [← ErasedRows.condition k U (fun s ↦ f C (binaryEmbed s ᵥ* C)),← mul_assoc,
    ← mul_pow,one_div,inv_mul_cancel₀ (by norm_num),one_pow,one_mul]

theorem bound (f : (Seed) → (Img) → ℝ) (hf : ∀ C z, |f C z| ≤ 1)
    {h : ℕ} (hu : U.card ≤ h) :
    (𝔼 C : Seed, 𝔼 s : Ks, if Off k U s then f C (binaryEmbed s ᵥ* C) else 0) ≤
      (1/2:ℝ)^U.card * (𝔼 C, 𝔼 z, f C z) + lossAt k h := by
  rw [projected,← sub_le_iff_le_add',← mul_sub]
  have ht : lossAt k U.card ≤ lossAt k h :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hu _)))
  exact (mul_le_mul_of_nonneg_left (abs_le.mp (restricted k U f hf)).2 (by positivity)).trans
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans ht)

end

/-! ## Choosing missing positions after seeing both the projection and its result -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "CP" => Fin (count k) × Fin (width k)

local notation "pool" h:arg => Option (Limited (dimension k) h)
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

local notation "Seed" => HelperEntropy.Projection k
local notation "Img" => HelperEntropy.Image k

variable {h : ℕ}
local notation "res" C:arg s:arg => binaryEmbed s ᵥ* C
local notation "excess" h:arg => (Fintype.card (flags h) : ℝ) * lossAt k h

theorem weighted (U : pool h) (f : (Seed) → (Img) → ℝ) (hf : ∀ C z, |f C z| ≤ 1) :
    (𝔼 C : Seed, 𝔼 s : Ks, miss k s U * f C (res C s)) ≤
      (𝔼 C, 𝔼 z, price k U * f C z) + lossAt k h := by
  cases U with
  | none =>
    simp [SpareColumns.miss,Missed,SpareColumns.price,lossAt]
    positivity
  | some U =>
    have he (s : Ks) (a : ℝ) : miss k s (some U) * a = if Off k U.val s then a else 0 := by
      by_cases hu : Off k U.val s <;> simp [SpareColumns.miss,Missed,hu]
    simp only [he,SpareColumns.price,← Finset.mul_expect]
    exact bound k U.val f hf (SpareColumns.size U)

theorem adaptive (u : (Seed) → (Img) → pool h) :
    (𝔼 C : Seed, 𝔼 s : Ks, miss k s (u C (res C s))) ≤
      (𝔼 C, 𝔼 z, price k (u C z)) + (Fintype.card (pool h) : ℝ) * lossAt k h := by
  let f (U : pool h) (C : Seed) (z : Img) : ℝ := if u C z = U then 1 else 0
  have hf (U : pool h) (C : Seed) (z : Img) : |f U C z| ≤ 1 := by
    unfold f
    split <;> norm_num
  have ht := Finset.sum_le_sum (s := Finset.univ) fun U _ ↦ weighted k U (f U) (hf U)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at ht
  simpa only [← Finset.expect_sum_comm,f,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] using ht

theorem many (u : (Seed) → (Img) → (CP) → pool h) :
    (𝔼 C : Seed, 𝔼 s : Ks, ∑ p, miss k s (u C (res C s) p)) ≤
      (𝔼 C, 𝔼 z, ∑ p, price k (u C z p)) + excess h := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ adaptive k (fun C z ↦ u C z p)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at ht
  simp only [Finset.expect_sum_comm,Fintype.card_prod,Nat.cast_mul,mul_assoc] at ht ⊢
  exact ht

theorem records (u : (Seed) → (Img) → (Obs) → (CP) → pool h) :
    (𝔼 C : Seed, 𝔼 s : Ks, 𝔼 X : Obs, ∑ p, miss k s (u C (res C s) X p)) ≤
      (𝔼 C, 𝔼 z, 𝔼 X : Obs, ∑ p, price k (u C z X p)) + excess h := by
  have ht := Finset.expect_le_expect (s := Finset.univ) fun X _ ↦ many k (fun C z ↦ u C z X)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,Finset.expect_comm,
    Finset.expect_comm (f := fun X C ↦ 𝔼 z, ∑ p, price k (u C z X p))] at ht
  refine le_trans ?_ (ht.trans ?_)
  · exact le_of_eq (Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _)
  exact add_le_add (le_of_eq (Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _)) le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectedEvents
