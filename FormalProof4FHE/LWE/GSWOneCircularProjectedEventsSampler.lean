import FormalProof4FHE.LWE.GSWOneCircularProjectedEventsBounds

/-! # Averaging the auxiliary input without a loss on the main term -/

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

/-! ## Using the projected events with the original auxiliary sampler -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)

local notation "Obs" => HelperEntropy.Observation k

local notation "Card" => count k

local notation "CP" => Fin (count k) × Fin (width k)

local notation "pool" h:arg => Option (Limited (dimension k) h)
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

local notation "Seed" => HelperEntropy.Projection k

variable {h : ℕ}
local notation "res" C:arg s:arg => binaryEmbed s ᵥ* C
local notation "excess" h:arg => (Fintype.card (flags h) : ℝ) * lossAt k h

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open HelperEntropy (expand compressed modulus_split padding)
open Mini.Remix.Roll.Wet (supported)
local notation "work" => count (atRoot k) + count (atRoot k)
local notation "pad" => ZMod (HelperEntropy.padding k)
local notation "sample" => HelperEntropy.Projection k → HelperEntropy.Image k → HelperEntropy.Observation k
local notation "views" => Bits (dimension k) → HelperEntropy.Observation k

def tape (hk : atRoot k ≤ k) : ProbComp (sample) := do
  let c ← $ᵗ Matrix (Fin N) (Fin Card) (pad)
  let h ← $ᵗ Recycle.Coins (work) Card
  let H ← $ᵗ HelperEntropy.Base k
  let E ← matrixErrorSampler N (work) (narrow (atRoot k))
  let e ← ProbComp.sampleIID Card (fresh k)
  return fun C z ↦ (expand (modulus k) c h (C * H + E),
    compressed (modulus_split k hk) h H z + e)

theorem disintegrate (hk : atRoot k ≤ k) (g : (views) → ℝ) :
    expectation (NativeAux.draw k hk) g =
      expectation (tape k hk) fun B ↦ 𝔼 C : Seed, g (fun s ↦ B C (res C s)) := by
  rw [NativeSpread.finite_swap]
  simp only [NativeAux.draw,tape,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem integrate (hk : atRoot k ≤ k) (g : (views) → ℝ) {ε : ℝ}
    (h : ∀ B : sample, (𝔼 C : Seed, g (fun s ↦ B C (res C s))) ≤ ε) :
    expectation (NativeAux.draw k hk) g ≤ ε := by
  rw [disintegrate,← expectation_const (tape k hk) ε]
  exact supported _ fun B _ ↦ h B

noncomputable def bill (u : (Obs) → (CP) → pool h) (s : Ks) :=
  𝔼 X, ∑ p, miss k s (u X p)

theorem auxiliary (hk : atRoot k ≤ k) (u : (Obs) → (Obs) → (CP) → pool h) {ε : ℝ}
    (hu : ∀ y : Obs, (𝔼 X, ∑ p, price k (u y X p)) ≤ ε) :
    expectation (NativeAux.draw k hk) (fun F ↦ 𝔼 s, bill k (u (F s)) s) ≤ ε + excess h := by
  apply integrate
  intro B
  exact (records k (fun C z ↦ u (B C z))).trans (add_le_add
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦
      Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hu _) le_rfl)

end

/-! ## Fitting the auxiliary image and adaptive choices into the quartic margin -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "Card" => count k

local notation "budget" a:arg => Real.sqrt (2 * ((2:ℝ)^scale k)^a / (2:ℝ)^dimension k)

local notation "sets" d:arg => Limited (count k) d
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

local notation "Points" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "G" => NativeAux.bits k

variable {h : ℕ}
local notation "excess" h:arg => (Fintype.card (flags h) : ℝ) * lossAt k h

open Sketch.Rectangle.Envelope (depth)
open SpareColumns (pay)
local notation "limit" => Sketch.Rectangle.Envelope.depth k
local notation "num" h:arg => Fintype.card ((Fin (count k) × Fin (width k)) ×
  Option (Limited (dimension k) h))
local notation "tiny" => (1/2:ℝ)^k

def Room (h : ℕ) :=
  G ≤ limit ∧ h ≤ limit ∧ 2^G * (num h + 1) ≤ 2^limit ∧ h + G + 2*limit + 2*k ≤ N

theorem reserve (hk : 3 ≤ k) (hi : 3*(k+1)^4 ≤ 2*limit) (hg : G ≤ (k+1)^4)
    (hh : h ≤ (k+1)^2) : G + (k + k*h) ≤ limit ∧ h ≤ limit := by
  have ht : k + k*h ≤ (k+1)^3 := by
    have ha := Nat.mul_le_mul_left k hh
    nlinarith
  have hb : 2 * (k+1)^3 ≤ (k+1)^4 := by
    rw [pow_succ (k+1) 3,mul_comm _ (k+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc : (k+1)^2 ≤ (k+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem available : ∀ᶠ i in atTop, ∀ h ≤ (i+1)^2, Room i h := by
  filter_upwards [HintWords.projection,Sketch.Rectangle.Envelope.improvement,eventually_ge_atTop 3,
    eventually_polynomial_lt (rowPolynomial * (Polynomial.X+1)^2 * 2+1),
    eventually_polynomial_lt (2 * (Polynomial.X+1)^5+1)] with i hg hi hk hm hn
  intro h hh
  obtain ⟨ha,hb⟩ := reserve i hk hi (by omega) hh
  refine ⟨by omega,hb,?_,?_⟩
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval] at hm hn
    have hu : count i * width i * 2 + 1 ≤ 2^i := hm.le
    have hv : dimension i + 1 ≤ 2^i := by
      simpa only [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale,mul_one] using hn.le
    have hl := (SpareColumns.count_flags i h).trans (Nat.mul_le_mul hu (Nat.pow_le_pow_left hv h))
    refine (Nat.mul_le_mul_left (2^NativeAux.bits i) hl).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) ha
  have ht := Sketch.Rectangle.Envelope.room i (by omega)
  have hs : 4 * depth i ≤ scale i * depth i := Nat.mul_le_mul_right _ (by unfold scale; omega)
  omega

theorem flags_le (hv : Room k h) : num h ≤ 2^limit := by
  exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hv.2.2.1)

theorem errors (hv : Room k h) : excess h ≤ tiny := by
  have hu : (num h:ℝ) ≤ 2^limit := by exact_mod_cast flags_le k hv
  unfold lossAt
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,← pow_mul,← pow_add,
    ← pow_mul,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by have ht := hv.2.2.2; omega)

theorem groups (hk : 1 ≤ k) (hv : Room k h) :
    Points * pay k limit h ≤ tiny := by
  have ha : (Fintype.card (sets limit) : ℝ) ≤ ((Card:ℝ)+1)^limit := by
    exact_mod_cast SpareColumns.choices Card limit
  have hb : Points * ((num h:ℝ) + 1) ≤ 2^limit := by
    rw [NativeAux.image_card]
    exact_mod_cast hv.2.2.1
  refine le_trans ?_ (Sketch.Rectangle.Envelope.margin k hk)
  unfold pay FreeColumns.fee
  have he : (Fintype.card (sets limit):ℝ) * (Points * ((num h:ℝ)+1)) ≤
      ((Card:ℝ)+1)^limit * 2^limit := mul_le_mul ha hb (by positivity) (by positivity)
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right he
    (show 0 ≤ 2 * budget limit by positivity)).trans_eq ?_)
  · ring
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectedEvents
