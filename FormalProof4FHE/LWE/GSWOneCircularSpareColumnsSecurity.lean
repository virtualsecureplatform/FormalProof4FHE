import FormalProof4FHE.LWE.GSWOneCircularSpareColumnsComparison

/-! # Adaptive full columns up to the fresh statistical cutoff -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SpareColumns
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

/-! ## The number of charges fits the existing low-order margin -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "Card" => count k

local notation "W" => width k

local notation "budget" a:arg => Real.sqrt (2 * ((2:ℝ)^scale k)^a / (2:ℝ)^dimension k)

local notation "sets" d:arg => Limited (count k) d
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)
variable {J : Type} {d h : ℕ}

theorem count_flags (h : ℕ) :
    Fintype.card (flags h) + 1 ≤ (Card * W * 2 + 1) * (N+1)^h := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
  have ht := choices N h
  have hp : 1 ≤ (N+1)^h := Nat.succ_le_of_lt (by positivity)
  rw [add_mul,one_mul,mul_assoc (Card * W) 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hp

theorem price_bound (d h : ℕ) (hc : Fintype.card (flags h) + 1 ≤ 2^d) :
    pay k d h ≤ 2 * ((((Card:ℝ)+1)*2)^d * budget d) := by
  have ha : (Fintype.card (sets d):ℝ) ≤ ((Card:ℝ)+1)^d := by
    exact_mod_cast choices Card d
  have hb : (Fintype.card (flags h):ℝ) + 1 ≤ 2^d := by exact_mod_cast hc
  unfold pay FreeColumns.fee
  calc
    _ ≤ ((Card:ℝ)+1)^d * (2^d * (2 * budget d)) := by
      exact mul_le_mul ha (mul_le_mul_of_nonneg_right hb (by positivity))
        (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem room (k : ℕ) (h : ℕ) (hh : h ≤ (k+1)^3) :
    k + k*h ≤ (k+1)^4 := by
  have ht : k ≤ (k+1)^3 :=
    Nat.le_succ k |>.trans (Nat.le_self_pow (by decide) _)
  rw [pow_succ,mul_comm _ (k+1),add_mul,one_mul,add_comm k]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) ht

theorem fits : ∀ᶠ i in atTop, ∀ h ≤ (i+1)^3,
    pay i (Sketch.Rectangle.Envelope.depth i) h ≤ (1/2:ℝ)^i := by
  filter_upwards [Sketch.Rectangle.Envelope.improvement,eventually_ge_atTop 1,
    eventually_polynomial_lt (rowPolynomial * (Polynomial.X+1)^2 * 2+1),
    eventually_polynomial_lt (2 * (Polynomial.X+1)^5+1)] with i hi hp hm hn
  intro h hh
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval] at hm hn
  have ha : count i * width i * 2 + 1 ≤ 2^i := hm.le
  have hb : dimension i + 1 ≤ 2^i := by
    simpa only [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale,mul_one] using hn.le
  refine (price_bound i _ h ((count_flags i h).trans
    ((Nat.mul_le_mul ha (Nat.pow_le_pow_left hb h)).trans ?_))).trans
    (Sketch.Rectangle.Envelope.margin i hp)
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have ht : (i+1)^4 ≤ Sketch.Rectangle.Envelope.depth i := by
    change 3 * (i+1)^4 ≤ 2 * Sketch.Rectangle.Envelope.depth i at hi
    omega
  exact (room i h hh).trans ht

end

/-! ## The required number of unread rows may fail on rare uniform transcripts -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Card" => count k
local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "W" => width k

local notation "CP" => Fin (count k) × Fin (width k)

variable {J : Type} {d h : ℕ}

variable (A : Plan k J d h)

def Thin (j : J) :=
  ∃ (p : CP) (U : Limited N h), A.spare j p = some U ∧ U.val.card < h

noncomputable def failure := 𝔼 X : Obs, if Thin k A (A.read X) then (1:ℝ) else 0

theorem charge (j : J) (p : CP) :
    price k (A.spare j p) ≤ (if Thin k A j then (1:ℝ) else 0) + (1/2:ℝ)^h := by
  cases hu : A.spare j p with
  | none =>
    rw [price]
    split <;> positivity
  | some U =>
    rw [price]
    split
    · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
    rename_i ht
    have hl : h ≤ U.val.card := le_of_not_gt fun hh ↦ ht ⟨p,U,hu,hh⟩
    rw [zero_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hl

theorem risk_le :
    risk k A ≤ ((Card * W : ℕ) : ℝ) * (failure k A + (1/2:ℝ)^h) := by
  unfold risk
  rw [Finset.expect_sum_comm]
  have ht (p : CP) :
      (𝔼 X, price k (A.spare (A.read X) p)) ≤ failure k A + (1/2:ℝ)^h := by
    refine (Finset.expect_le_expect fun X _ ↦ charge k A (A.read X) p).trans_eq ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
    rfl
  refine (Finset.sum_le_sum fun p _ ↦ ht p).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

def Typical (D : offer) (d h : ℕ) (ε : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (A : Plan k I d h),
    Valid k A (rawTest D) ∧ failure k A ≤ ε

def Access (D : offer) (d h : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (A : Plan k I d h),
    Valid k A (rawTest D) ∧ ∀ X, ¬ Thin k A (A.read X)

theorem typical {D : offer} (hd : Access k D d h) : Typical k D d h 0 := by
  obtain ⟨I,_,A,ha,hb⟩ := hd
  exact ⟨I,inferInstance,A,ha,by simp [failure,hb]⟩

noncomputable def cost (d h : ℕ) (ε : ℝ) :=
  penalty k + ((Card * W : ℕ) : ℝ) * (ε + (1/2:ℝ)^h) + pay k d h

theorem bound (hk : 1 ≤ k) {D : offer} {ε : ℝ} (hd : Typical k D d h ε) :
    adv k D ≤ cost k d h ε + cost k d h ε := by
  obtain ⟨I,_,A,ha,hb⟩ := hd
  have ht : total k A ≤ cost k d h ε :=
    add_le_add (add_le_add le_rfl ((risk_le k A).trans
      (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity)))) le_rfl
  exact (finite k A hk D ha).trans (add_le_add ht ht)

end

/-! ## Statistical security with adaptive complete columns -/

section

open Sketch.Rectangle.Envelope (depth)
open IntervalBits (band)

theorem cost_small (h : ℕ → ℕ) (ε : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, h i ≤ (i+1)^3)
    (hp : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^h i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (cost i (depth i) (h i) (ε i))) := by
  refine negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small ?_) ?_
  · have ht := scaled (rowPolynomial * (Polynomial.X+1)^2) (negligible_ofReal_add he hp)
    simp only [Polynomial.eval_mul,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one] at ht
    exact ht
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [fits,hh] with i hi ht
  exact ENNReal.ofReal_le_ofReal (hi _ ht)

theorem statistical (D : ∀ i, ViewObserver i) (h : ℕ → ℕ) (ε : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, h i ≤ (i+1)^3)
    (hp : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^h i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (ha : ∀ᶠ i in atTop, Typical i (D i) (depth i) (h i) (ε i)) :
    negligible (fun i ↦ ENNReal.ofReal (adv i (D i))) := by
  have ht := cost_small h ε hh hp he
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht ht)
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hu
  exact ENNReal.ofReal_le_ofReal (bound i hi hu)

theorem sparse (D : ∀ i, ViewObserver i)
    (ha : ∀ᶠ i in atTop, Access i (D i) (depth i) (band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine statistical D band (fun _ ↦ 0) ?_ IntervalBits.decay ?_ (ha.mono fun i hi ↦ typical i hi)
  · filter_upwards [IntervalBits.band_small 1] with i hi
    rw [pow_one] at hi
    exact hi.trans ((Nat.le_succ i).trans (Nat.le_self_pow (by decide) _))
  simp only [ENNReal.ofReal_zero]
  exact negligible_zero

end

end FormalProof4FHE.LWE.GSWOneCircular.SpareColumns
