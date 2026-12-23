import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFiberImage

/-! # Min-entropy accounting and the number of candidate systems needed -/

open OracleComp Matrix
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
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

theorem range_charge {Y₁ : Type} [DecidableEq Y₁] (b : ℕ)
    (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (C : Coefficients k) (F : Finset (ErrorInput k))
    (hf : ∀ x ∈ F, ∀ p, (mag (x.2 p)).natAbs ≤ b)
    (f : ErrorInput k → Y₁) (π : Y₁ → (NoiseT))
    (hπ : ∀ x ∈ F, π (f x) = compressed k C x)
    (μ : ErrorInput k → ℝ) (hμ : ∑ x ∈ F, μ x = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hm : ∀ x ∈ F, μ x ≤ ρ) :
    1 ≤ (↑(cap k - 1) : ℝ) * ((F.image f).card * ρ) := by
  calc
    1 = ∑ x ∈ F, μ x := hμ.symm
    _ ≤ ∑ _ ∈ F, ρ := Finset.sum_le_sum hm
    _ = (F.card:ℝ) * ρ := by simp
    _ ≤ ((↑((F.image f).card * (cap k - 1))) : ℝ) * ρ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (image_lower k b hc C F hf f π hπ)) hρ
    _ = _ := by push_cast; ring

theorem covered_count (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (F : Secret k → System k) (U : Finset (System k)) (hu : ∀ s, F s ∈ U) :
    (Finset.univ.filter (fun s ↦ consistent k s (F s) b)).card ≤ U.card * (cap k - 1) := by
  refine le_trans (b := (U.biUnion (fun X ↦ solutions k X b)).card)
    (Finset.card_le_card ?_) ?_
  · intro s hs
    exact Finset.mem_biUnion.mpr ⟨F s,hu s,Finset.mem_filter.mpr (Finset.mem_filter.mp hs)⟩
  refine Finset.card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun X _ ↦ Nat.le_sub_one_of_lt (hc X))

theorem covered_rate (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (F : Secret k → System k) (U : Finset (System k)) (hu : ∀ s, F s ∈ U) :
    expectation ($ᵗ Secret k) (fun s ↦ if consistent k s (F s) b then (1:ℝ) else 0) ≤
      (↑(U.card * (cap k - 1)) : ℝ) / 2^N := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Secret,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (covered_count k b hc F U hu)) (by positivity)

theorem interchange {I J : Type} [Fintype I] [Fintype J] (P : ProbComp I)
    (Q : ProbComp J) (F : I → J → ℝ) :
    (expectation P fun i ↦ expectation Q (F i)) =
      expectation Q fun j ↦ expectation P fun i ↦ F i j := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def few (F : Builder k) (m : ℕ) :=
  ∀ (A : Pad k) (e : Body k), ∃ U : Finset (System k), U.card ≤ m ∧
    ∀ s : Secret k, F (A,binaryEmbed s ᵥ* A + e) ∈ U

theorem few_rate (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (F : Builder k) (hf : few k F m) :
    hitRate k F b ≤ (↑(m * (cap k - 1)) : ℝ) / 2^N := by
  simp only [hitRate,Pair.instanceDraw,Span.bind_E,expectation_pure]
  rw [interchange]
  conv_rhs => rw [← expectation_const ($ᵗ Pad k) ((↑(m * (cap k - 1)) : ℝ) / 2^N)]
  apply Span.mono_E
  intro A
  rw [interchange]
  conv_rhs => rw [← expectation_const (ProbComp.sampleIID M (narrow k)) ((↑(m * (cap k - 1)) : ℝ) / 2^N)]
  apply Span.mono_E
  intro e
  obtain ⟨U,hm,hu⟩ := hf A e
  exact (covered_rate k b hc (fun s ↦ F (A,binaryEmbed s ᵥ* A + e)) U hu).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hm)) (by positivity))

theorem few_negligible (P Q : Polynomial ℕ) (F : ∀ i, Builder i)
    (h : ∀ᶠ i in atTop, few i (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (hitRate i (F i) (Q.eval i))) := by
  refine negligible_of_eventuallyLE ?_
    (Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
      (P * capPoly) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [fiber_eventually Q,h] with i hc hf
  apply ENNReal.ofReal_le_ofReal
  refine (few_rate i _ hc _ hf).trans ?_
  have hn : i ≤ dimension i := by
    change i ≤ 2*(i+1)^5*1
    have ht : i+1 ≤ (i+1)^5 := Nat.le_self_pow (by decide) _
    omega
  rw [Polynomial.eval_mul,cap_eval,one_div,inv_pow,← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul_left (P.eval i) (Nat.sub_le (cap i) 1))) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hn)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
