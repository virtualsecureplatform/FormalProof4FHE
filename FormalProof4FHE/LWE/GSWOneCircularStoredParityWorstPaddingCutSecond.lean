import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutNativeGap

/-! # Fresh security from the effect of a second secret coordinate -/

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

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem collision_small :
    negligible (fun i ↦ ENNReal.ofReal (2/(2:ℝ)^dimension i)) := by
  refine negligible_of_le ?_ (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible)
  intro i
  apply ENNReal.ofReal_le_ofReal
  have hd : i ≤ dimension i := by
    change i ≤ 2*(i+1)^5*1
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hd
  simp only [div_pow,one_pow] at ht ⊢
  exact (show 2 / (2:ℝ)^dimension i = 1 / 2^dimension i + 1 / 2^dimension i by ring).le.trans
    (add_le_add ht ht)

theorem second_endpoint_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ P : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (p : Pivot i) (L : Schedule i),
          lowSchedule i L → scheduleReady i L (P.eval i) →
          1 - ε i ≤ bothMean i hk r F - starMean i hk r p L F := by
  obtain ⟨J,δ,hδ,h⟩ := cut_reader_of_failure hl hn
  refine ⟨J,fun P ↦ ?_⟩
  obtain ⟨ε,hε,he⟩ := star_secure hl P J
  obtain ⟨η,hη,hu⟩ := independent_cut_secure hl J
  refine ⟨_,negligible_ofReal_add collision_small
    (negligible_ofReal_add (negligible_ofReal_add hδ hδ) (negligible_ofReal_add hε hη)),?_⟩
  apply (h ((Polynomial.X+1)^4)).mono
  rintro i ⟨F,hF,hr⟩
  refine ⟨F,hF,?_⟩
  intro hk r p L ho hg
  have h₁ := (abs_le.mp (he i hk r p L F ho hg hF)).2
  have h₂ := hu i hk r (fun _ ↦ false) F hF
  rw [← native_uniform_gap] at h₂
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] at hr
  change cutRisk i F (narrowPrecision i) ≤ δ i at hr
  linarith only [hr,h₁,(abs_le.mp h₂).1,native_gap i hk r F]

theorem circular_of_second_endpoint (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (p : Pivot i) (L : Schedule i),
          lowSchedule i L ∧ scheduleReady i L (P.eval i) ∧
          1 ≤ ((Q.eval i : ℕ) : ℝ) * (1 - (bothMean i hk r F - starMean i hk r p L F))) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := second_endpoint_of_failure hl hn
  obtain ⟨P,Q,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ P
  obtain ⟨i,⟨F,hF,hg⟩,ht,he⟩ := (hs.and_eventually
    (hQ.and (eventually_small (scaled Q hε)))).exists
  obtain ⟨hk,r,p,L,ho,hc,ha⟩ := ht F hF
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hg hk r p L ho hc]) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
