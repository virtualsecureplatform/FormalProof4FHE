import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMode

/-! # A necessary spectral tail for failure of fresh GSW security -/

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

noncomputable def modeTail (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (A : Finset (Secret k)) := ∑ u ∈ Aᶜ, cutMode k hk r F u

theorem mode_tail_lower (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (A : Finset (Secret k)) (n : ℕ) (ha : A.card ≤ n)
    (ε : ℝ) (he : ∀ u, |cutMode k hk r F u| ≤ ε) :
    1 - 2/(2:ℝ)^N - 2 * cutRisk k F (narrowPrecision k) - (n:ℝ) * ε ≤
      modeTail k hk r F A := by
  have hp := (abs_nonneg _).trans (he (fun _ ↦ false))
  have hu : (∑ u ∈ A, cutMode k hk r F u) ≤ (n:ℝ) * ε := by
    refine le_trans (b := ∑ _u ∈ A, ε)
      (Finset.sum_le_sum (fun u _ ↦ (abs_le.mp (he u)).2)) ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hp
  have hs := Finset.sum_add_sum_compl A (cutMode k hk r F)
  rw [cut_mode_sum] at hs
  unfold modeTail
  linarith only [hs,hu,native_gap k hk r F]

theorem mode_tail_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ P : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (A : Finset (Secret i)),
          A.card ≤ P.eval i → 1 - ε i ≤ modeTail i hk r F A := by
  obtain ⟨J,δ,hδ,h⟩ := cut_reader_of_failure hl hn
  refine ⟨J,fun P ↦ ?_⟩
  obtain ⟨ε,hε,he⟩ := cut_mode_secure hl J
  refine ⟨_,negligible_ofReal_add collision_small
    (negligible_ofReal_add (negligible_ofReal_add hδ hδ) (scaled P hε)),?_⟩
  apply ((h ((Polynomial.X+1)^4)).and_eventually he).mono
  rintro i ⟨⟨F,hF,hr⟩,hu⟩
  refine ⟨F,hF,?_⟩
  intro hk r A ha
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] at hr
  change cutRisk i F (narrowPrecision i) ≤ δ i at hr
  refine le_trans ?_ (mode_tail_lower i hk r F A _ ha (ε i) (fun u ↦ hu hk r F u hF))
  linarith only [hr]

theorem circular_of_mode_tail (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (A : Finset (Secret i)),
          A.card ≤ P.eval i ∧ 1 ≤ ((Q.eval i : ℕ) : ℝ) * (1 - modeTail i hk r F A)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := mode_tail_of_failure hl hn
  obtain ⟨P,Q,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ P
  obtain ⟨i,⟨F,hF,hg⟩,ht,he⟩ := (hs.and_eventually
    (hQ.and (eventually_small (scaled Q hε)))).exists
  obtain ⟨hk,r,A,hc,ha⟩ := ht F hF
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hg hk r A hc]) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
