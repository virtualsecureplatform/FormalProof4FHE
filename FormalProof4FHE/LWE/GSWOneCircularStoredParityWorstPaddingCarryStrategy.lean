import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryQueries

/-! # What an adaptive correction strategy must achieve for fresh security -/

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
local notation "draw" => Pair.instanceDraw N M (narrow k)

theorem noisy_queries (hl : Hard dimension) (P J L R₀ : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (A : QueryPlan i) (C : Fin (R₀.eval i) → Mixer i) (b : ℕ),
        (∀ j, built i (deniedPath i A (R₀.eval i) j) (P.eval i)) →
        (∀ j, readyMix i (C j) (J.eval i)) →
        transcriptRate i A (R₀.eval i) (shiftOracle i hk b) ≤
          outsideRate i hk b (L.eval i) A C + ε i := by
  obtain ⟨δ,hδ,hu⟩ := explained_secure hl P J L
  refine ⟨_,scaled R₀ hδ,?_⟩
  intro i hk A C b hA hc
  refine (shift_rate i hk b (L.eval i) A C).trans (add_le_add le_rfl ?_)
  exact (Finset.sum_le_sum (s := Finset.univ)
    (fun j ↦ fun _ ↦ hu i (by omega) _ _ (b+narrowPrecision i) (hA j) (hc j))).trans (by simp)

theorem shift_hits (hk : 3 ≤ k) (b : ℕ) (A : QueryPlan k) (t : ℕ) :
    transcriptRate k A t (shiftOracle k hk b) ≤
      ∑ j, hitRate k (deniedPath k A t j) (b+narrowPrecision k) := by
  unfold transcriptRate hitRate
  rw [← Span.sum_E]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    have hn (j : Fin t) (_ : j ∈ Finset.univ) :
        0 ≤ if consistent k x.1 (deniedPath k A t j x.2) (b+narrowPrecision k)
          then (1:ℝ) else 0 := by split <;> norm_num
    by_cases hh : ∃ j, shiftOracle k hk b x (deniedPath k A t j x.2)
    · obtain ⟨j,hj⟩ := hh
      refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ j))
      rw [ite_eq_left (shift_consistent k hk b x hx _ hj)]
      split <;> norm_num
    rw [ite_eq_left (denied_transcript k A x.2 _ (not_exists.mp hh))]
    exact Finset.sum_nonneg hn
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem circular_of_noisy_queries (hl : Hard dimension) (P Q R₀ L : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∃ (hk : 3 ≤ i) (A : QueryPlan i),
      (∀ j, built i (deniedPath i A (R₀.eval i) j) (P.eval i)) ∧
      1 ≤ ((L.eval i : ℕ) : ℝ) * transcriptRate i A (R₀.eval i) (shiftOracle i hk (Q.eval i))) :
    Circular := by
  by_contra hn
  obtain ⟨δ,hδ,hu⟩ := rare_builders hl hn P
  have ht := eventually_small (scaled L (scaled R₀ hδ))
  obtain ⟨i,hs,⟨hk,A,hA,ha⟩,he⟩ :=
    ((hu (Q+(Polynomial.X+1)^4)).and_eventually (h.and ht)).exists
  rw [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one] at hs
  apply he.not_ge
  refine ha.trans (mul_le_mul_of_nonneg_left ((shift_hits i hk (Q.eval i) A _).trans ?_)
    (Nat.cast_nonneg _))
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j ↦ fun _ ↦ hs _ (hA j))).trans (by simp)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
