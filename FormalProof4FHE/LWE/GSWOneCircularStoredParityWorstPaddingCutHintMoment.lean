import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutModeTail

/-! # Second moment control for unbounded weights on a disclosed hint -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage (bounded)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable {d : ℕ}

theorem hint_second (hk : 3 ≤ k) (r : Slots k) (a : LinearHint k d)
    (g : Fin (d+1)) (v : Edge k → Bool) (F : System k → Bool) (β : Fin (d+1) → ℝ) :
    (β g)^2 * |hintSlice k hk r a g v F| ≤ 𝔼 s, (β (a.value s))^2 := by
  have ha : ∀ s : Secret k, |expectation (ProbComp.sampleIID M (narrow k)) (fun e ↦
      𝔼 C, if g = a.value s then
        outputValue k F (cutSystem k C s (rowNoise k hk r e) v) -
        outputValue k F (plainCut k C s (rowNoise k hk r e)) else 0)| ≤
      if g = a.value s then (1:ℝ) else 0 := by
    intro s
    apply bounded
    intro e
    apply le_trans (Finset.abs_expect_le _ _)
    conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k))
      (if g = a.value s then (1:ℝ) else 0)]
    apply Finset.expect_le_expect
    intro C _
    have ho (X : System k) : outputValue k F X = if F X then 1 else 0 := by
      cases hv : F X <;> simp [outputValue,hv]
    rw [ho,ho]
    split
    · split <;> split <;> norm_num
    simp
  rw [hintSlice,rowMean,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_expect_le _ _) (sq_nonneg _))
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  refine (mul_le_mul_of_nonneg_left (ha s) (sq_nonneg _)).trans ?_
  split
  · subst g; simp
  simp [sq_nonneg]

theorem hint_gain (hk : 3 ≤ k) (r : Slots k) (a : LinearHint k d)
    (g : Fin (d+1)) (v : Edge k → Bool) (F : System k → Bool) (β : Fin (d+1) → ℝ)
    (B₁ ε : ℝ) (hb : (𝔼 s, (β (a.value s))^2) ≤ B₁)
    (he : |hintSlice k hk r a g v F| ≤ ε) :
    |β g * hintSlice k hk r a g v F| ≤ Real.sqrt (B₁ * ε) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,mul_pow,← sq_abs (hintSlice _ _ _ _ _ _ _),sq |hintSlice _ _ _ _ _ _ _|,
    ← mul_assoc]
  have hu := (hint_second k hk r a g v F β).trans hb
  exact mul_le_mul hu he (abs_nonneg _) ((by positivity : 0 ≤ (β g)^2 * |hintSlice k hk r a g v F|).trans hu)

theorem hint_moment_secure (hl : Hard dimension) (P L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) {n : ℕ} (a : LinearHint i n)
        (v : Fin (n+1) → Edge i → Bool) (F : Fin (n+1) → System i → Bool)
        (β : Fin (n+1) → ℝ), n ≤ P.eval i →
        (𝔼 s, (β (a.value s))^2) ≤ ((L.eval i : ℕ) : ℝ) →
        (∀ g, Builds (systemWires i) {F g} (J.eval i)) → |hintGap i hk r a v F β| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := hint_slice_secure hl J
  let δ := fun i ↦ Real.sqrt (((L.eval i : ℕ) : ℝ) * ε i)
  have hd : negligible (fun i ↦ ENNReal.ofReal (δ i)) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_le ?_ (scaled L hε)
    intro i
    by_cases hp : 0 ≤ ((L.eval i : ℕ) : ℝ) * ε i
    · rw [Real.sq_sqrt hp]
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
    simp
  refine ⟨_,scaled (P+1) hd,?_⟩
  intro i hk r n a v F β hn hb hf
  rw [hint_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _g : Fin (n+1), δ i) (Finset.sum_le_sum ?_) ?_)
  · intro g _
    exact hint_gain i hk r a g (v g) (F g) β _ _ hb (h i hk r a g (v g) (F g) (hf g))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Polynomial.eval_add,Polynomial.eval_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hn)) (Real.sqrt_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
