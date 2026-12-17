import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutHint

/-! # Security with a disclosed linear hint and hint-dependent labels -/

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

noncomputable def hintGap (hk : 3 ≤ k) (r : Slots k) (a : LinearHint k d)
    (v : Fin (d+1) → Edge k → Bool) (F : Fin (d+1) → System k → Bool)
    (β : Fin (d+1) → ℝ) :=
  rowMean k hk r (fun s e C ↦ β (a.value s) *
    (outputValue k (F (a.value s)) (cutSystem k C s e (v (a.value s))) -
      outputValue k (F (a.value s)) (plainCut k C s e)))

theorem hint_sum (hk : 3 ≤ k) (r : Slots k) (a : LinearHint k d)
    (v : Fin (d+1) → Edge k → Bool) (F : Fin (d+1) → System k → Bool)
    (β : Fin (d+1) → ℝ) :
    hintGap k hk r a v F β = ∑ g, β g * hintSlice k hk r a g (v g) (F g) := by
  simp only [hintGap,hintSlice,rowMean,← expectation_const_mul,← Span.sum_E,
    Finset.mul_expect,← Finset.expect_sum_comm]
  simp [mul_ite]

theorem hint_slice_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) {n : ℕ} (a : LinearHint i n)
        (g : Fin (n+1)) (v : Edge i → Bool) (F : System i → Bool),
        Builds (systemWires i) {F} (J.eval i) → |hintSlice i hk r a g v F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := transformed_secure hl injectCost J
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  intro i hk r n a g v F hf
  rw [hint_average]
  apply bounded
  intro y
  apply le_trans (abs_sub_le _ (uniformMean i F) _)
  apply add_le_add
  · exact h i hk r _ F (add_rows_injective i _) (add_rows_gates i (by omega) _) hf
  rw [abs_sub_comm]
  exact h i hk r _ F (add_rows_injective i _) (add_rows_gates i (by omega) _) hf

theorem hint_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) {n : ℕ} (a : LinearHint i n)
        (v : Fin (n+1) → Edge i → Bool) (F : Fin (n+1) → System i → Bool)
        (β : Fin (n+1) → ℝ), n ≤ P.eval i → (∀ g, |β g| ≤ 1) →
        (∀ g, Builds (systemWires i) {F g} (J.eval i)) → |hintGap i hk r a v F β| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := hint_slice_secure hl J
  refine ⟨_,scaled (P+1) hε,?_⟩
  intro i hk r n a v F β hn hb hf
  have ht (g : Fin (n+1)) := h i hk r a g (v g) (F g) (hf g)
  have hp := (abs_nonneg _).trans (ht 0)
  rw [hint_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _g : Fin (n+1), ε i) (Finset.sum_le_sum ?_) ?_)
  · intro g _
    rw [abs_mul]
    exact (mul_le_mul (hb g) (ht g) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Polynomial.eval_add,Polynomial.eval_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hn)) hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
