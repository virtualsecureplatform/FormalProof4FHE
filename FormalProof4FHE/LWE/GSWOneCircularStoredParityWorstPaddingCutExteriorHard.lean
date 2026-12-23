import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorBlocks

/-! # Window certificates for polynomially many vertex reads -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem blocks_window_hard {dim : ℕ → ℕ} (hl : Hard dim) (J M P Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (l : ℕ)
        (g : Fin (M.eval i) → System i → Secret i), 0 < P.eval i →
        P.eval i * dim i ≤ dimension i → 2^l ≤ Q.eval i →
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        certifiedHit i hk r (windowObs i (windowSize i)) (2^(P.eval i*l)) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := block_hit_hard hl J M
  let B := Q*3*P
  let δ := fun i ↦ ((B.eval i : ℕ):ℝ)*ε i
  refine ⟨fun i ↦ Real.sqrt (δ i),?_,?_⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    refine negligible_of_le ?_ (scaled B hε)
    intro i
    rcases le_total 0 (δ i) with hi'|hi'
    · rw [Real.sq_sqrt hi']
    simp [Real.sqrt_eq_zero_of_nonpos hi']
  filter_upwards [h,window_eventually] with i hi' hw
  intro hk r l g hn hd hq hg
  obtain ⟨F,hF⟩ := blocks_exist i hd
  have hsq := blocks_square i hk r _ (window_regular i (windowSize i)) F hF hn l g
  have ht : (∑ j, blockHit i hk r (F j) (fun _ ↦ g)) ≤ ((P.eval i : ℕ):ℝ)*ε i := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
      hi' hk r (F j) (fun _ ↦ g) (fun _ ↦ hg))
    simpa using hh
  have hh := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hsq) (by positivity)
  refine Real.le_sqrt_of_sq_le (hsq.trans ?_)
  simp only [δ,B,Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_assoc _ ((P.eval i : ℕ):ℝ)]
  exact mul_le_mul (mul_le_mul (by exact_mod_cast hq) hw (Real.exp_pos _).le
    (Nat.cast_nonneg _)) ht hh (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
