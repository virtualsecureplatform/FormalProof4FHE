import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutReader

/-! # Independent copies of the cut labels coincide only up to complementation -/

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

theorem cut_reader_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) ∧ cutRisk i F (Q.eval i) ≤ ε i := by
  obtain ⟨J,ε,hε,h⟩ := equations_of_failure hl hn
  refine ⟨testCost J,fun i ↦ ε i + ε i,negligible_ofReal_add hε hε,fun Q ↦ ?_⟩
  apply ((h (2*Q+size)).and_eventually
    ((separated_eventually (2*Q)).and (eventually_ge_atTop 1))).mono
  rintro i ⟨⟨g,hg,_,p,hr⟩,hd,hk⟩
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq] at hr
  norm_num at hd
  refine ⟨_,accepts_gates i hk g J hg (Q.eval i),?_⟩
  refine (cut_risk_bound i hk g p _ (by omega)).trans ?_
  rw [two_mul]
  exact add_le_add hr hr

theorem cut_fiber (s t : Secret k) :
    cutBits k t = cutBits k s ↔ t = s ∨ t = fun i ↦ !s i := by
  constructor
  · intro he
    have hn : 0 < N := by change 0 < 2*(k+1)^5*1; positivity
    let a : Fin N := ⟨0,hn⟩
    have h (i : Fin N) : xor (t a) (t i) = xor (s a) (s i) := by
      rcases lt_trichotomy a i with h|h|h
      · exact congrFun he ⟨(a,i),h⟩
      · simp [h]
      rw [Bool.xor_comm,Bool.xor_comm (s a)]
      exact congrFun he ⟨(i,a),h⟩
    by_cases ht : t a = s a
    · left
      funext i
      have hx := h i
      rw [ht] at hx
      cases ha : s a <;> simp [ha] at hx <;> exact hx
    right
    funext i
    have hx := h i
    cases ha : s a <;> cases hb : t a <;> cases hc : t i <;> cases hd : s i <;>
      simp [ha,hb,hc,hd] at ht hx ⊢
  rintro (rfl|rfl)
  · rfl
  funext j
  simp [cutBits]

theorem cut_collision (s : Secret k) :
    (𝔼 t : Secret k, if cutBits k t = cutBits k s then (1:ℝ) else 0) = 2 / 2^N := by
  have hn : 0 < N := by change 0 < 2*(k+1)^5*1; positivity
  have hd : s ≠ fun i ↦ !s i := by
    intro h
    have he := congrFun h ⟨0,hn⟩
    simp at he
  have h : (Finset.univ.filter fun t : Secret k ↦ cutBits k t = cutBits k s) =
      {s,fun i ↦ !s i} := by
    ext t
    simp [cut_fiber]
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,h]
  simp [hd,Secret]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
