import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutEdgeRate

/-! # Approximation of pinned parity on the native distribution -/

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

local notation "errors" => ProbComp.sampleIID M (narrow k)

noncomputable def pinnedRate (hk : 3 ≤ k) (r : Slots k) (j : Edge k)
    (F G : System k → Bool) :=
  rowMean k hk r (fun s e C ↦
    if G (plainCut k C s e) = cutParity k j F (plainCut k C s e) then (1:ℝ) else 0)

theorem parity_rate_gap (hk : 3 ≤ k) (r : Slots k) (j : Edge k)
    (F G : System k → Bool) :
    |pinnedRate k hk r j F G - edgeRate k hk r j G| ≤ cutRisk k F (narrowPrecision k) := by
  rw [pinnedRate,edgeRate]
  unfold rowMean
  simp only [← SquaredBias.expectation_sub,← Finset.expect_sub_distrib]
  apply Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.bounded
  intro s
  apply bounded_on_support
  intro e hx
  apply le_trans (Finset.abs_expect_le _ _)
  apply Finset.expect_le_expect
  intro C _
  have he (l : Edge k) : (mag (rowNoise k hk r e l)).natAbs ≤ narrowPrecision k :=
    (trim_norm k hk _).trans (narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r l)))
  by_cases h : readsCut k F (narrowPrecision k) C
  · rw [parity_plain k j F _ C h s _ he,sub_self,abs_zero,ite_eq_left h]
  rw [ite_eq_right h]
  split <;> split <;> norm_num

theorem parity_comparison (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (j : Edge i) (F G : System i → Bool),
        Builds (systemWires i) {G} (P.eval i) →
        |pinnedRate i hk r j F G - 1/2| ≤ cutRisk i F (narrowPrecision i) + ε i := by
  obtain ⟨ε,hε,h⟩ := edge_unpredictable hl P
  refine ⟨ε,hε,?_⟩
  intro i hk r j F G hg
  exact (abs_sub_le _ (edgeRate i hk r j G) _).trans
    (add_le_add (parity_rate_gap i hk r j F G) (h i hk r j G hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
