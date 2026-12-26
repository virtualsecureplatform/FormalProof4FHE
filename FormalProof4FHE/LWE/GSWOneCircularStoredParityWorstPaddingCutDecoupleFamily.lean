import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDecouple

/-! # A sufficient bound for breaking only the dependence between error blocks -/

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

noncomputable def copyAdvantage {Ω : Type} [Fintype Ω] (F : System k → Bool)
    (noise : Ω → (NoiseT)) :=
  𝔼 x : VectorT, 𝔼 s : Secret k, 𝔼 r, copyMean k F x s (noise r)

attribute [local irreducible] cutRisk copyAdvantage copyMean

theorem copy_advantage_lower {Ω : Type} [Fintype Ω] [Nonempty Ω] (hk : 1 ≤ k)
    (F : System k → Bool) (b : ℕ) (hr : 8 * cutRisk k F b < 1)
    (noise : Ω → (NoiseT)) (he : ∀ r i, (mag (noise r i)).natAbs ≤ b) :
    1 < 2 * ((N:ℝ)+1) * copyAdvantage k F noise := by
  have hn : 3 ≤ N := by
    change 3 ≤ 2*(k+1)^5*1
    have := Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 5
    omega
  have ht : 2 / (2:ℝ)^N ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn]
  have ha : 1 - 2 / (2:ℝ)^N - 2 * cutRisk k F b ≤ ((N:ℝ)+1) * copyAdvantage k F noise := by
    unfold copyAdvantage
    simp_rw [Finset.mul_expect]
    have h (x : VectorT) (s : Secret k) :
        1 - 2 / (2:ℝ)^N - 2 * cutRisk k F b ≤ 𝔼 r, ((N:ℝ)+1) * copyMean k F x s (noise r) := by
      simpa only [Finset.expect_const Finset.univ_nonempty] using
        Finset.expect_le_expect (s := Finset.univ)
          (fun r _ ↦ copy_transfer k hk F b (by linarith) x s _ (he r))
    simpa only [Finset.expect_const Finset.univ_nonempty] using
      Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦
        Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ h x s))
  rw [mul_assoc]
  linarith

theorem circular_of_decoupling (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ F : System i → Bool, Builds (systemWires i) {F} (J.eval i) →
        ∃ (m : ℕ) (noise : Fin (m+1) → Edge i → ZMod (radixSize i * radixSize i)),
          (∀ r a, (mag (noise r a)).natAbs ≤ Q.eval i) ∧
          2 * ((dimension i:ℝ)+1) * copyAdvantage i F noise ≤ 1) : Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hh⟩ := cut_reader_of_failure hl hn
  obtain ⟨Q,hQ⟩ := h J
  have ht := eventually_small (scaled (8 : Polynomial ℕ) hε)
  obtain ⟨i,⟨F,hF,hr⟩,hs,he,hk⟩ :=
    ((hh Q).and_eventually (hQ.and (ht.and (eventually_ge_atTop 1)))).exists
  obtain ⟨m,noise,hb,ha⟩ := hs F hF
  norm_num at he
  exact (copy_advantage_lower i hk F (Q.eval i) (by linarith only [hr,he]) noise hb).not_ge ha

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
