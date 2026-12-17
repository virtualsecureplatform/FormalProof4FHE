import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingJointFixed

/-! # Binary LWE rules out successful corrections with short neighboring mask differences -/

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

local notation "draw" => Pair.instanceDraw N M (narrow k)

def closeAlong (X : System k) (g : Edge k → Edge k) (b : ℕ) :=
  ∀ j, 2*(2*b+spread k ((X j).1 - (X (g j)).1)) < D

noncomputable def orbitRate (H : Builder k) (g : Batch k → Edge k → Edge k) (b : ℕ) :=
  expectation draw (fun x ↦ if consistent k x.1 (H x.2) b ∧ closeAlong k (H x.2) (g x.2) b ∧
    ∃ a, oneOrbit k (g x.2) a then (1:ℝ) else 0)

theorem orbit_rate (hk : 1 ≤ k) (H : Builder k) (g : Batch k → Edge k → Edge k) (b : ℕ) :
    orbitRate k H g b ≤ jointHit k hk H (fun X (_ : Fin 1) ↦ links k (g X)) b 2 := by
  apply Span.mono_E
  intro x
  split
  · next h =>
    obtain ⟨hx,hc,a,ha⟩ := h
    have ht : jointFits k hk H (fun X (_ : Fin 1) ↦ links k (g X)) b 2 x.2 :=
      ⟨fun _ ↦ (links_margin k hk _ _ b).mpr hc,orbit_bound k hk (g x.2) a ha⟩
    simp only [hx,ht,and_self,ite_true,le_refl]
  split <;> norm_num

theorem orbit_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (_ : 1 ≤ i) (H : Builder i) (g : Batch i → Edge i → Edge i) (b : ℕ),
        built i H (P.eval i) → readyMix i (fun X ↦ links i (g X)) (J.eval i) →
        orbitRate i H g b ≤ ε i := by
  obtain ⟨δ,hδ,hu⟩ := joint_secure hl P J 1 2
  refine ⟨δ,hδ,?_⟩
  intro i hk H g b hh hg
  have he := hu i hk 1 H (fun X (_ : Fin 1) ↦ links i (g X)) b (by simp) hh (fun _ ↦ hg)
  rw [Polynomial.eval_ofNat] at he
  exact (orbit_rate i hk H g b).trans he

theorem fixed_orbit_secure (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (_ : 1 ≤ i) (H : Builder i) (g : Edge i → Edge i) (b : ℕ),
        built i H (P.eval i) → orbitRate i H (fun _ ↦ g) b ≤ ε i := by
  obtain ⟨δ,hδ,hu⟩ := orbit_secure hl P 0
  refine ⟨δ,hδ,?_⟩
  intro i hk H g b hh
  apply hu i hk H _ b hh
  intro j l
  rw [Polynomial.eval_zero]
  exact Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant (links i g j l)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
