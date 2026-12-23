import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiddle

/-! # One fixed layer of a verified circuit suffices for the original game -/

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

theorem middle_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ F : System i → Bool,
      Builds (systemWires i) {F} (J.eval i) ∧ soundTest i F (narrowPrecision i) ∧
      ∀ (hk : 3 ≤ i) (r : Slots i),
        1 ≤ 4*((dimension i:ℝ)+1)*layerSum i hk r F (middleEven i) := by
  obtain ⟨J,ε,hε,h⟩ := equations_of_failure hl hn
  let Q : Polynomial ℕ := (Polynomial.X+1)^4
  refine ⟨testCost J,?_⟩
  apply ((h (2*Q+size)).and_eventually
    ((separated_eventually (2*Q)).and ((eventually_ge_atTop 3).and
      (eventually_small (scaled 8 hε))))).mono
  rintro i ⟨⟨g,hg,_,p,hr⟩,hd,hk,ht⟩
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq] at hr
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat] at hd
  have hq : Q.eval i = narrowPrecision i := by
    rw [show Q = (Polynomial.X+1)^4 from rfl,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    rfl
  rw [hq] at hr hd
  have hb : 4*narrowPrecision i < radixSize i := by omega
  refine ⟨_,accepts_gates i (by omega) g J hg _,accepts_sound i g _,?_⟩
  intro hi' r
  apply middle_lower i hi' r _ hb (accepts_sound i g _)
  refine (cut_risk_bound i (by omega) g p _ hb).trans ?_
  norm_num at ht
  linarith only [ht,hr]

theorem circular_of_middle (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ F : System i → Bool,
      Builds (systemWires i) {F} (J.eval i) → soundTest i F (narrowPrecision i) →
      ∃ (hk : 3 ≤ i) (r : Slots i),
        4*((dimension i:ℝ)+1)*layerSum i hk r F (middleEven i) < 1) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := middle_of_failure hl hn
  obtain ⟨i,⟨F,hF,hf,hg⟩,ht⟩ := (hJ.and_eventually (h J)).exists
  obtain ⟨hk,r,hr⟩ := ht F hF hf
  exact hr.not_ge (hg hk r)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
