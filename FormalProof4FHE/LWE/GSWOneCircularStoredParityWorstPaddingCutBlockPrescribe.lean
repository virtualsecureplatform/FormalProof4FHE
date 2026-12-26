import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockIndex

/-! # Choosing the public row placement before scaling -/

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

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


def placed (a b : ℕ) (ε : ℝ) :=
  ∀ p : Picks k, ∃ g : System k → Secret k,
    (∀ o, Builds (systemWires k) {fun X ↦ g X o} a) ∧ systemRisk k g p b ≤ ε

theorem placed_equations (hk : 3 ≤ k) (L P : Polynomial ℕ) (f : Guess k)
    (hf : Fits k f (L.eval k)) (hp : 0 < P.eval k)
    (hs : ∀ s, 3 ≤ ((P.eval k : ℕ):ℝ) * score k f s)
    (b : ℕ) (hb : (equationCharge P).eval k * (b+1) ≤ 2^k) :
    placed k ((chargedDecoderCost L P).eval k) b (budgetLoss P k) := by
  obtain ⟨g,hg,hr⟩ := scale_public k hk L P f hf hp hs b hb
  obtain ⟨a,ha⟩ := shorten_risk k g (Polynomial.C b + size + 1)
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_C,size_eq,Polynomial.eval_one] at ha
  have ht := ha.trans hr
  have hx (o) : Builds (shortWires k) {fun x ↦ shorten k g a x o}
      ((widenCost + (remixCost P + selectCost L P)).eval k) := by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using! (widen_size k a).series ((hg o).subst (widen k a))
  have hk' : 1 ≤ k := by omega
  intro p
  have hu := (system_bound k (shorten k g a) p b).trans ht
  refine ⟨shorten k g a ∘ fromSystem k p,fun o ↦ ?_,hu⟩
  rw [chargedDecoderCost,Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (system_size k hk' p).series ((hx o).subst (fromSystem k p))

attribute [local irreducible] score

theorem placed_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J P : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, placed i (J.eval i) (exponentialRadius P i) (ε i) := by
  obtain ⟨L,F,d,hf,hu⟩ := (circular_failure_iff hl).mp hn
  let P : Polynomial ℕ := 3 * (Polynomial.X+1)^d
  refine ⟨chargedDecoderCost L P,2*equationCharge P,budgetLoss P,budgetLoss_small P,?_⟩
  apply (hu.and_eventually ((eventually_ge_atTop 3).and (radius_covered (equationCharge P)))).mono
  rintro i ⟨hs,hi',hb⟩
  apply placed_equations i hi' L P (F i) (hf i) _ _ _ hb
  · simp [P]
  intro s
  simp only [P,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]
  linarith only [hs s]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
