import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleCharge

/-! # A finite decoder bound independent of the admissible error radius -/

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

theorem scale_public (hk : 3 ≤ k) (L P : Polynomial ℕ) (f : Guess k)
    (hf : Fits k f (L.eval k)) (hp : 0 < P.eval k)
    (hs : ∀ s, 3 ≤ ((P.eval k : ℕ):ℝ) * score k f s)
    (b : ℕ) (hb : (equationCharge P).eval k * (b+1) ≤ 2^k) :
    ∃ g : PublicSolver k,
      (∀ o, Builds (publicWires k) {fun x ↦ g x.1 x.2 o} ((remixCost P + selectCost L P).eval k)) ∧
      publicRisk k g (allowance (nativeRequest b) k) ≤ budgetLoss P k := by
  obtain ⟨ht,hw⟩ := request_covered k P b hb
  have hu : ∃ v : Fin ((noiseSize P).eval k) → Correction.Affine.Body k,
      risk k f (tolerance (slack (nativeRequest b)) k) ((poolSize P).eval k) v ≤
        (1/2:ℝ)^k + (1/2:ℝ)^k := by
    rw [noise_eval,pool_eval]
    exact finite k f hk _ _ hp hs ht
  obtain ⟨v,hv⟩ := hu
  obtain ⟨a,ha⟩ := reduce_pool k f v (nativeRequest b) hw ((poolSize P).eval k)
  refine ⟨single k f a v,fun o ↦ ?_,ha.trans ?_⟩
  · rw [Polynomial.eval_add]
    have h := (compiled_size k f L P hf v o).subst (expand k a)
    simpa only [pull,Set.image_singleton] using! (expand_size k P a).series h
  unfold budgetLoss
  rw [total_eval]
  exact add_le_add hv (price_bound k _)

noncomputable def chargedDecoderCost (L P : Polynomial ℕ) :=
  systemCost + (widenCost + (remixCost P + selectCost L P))

def simultaneousEquations (a b : ℕ) (ε : ℝ) :=
  ∃ g : System k → Secret k,
    (∀ o, Builds (systemWires k) {fun X ↦ g X o} a) ∧
    equationRisk k g b ≤ ε ∧ ∃ p : Picks k, systemRisk k g p b ≤ ε

theorem scale_equations (hk : 3 ≤ k) (L P : Polynomial ℕ) (f : Guess k)
    (hf : Fits k f (L.eval k)) (hp : 0 < P.eval k)
    (hs : ∀ s, 3 ≤ ((P.eval k : ℕ):ℝ) * score k f s)
    (b : ℕ) (hb : (equationCharge P).eval k * (b+1) ≤ 2^k) :
    simultaneousEquations k ((chargedDecoderCost L P).eval k) b (budgetLoss P k) := by
  obtain ⟨g,hg,hr⟩ := scale_public k hk L P f hf hp hs b hb
  obtain ⟨a,ha⟩ := shorten_risk k g (Polynomial.C b + size + 1)
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_C,size_eq,Polynomial.eval_one] at ha
  have ht := ha.trans hr
  have hx (o) : Builds (shortWires k) {fun x ↦ shorten k g a x o}
      ((widenCost + (remixCost P + selectCost L P)).eval k) := by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using! (widen_size k a).series ((hg o).subst (widen k a))
  have hk' : 1 ≤ k := by omega
  obtain ⟨p⟩ := picks_exist k hk'
  have hu := (system_bound k (shorten k g a) p b).trans ht
  refine ⟨shorten k g a ∘ fromSystem k p,fun o ↦ ?_,(equation_bound k _ p _).trans hu,p,hu⟩
  rw [chargedDecoderCost,Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (system_size k hk' p).series ((hx o).subst (fromSystem k p))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
