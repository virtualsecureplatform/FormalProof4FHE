import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiniRate

/-! # Exponential tolerance for the smaller product table -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "SmallT" => (Fin (dimension l) → T) × T


def boundedSolver (a b : ℕ) (ε : ℝ) :=
  ∃ g : ShortSolver k, (∀ o, Builds (shortWires k) {fun x ↦ g x o} a) ∧
    shortRisk k g (b+N+1) ≤ ε

noncomputable def solverCost (L P : Polynomial ℕ) :=
  widenCost + (remixCost P + selectCost L P)

theorem solver_bound (hk : 3 ≤ k) (L P : Polynomial ℕ) (f : Guess k)
    (hf : Fits k f (L.eval k)) (hp : 0 < P.eval k)
    (hs : ∀ s, 3 ≤ ((P.eval k : ℕ):ℝ) * score k f s)
    (b : ℕ) (hb : (equationCharge P).eval k * (b+1) ≤ 2^k) :
    boundedSolver k ((solverCost L P).eval k) b (budgetLoss P k) := by
  obtain ⟨g,hg,hr⟩ := scale_public k hk L P f hf hp hs b hb
  obtain ⟨a,ha⟩ := shorten_risk k g (Polynomial.C b + size + 1)
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_C,size_eq,Polynomial.eval_one] at ha
  have ht := ha.trans hr
  have hx (o) : Builds (shortWires k) {fun x ↦ shorten k g a x o}
      ((widenCost + (remixCost P + selectCost L P)).eval k) := by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using! (widen_size k a).series ((hg o).subst (widen k a))
  exact ⟨_,hx,ht⟩

attribute [local irreducible] score

theorem solver_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J P : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, boundedSolver i (J.eval i) (exponentialRadius P i) (ε i) := by
  obtain ⟨L,F,d,hf,hu⟩ := (circular_failure_iff hl).mp hn
  let P : Polynomial ℕ := 3 * (Polynomial.X+1)^d
  refine ⟨solverCost L P,2*equationCharge P,budgetLoss P,budgetLoss_small P,?_⟩
  apply (hu.and_eventually ((eventually_ge_atTop 3).and (radius_covered (equationCharge P)))).mono
  rintro i ⟨hs,hi',hb⟩
  apply solver_bound i hi' L P (F i) (hf i) _ _ _ hb
  · simp [P]
  intro s
  simp only [P,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]
  linarith only [hs s]


theorem noise_room (h : Fit k l) (b : ℕ) :
    narrowPrecision l ≤ b+N+1 := by
  have ht : narrowPrecision l ≤ (k+1)^4 := by
    unfold narrowPrecision scale
    exact Nat.pow_le_pow_left (Nat.succ_le_succ h.below) _
  rw [dim_formula]
  have hx : (k+1)^4 ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end Mini

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
