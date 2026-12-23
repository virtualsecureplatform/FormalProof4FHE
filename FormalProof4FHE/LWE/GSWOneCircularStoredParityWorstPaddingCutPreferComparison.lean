import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPreferShift

/-! # Replacing a candidate by an exterior permutation preserves mean score -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


theorem signal_upper (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (v : Voter i (K.eval i)) (π : Equiv.Perm (Secret i)),
        Exterior i v.U π →
        actual i (fun s ↦ signal i v (π s)) ≤ outerDensity i v.U v.G + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 K
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi v π he
  have hd : outerDensity i v.U (fun t ↦ v.G (π t)) = outerDensity i v.U v.G := by
    unfold outerDensity
    apply Fintype.expect_equiv π
    intro s
    rw [he.2]
  rw [signal_mean i v π he,← hd]
  exact hi v.U _ _ v.card (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _)
    (fun t ↦ v.built (π t))

theorem signal_gap (hl : Hard dimension) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (v : Voter i (K.eval i)) (π : Equiv.Perm (Secret i)),
        Exterior i v.U π →
        actual i (signal i v) - actual i (fun s ↦ signal i v (π s)) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := signal_upper hl (K+1)
  refine ⟨_,negligible_ofReal_add hε hε,h.mono ?_⟩
  intro i hi v π he
  let p : Voter i ((K+1).eval i) := ⟨v.U,v.G,v.card,fun t ↦
    (v.built t).budget (by rw [Polynomial.eval_add]; omega)⟩
  let q : Voter i ((K+1).eval i) := ⟨v.U,fun t X ↦ !(v.G t X),v.card,fun t ↦ by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (v.built t) (Builds.constant _ false) (fun x _ ↦ !x)⟩
  have hd : outerDensity i q.U q.G + outerDensity i v.U v.G = 1 := by
    simp only [outerDensity,q,← Finset.expect_add_distrib,density_not,
      Finset.expect_const Finset.univ_nonempty]
  have ha : actual i (fun s ↦ signal i q (π s)) + actual i (fun s ↦ signal i v (π s)) = 1 := by
    have hb (b : Bool) : flag ((!b) = true) + flag (b = true) = 1 := by
      cases b <;> simp [flag]
    simp only [actual,signal,ballot,q,← Finset.expect_add_distrib,hb,
      Finset.expect_const Finset.univ_nonempty]
  have hp : actual i (signal i v) ≤ outerDensity i v.U v.G + ε i :=
    hi p (Equiv.refl _) ⟨fun _ _ _ ↦ rfl,fun _ ↦ rfl⟩
  linarith only [hd,ha,hp,hi q π he]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
