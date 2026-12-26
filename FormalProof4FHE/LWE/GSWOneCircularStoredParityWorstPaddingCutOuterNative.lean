import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterVertex

/-! # Native-dimension consequences for logarithmic exteriors -/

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


def coreSize (P : Polynomial ℕ) (i : ℕ) :=
  dimension i - Nat.log 2 (P.eval i + 1)

theorem core_hard (hl : Hard dimension) (P : Polynomial ℕ) : Hard (coreSize P) := by
  apply drop_coordinates (fun _ ↦ Nat.sub_le _ _) (P+1) _ hl
  apply Eventually.of_forall
  intro i
  rw [Polynomial.eval_add,Polynomial.eval_one]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (show
    dimension i - (dimension i - Nat.log 2 (P.eval i+1)) ≤ Nat.log 2 (P.eval i+1)
    by omega)).trans ?_
  exact Nat.pow_log_le_self _ (by omega)

theorem core_subset (P : Polynomial ℕ) (U : Finset (Fin N))
    (h : 2^(N-U.card) ≤ P.eval k) :
    ∃ S ⊆ U, S.card = coreSize P k := by
  have hh : N-U.card ≤ Nat.log 2 (P.eval k+1) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  exact Finset.exists_subset_card_eq (by unfold coreSize; omega)

theorem native_graph_parity (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Edge i → Bool) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        2^(dimension i-U.card) ≤ P.eval i → avoidsInside i U L → outerProbe i U v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        graphParity i U (fun _ ↦ L) v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i := by
  obtain ⟨ε,hε,h⟩ := graph_parity_upper (core_hard hl P) J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U L v g hu hl' hv hg
  obtain ⟨S,hs,hc⟩ := core_subset i P U hu
  refine hi' S (fun _ ↦ L) v g hc ?_ ⟨hv.1,fun a ha ↦ hv.2 a (hs ha)⟩ hg
  intro t j hj
  exact (hl' j hj).imp (fun hn h ↦ hn (hs h)) (fun hn h ↦ hn (hs h))

attribute [local irreducible] strideHit copyHit

theorem native_vertex_obstruction (hl : Hard dimension) (P : Polynomial ℕ) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ j : Edge i, ∀ v : Secret i,
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) ∧
        ∀ U : Finset (Fin (dimension i)), 2^(dimension i-U.card) ≤ P.eval i → outerProbe i U v →
          ∃ (S : Finset (Fin (dimension i))) (a : Fin (dimension i)), a ∉ S ∧ insert a S ⊆ U ∧
            vertexMargin i < copyHit i j S v g (coarseUnit i) (rootRadius i) -
              copyHit i j (insert a S) v g (coarseUnit i) (rootRadius i) := by
  obtain ⟨J,hJ⟩ := copy_obstruction (fun i ↦ Nat.sub_le _ _) (core_hard hl P) hn
  refine ⟨J,hJ.mono ?_⟩
  rintro i ⟨j,hj⟩
  refine ⟨j,fun v ↦ ?_⟩
  obtain ⟨g,hg,ht,hs⟩ := hj v
  refine ⟨g,hg,ht,?_⟩
  intro U hu hv
  obtain ⟨R,hr,hc⟩ := core_subset i P U hu
  obtain ⟨S,a,ha,hS,he⟩ := sensitive_vertex i j v g R
    ⟨hv.1,fun o ho ↦ hv.2 o (hr ho)⟩ (by rwa [hc])
  exact ⟨S,a,ha,hS.trans hr,he⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
