import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageProbes

/-! # Matching the unshifted decoder by arbitrary binary combinations of probes -/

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
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur


def coveredBy (g : (Tr) → Secret k) (U : Finset (Fin N))
    (L : Fin m → Fin U.card → Z) (Y : Tr) :=
  let X := adjusted k U (g Y) Y
  ∃ x, probes k g (canonical k U) L X *ᵥ x = encodeBits k (maskOff k U (g Y))

noncomputable def spanRate (g : (Tr) → Secret k) (U : Finset (Fin N))
    (L : Fin m → Fin U.card → Z) :=
  actual k (fun _ Y ↦ flag (coveredBy k g U L Y))

theorem response_self (g : (Tr) → Secret k) (U : Finset (Fin N)) (Y : Tr) :
    response k g (canonical k U) (adjusted k U (g Y) Y)
      (secretOffset k (canonical k U) (g Y)) = encodeBits k (maskOff k U (g Y)) := by
  unfold response adjusted
  rw [← move_add,add_neg_cancel,move_zero]
  rfl

theorem probe_test (hk : 1 ≤ k) (J : Polynomial ℕ) (g : (Tr) → Secret k)
    (hg : ∀ o, Builds (Src) {fun Y ↦ g Y o} (J.eval k))
    (U : Finset (Fin N)) (L : Fin m → Fin U.card → Z)
    (hu : U.card = hiddenSize k) (hm : m+U.card+k ≤ N) :
    ∃ p : ImageTest k ((planBudget 0 + J).eval k), spanRate k g U L = imageHit k g p := by
  let p : ImageTest k ((planBudget 0 + J).eval k) :=
    ⟨U,hu,m,hm,encodeBits k,probes k g (canonical k U) L,fun _ ↦ 0,
      probe_entries k hk J g hg _ L,fun _ ↦ (Eigen.bit_const _ 0).budget (Nat.zero_le _)⟩
  refine ⟨p,?_⟩
  unfold spanRate imageHit plug
  apply congrArg (actual k)
  funext s Y
  apply congrArg flag
  apply propext
  simpa only [p,coveredBy,sub_zero] using (hit_iff k g p Y).symm

theorem span_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i),
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun Y ↦ g Y o} (J.eval i)) →
        ∀ (U : Finset (Fin (dimension i))) m (L : Fin m → Fin U.card → ZMod (radixSize i)),
          U.card = hiddenSize i → m+U.card+i ≤ dimension i →
          spanRate i g U L ≤ coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := image_bound hl (planBudget 0 + J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  intro g hg U m L hu hm
  obtain ⟨p,hp⟩ := probe_test i hk J g hg U L hu hm
  rw [hp]
  exact hi g p

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
