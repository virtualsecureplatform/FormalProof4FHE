import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutImageSubstitute

/-! # Count coded exterior strings in a data-dependent binary affine space -/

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


noncomputable def inSpace (A : Mat) (b y : Word) : Bool :=
  decide (∀ j, (A *ᵥ (Eigen.inverseFor A *ᵥ (y-b))) j = (y-b) j)

theorem space_iff (A : Mat) (b y : Word) :
    inSpace k A b y = true ↔ ∃ x, A *ᵥ x = y-b := by
  rw [inSpace,decide_eq_true_eq]
  constructor
  · exact fun h ↦ ⟨_,funext h⟩
  rintro ⟨x,hx⟩
  rw [← hx,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Eigen.inner_inverse]
  exact fun _ ↦ rfl

theorem space_count (U : Finset (Fin N)) (C : Secret k ↪ (Word)) (A : Mat) (b : Word) :
    Fintype.card {s : Secret k // inSpace k A b (C (maskOff k U s)) = true} ≤
      2^(m+U.card) := by
  let S := {s : Secret k // inSpace k A b (C (maskOff k U s)) = true}
  have he (s : S) : ∃ x, A *ᵥ x = C (maskOff k U s.val) - b :=
    (space_iff k A b _).mp s.property
  choose x hx using he
  let key : S → (Fin m → Bin) × (↥U → Bool) := fun s ↦ (x s,fun i ↦ s.val i.val)
  have hi : Function.Injective key := by
    intro s t h
    have h1 : x s = x t := congrArg Prod.fst h
    have h2 : maskOff k U s.val = maskOff k U t.val := by
      apply C.injective
      exact sub_left_inj.mp (show C (maskOff k U s.val) - b = C (maskOff k U t.val) - b by rw [← hx,← hx,h1])
    apply Subtype.ext
    funext i
    by_cases hu : i ∈ U
    · exact congrFun (congrArg Prod.snd h) ⟨i,hu⟩
    simpa [maskOff,hu] using congrFun h2 i
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    ZMod.card,Fintype.card_bool,pow_add] using Fintype.card_le_of_injective key hi

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
