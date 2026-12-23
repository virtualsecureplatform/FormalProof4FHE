import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurRobust

/-! # Retaining all within-group differences of the affected mask coefficients -/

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


def visible (U : Finset (Fin N)) (X Y : PairRows) : Prop :=
  X.1 = Y.1 ∧
  (∀ l, (X.2 l).2 = (Y.2 l).2) ∧
  (∀ l i, (insidePair k U l → i ≠ l.val.1) → (X.2 l).1 i = (Y.2 l).1 i) ∧
  ∀ l r, insidePair k U l → insidePair k U r → l.val.2 = r.val.2 →
    (X.2 l).1 l.val.1 - (X.2 r).1 r.val.1 = (Y.2 l).1 l.val.1 - (Y.2 r).1 r.val.1

omit [NeZero u] in
theorem move_visible (a : Layout k m) (z : Vec) (X : PairRows) :
    visible k a.U (move k a z X) X := by
  refine ⟨rfl,fun _ ↦ rfl,?_,?_⟩
  · intro l i hi
    by_cases h : insidePair k a.U l
    · simp [move,displacement,h,Pi.single_eq_of_ne (hi h)]
    simp [move,displacement,h]
  intro l r hl hr h
  have he : (⟨l.val.2,hl.2⟩ : ↥a.U) = ⟨r.val.2,hr.2⟩ := Subtype.ext h
  simp only [move,displacement,dite_eq_left hl,dite_eq_left hr,Pi.add_apply,
    Pi.single_eq_same,he,add_sub_add_right_eq_sub]

def Invariant (U : Finset (Fin N)) (f : (PairRows) → Bool) :=
  ∀ X Y, visible k U X Y → f X = f Y

theorem invariant_mean (a : Layout k m) (s : Secret k) (d : ℕ) (e : Edge k → ℤ)
    (f : (PairRows) → Bool) (hf : Invariant k a.U f) :
    (𝔼 A : PairMasks, flag (f (coarseView k d A s e) = true)) =
      𝔼 A : PairMasks, flag (f (respond k (fun _ ↦ table k a 0 (maskOff k a.U s)) s
        (deletePair k s (coarseView k d A s e))) = true) := by
  refine Eq.trans ?_ (actual_mean k a s 0 d e (fun X ↦ flag (f X = true)))
  apply Finset.expect_congr rfl
  intro A _
  rw [hf _ _ (move_visible k a (secretOffset k a s + 0) (coarseView k d A s e))]

theorem invariant_reject (a : Layout k m) (d b : ℕ) (f : (PairRows) → Bool)
    (hf : Invariant k a.U f) :
    genuineReject k f d b +
      outerCoarse k a.U (fun t _ ↦ table k a 0 t) (fun _ ↦ f) d b = 1 := by
  refine Eq.trans ?_ (rotated_reject k f d b)
  rw [base_rotated]
  refine congrArg (genuineReject k f d b + ·) ?_
  unfold outerCoarse
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_congr rfl
  intro x _
  exact (invariant_mean k a s d (integerBox k b x) f hf).symm

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
