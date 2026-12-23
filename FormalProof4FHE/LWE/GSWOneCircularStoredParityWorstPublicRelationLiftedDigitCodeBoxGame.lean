import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxRate

/-! # Reducing the fresh GSW game to roots of simultaneous successful block changes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

open Correction.Affine.Digits.Feedback
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
theorem box_iff (hl : Hard size) (P T A : Polynomial ℕ)
    (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (r : ℕ → ℕ) (blocks : ∀ j, Schedule j)
    (hr : ∀ᶠ j in atTop, enoughRoom j (r j) (blocks j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal
      (boxRate j (plan j) (F j) (T.eval j) (A.eval j) (r j) (blocks j))) := by
  have ht := mask_transfer hl P F plan hf
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add ht h)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact (box_le j _ _ _ _ _ _).trans ((eligible_lower j _ _ _ _).trans
      (sub_le_iff_le_add.mp (le_abs_self _)))
  intro h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht
    (negligible_ofReal_add (negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible)
      (scaled A (captured_secure hl P T F plan hf))))
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl ?_)
  exact (eligible_upper j _ _ _ _).trans
    (add_le_add (box_bound j _ _ _ _ _ _ hj) le_rfl)

theorem circular_iff_boxes (hl : Hard size) (T A : Polynomial ℕ)
    (plan : ∀ j, Plan j) (r : ℕ → ℕ) (blocks : ∀ j, Schedule j)
    (hr : ∀ᶠ j in atTop, enoughRoom j (r j) (blocks j)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (boxRate j (plan j) (F j) (T.eval j) (A.eval j) (r j) (blocks j))) := by
  rw [StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
      (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)]
  exact ⟨fun h P F hf ↦ (box_iff hl P T A F plan hf r blocks hr).mp (h P F hf),
    fun h P F hf ↦ (box_iff hl P T A F plan hf r blocks hr).mpr (h P F hf)⟩


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
