import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedTest

/-! # Fresh security from detecting a gap in fixed-point counts -/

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

open FormalProof4FHE.BlockBinary

/-- The test need only distinguish the two extremes. -/
def Detects (f : Guess k) (d : View k → Bool) : Prop :=
  (∀ v, threshold k < ((fixedSet k f v).card : ℝ) → d v = true) ∧
  (∀ v, d v = true → (2:ℝ)^k ≤ ((fixedSet k f v).card : ℝ))

theorem fresh_of_detector (hl : Hard size) (P B : Polynomial ℕ)
    (F : ∀ j, Guess j) (d : ∀ j, View j → Bool)
    (hf : ∀ j, Fits j (F j) (P.eval j))
    (hd : ∀ j, Builds (Circuit.wires j) {d j} (B.eval j))
    (hc : ∀ᶠ j in Filter.atTop, Detects j (F j) (d j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (fixed_transfer hl P F hf)
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      (negligible_ofReal_add (base_uniform hl B d hd) DiscreteGaussianTail.half_pow_negligible)))
  filter_upwards [hc] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl ?_)
  refine (dense_bound j _ _ hj.1).trans (add_le_add le_rfl ?_)
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (sparse_bound j _ _ hj.2))

theorem circular_of_detectors (hl : Hard size)
    (h : ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∃ (B : Polynomial ℕ) (d : ∀ j, View j → Bool),
        (∀ j, Builds (Circuit.wires j) {d j} (B.eval j)) ∧
        ∀ᶠ j in Filter.atTop, Detects j (F j) (d j)) : Circular := by
  apply (StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
      (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)).mpr
  intro P F hf
  obtain ⟨B,d,hd,hc⟩ := h P F hf
  exact fresh_of_detector hl P B F d hf hd hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
