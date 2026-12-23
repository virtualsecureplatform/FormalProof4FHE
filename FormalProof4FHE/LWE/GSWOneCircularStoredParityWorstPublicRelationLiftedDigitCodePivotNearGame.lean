import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotNearBound

/-! # A partial recovery criterion under binary LWE at the projection dimension -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem few_near_equivalent (hd : Hard depth) (P R' : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (P.eval j)) (i : ∀ j, Fin (size j))
    (l : ∀ j, Fin (dimension j)) (U : ∀ j, Finset (Fin (dimension j)))
    (hu : ∀ j, (U j).card + depth j ≤ size j) (hl : ∀ j, l j ∉ U j) :
    negligible (fun j ↦ ENNReal.ofReal (kernelRate j (F j) (pivot (i j)) (l j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (jointMean j
      (fewNear j (U j) (F j) (pivot (i j)) (l j) (R'.eval j)))) := by
  have hh (j) := near_bounds j (U j) (hu j) (F j) (pivot (i j)) (l j) (R'.eval j) P (hf j)
  constructor
  · exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hh j).1)
  intro h
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hh j).2)
    (negligible_ofReal_add h (negligible_ofReal_add
      (scaled R' (partial_peak_small hd (feedPoly+P) U l hu hl))
      DiscreteGaussianTail.half_pow_negligible))

theorem circular_iff_near (hd : Hard depth) (i : ∀ j, Fin (size j)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j),
      ∃ (R' : Polynomial ℕ) (U : ∀ j, Finset (Fin (dimension j))),
        (∀ j, (U j).card + depth j ≤ size j) ∧ (∀ j, l j ∉ U j) ∧
        negligible (fun j ↦ ENNReal.ofReal (jointMean j
          (fewNear j (U j) (F j) (pivot (i j)) (l j) (R'.eval j)))) := by
  have hs : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hd
  rw [circular_iff_joint_kernel hs i]
  constructor
  · intro h P F hf l
    refine ⟨1,fun _ ↦ ∅,fun j ↦ by simpa using depth_size j,fun _ ↦ by simp,?_⟩
    exact (few_near_equivalent hd P 1 F hf i l (fun _ ↦ ∅)
      (fun j ↦ by simpa using depth_size j) (fun _ ↦ by simp)).mp (h P F hf l)
  intro h P F hf l
  obtain ⟨R',U,hu,hl,he⟩ := h P F hf l
  exact (few_near_equivalent hd P R' F hf i l U hu hl).mpr he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
