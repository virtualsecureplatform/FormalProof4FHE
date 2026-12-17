import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivot

/-! # Binary LWE comparison with and without the single target constraint -/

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

open Correction.Affine.Lossy.Gates (discharge row_mixture independent_mixture)

theorem free_small (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (i : ∀ j, Fin (size j)) :
    negligible (fun j ↦ ENNReal.ofReal (freeRate j (F j) (pivot (i j)))) := by
  have hc : negligible (fun j ↦ ENNReal.ofReal (Affine.Lossy.Hash.independentCost j (F j))) :=
    discharge hl B (fun j ↦ Triangle.FreeMask.Extract.shift (Affine.Lossy.Hash.observe j (F j)))
      (fun j ↦ independent_mixture j _ (hf j))
  have hi : negligible (fun j ↦ ENNReal.ofReal
      (Pr[= true | Affine.Lossy.Hash.independent j (F j)].toReal)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add
      (negligible_ofReal_add Affine.Lossy.Hash.small_chance hc) Affine.Lossy.negligible_noise)
    exact fun j ↦ ENNReal.ofReal_le_ofReal (Affine.Lossy.Hash.bound j (F j))
  refine negligible_of_le ?_ (negligible_ofReal_add hi hi)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← free_average]
  exact pivot_le j (i j) _ (free_nonneg j (F j)) (fun v h ↦
    (rotate_rates j (F j) (i j) v h).2)

theorem pivot_equivalent (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (i : ∀ j, Fin (size j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (naturalRate j (F j) (pivot (i j)))) := by
  rw [Affine.Lossy.equivalent F (discharge hl B (fun j ↦ Affine.Lossy.test j (F j))
    (fun j ↦ row_mixture j _ (hf j)))]
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h h)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [← natural_average]
    exact pivot_le j (i j) _ (natural_nonneg j (F j)) (fun v hv ↦
      (rotate_rates j (F j) (i j) v hv).1)
  intro h
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (score_le_pivot j _ (i j)))
    (negligible_ofReal_add h (negligible_ofReal_add
      (negligible_ofReal_add target_negligible target_negligible) irregular_small))

theorem circular_iff_pivot (hl : Hard size) (i : ∀ j, Fin (size j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (naturalRate j (F j) (pivot (i j)))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    Tangent.Clique.Direct.Reorder.Block.fits hl)]
  exact ⟨fun h B F hf ↦ (pivot_equivalent hl B F hf i).mp (h B F hf),
    fun h B F hf ↦ (pivot_equivalent hl B F hf i).mpr (h B F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
