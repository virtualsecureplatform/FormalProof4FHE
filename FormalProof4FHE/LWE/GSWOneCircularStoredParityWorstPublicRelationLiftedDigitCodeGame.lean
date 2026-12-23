import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeInstance

/-! # Fresh circular security and uniform modular targets with quadratic offsets -/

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


open Correction.Affine.Rigidity.Public.Rows.Projection

theorem assisted_transfer (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - assisted j (F j)|) := by
  have hd : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hl
  refine negligible_of_le ?_ (negligible_ofReal_add (recover_transfer hd B F hf)
    (negligible_ofReal_add (peak_small hl (feedPoly+B))
      (negligible_ofReal_add target_negligible target_negligible)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ (modularRate j (aligned j (F j))) _).trans (add_le_add le_rfl ?_)
  exact (abs_sub_le _ (planted j (F j)) _).trans
    (add_le_add (verification j _ B (hf j)) (assisted_close j _))

theorem circular_iff_assisted (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (assisted j (F j))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (assisted_transfer hl B F hf) (hw B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (assisted_transfer hl B F hf) (h B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)



end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
