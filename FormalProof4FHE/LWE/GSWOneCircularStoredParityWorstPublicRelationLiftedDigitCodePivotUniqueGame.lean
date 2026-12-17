import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotUnique

/-! # Unique joint opening security at the original parameters -/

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

theorem inverse_small : negligible (fun j ↦ ENNReal.ofReal
    (1 / (Fintype.card (Fin (size j) → ZMod (modulus j)) : ℝ))) := by
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,div_pow,one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hm : 1 < modulus j := by
    unfold modulus
    exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
  have hs : j ≤ size j := le_trans (show j ≤ scale j by unfold scale; omega)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2:ℝ) ≤ modulus j) _)

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem unique_equivalent (i : ∀ j, Fin (size j)) (l : ∀ j, Fin (dimension j))
    (F : ∀ j, Guess j) :
    negligible (fun j ↦ ENNReal.ofReal (naturalRate j (F j) (pivot (i j)))) ↔
      negligible (fun j ↦ ENNReal.ofReal (uniqueRate j (F j) (i j) (l j))) := by
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith only [(unique_bounds j (F j) (i j) (l j)).1,
      natural_nonneg j (F j) (pivot (i j))]
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add (scaled 8 h) (scaled 8 inverse_small))
  intro j
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (unique_bounds j (F j) (i j) (l j)).2

theorem circular_iff_unique (hl : Hard size) (i : ∀ j, Fin (size j)) (l : ∀ j, Fin (dimension j)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (uniqueRate j (F j) (i j) (l j))) := by
  rw [circular_iff_pivot hl i]
  exact ⟨fun h B F hf ↦ (unique_equivalent i l F).mp (h B F hf),
    fun h B F hf ↦ (unique_equivalent i l F).mpr (h B F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
