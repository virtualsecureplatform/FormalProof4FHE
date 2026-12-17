import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeUniformCheck

/-! # Projection of the paired verifier onto a fixed real subspace -/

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

abbrev Directions := Submodule ℝ SpaceV
noncomputable def projected (U : Directions k) (J : Panel k) : Panel k :=
  fun C t ↦ (U.orthogonalProjectionOnto (profile k J C)).val t

theorem size_identity : Dcard = Q^2 := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  simp only [Secret,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat,hn]
  unfold modulus size
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul]
  ring_nf

theorem projection_bound (s : Secret k) (J : Panel k) (hj : ∀ C t, J C t = 0 ∨ J C t = 1)
    (U : Directions k) (r : ℕ) (hu : Module.finrank ℝ U ≤ r * Fintype.card (Y)) :
    (plantedMean k s (projected k U J) - singleMean k (projected k U J))^2 ≤
      (r:ℝ) * singleMean k J := by
  let X : CType → U := fun C ↦ U.orthogonalProjectionOnto (profile k J C)
  have hh := span_energy k s U X
  have ht : (expectation matrices fun C ↦ ‖(X C).val‖^2) ≤ Dcard * singleMean k J := by
    rw [← panel_energy k J hj]
    apply Span.mono_E
    intro C
    exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le _) 2
  have hv : (Module.finrank ℝ U : ℝ) ≤ (r:ℝ) * Q := by exact_mod_cast hu
  have hn : 0 ≤ Dcard * singleMean k J := by
    rw [← panel_energy k J hj]
    conv_lhs => rw [← expectation_const matrices (0:ℝ)]
    exact Span.mono_E _ fun C ↦ sq_nonneg _
  have hx := hh.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (by positivity)) hn))
  rw [panel_bias,div_pow]
  refine (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans_eq ?_
  rw [size_identity]
  field_simp

abbrev Spaces := Context k → Directions k

def Limited (U : Spaces k) (r : ℕ) := ∀ u, Module.finrank ℝ (U u) ≤ r * Fintype.card (Y)

noncomputable def part (f : Guess k) (U : Spaces k) (u : Context k) :=
  let J := projected k (U u) (checked k f u)
  plantedMean k u.2.2.2 J - singleMean k J

theorem part_small (hl : Hard depth) (B P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) (U : ∀ j, Spaces j)
    (hu : ∀ j, Limited j (U j) (P.eval j)) (u : ∀ j, Context j) :
    negligible (fun j ↦ ENNReal.ofReal |part j (F j) (U j) (u j)|) := by
  have ht := Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
    P (uniform_small hl B F hf u)
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) (negligible_of_le ?_ ht)
  intro j
  rw [sq_abs]
  exact ENNReal.ofReal_le_ofReal (projection_bound j _ _ (checked_bit j (F j) (u j))
    _ _ (hu j (u j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
