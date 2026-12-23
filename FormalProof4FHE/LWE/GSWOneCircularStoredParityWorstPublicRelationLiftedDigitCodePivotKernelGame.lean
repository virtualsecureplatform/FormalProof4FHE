import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotKernel

/-! # The joint binary SIS game with and without the witness-dependent transcript -/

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

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem circular_iff_joint_kernel (hl : Hard size) (i : ∀ j, Fin (size j)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      ∀ l : ∀ j, Fin (dimension j),
        negligible (fun j ↦ ENNReal.ofReal (kernelRate j (F j) (pivot (i j)) (l j))) := by
  rw [circular_iff_pivot hl i]
  constructor
  · intro h P F hf l
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (kernel_upper j _ _ (l j)))
      (h P F hf)
  intro h P F hf
  choose l hl' using fun j ↦ kernel_peak j (F j) (i j)
  let p : Polynomial ℕ := 2 * (Polynomial.X + 1)^5
  refine negligible_of_le ?_ (scaled p (negligible_ofReal_add
    (scaled 4 (h P F hf l)) (scaled 4 inverse_small)))
  intro j
  have hn : p.eval j = dimension j := by
    simp [p,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale]
  rw [hn]
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (hl' j)

abbrev JointFinder := CType → Finder k

noncomputable def plainJoint (l : Fin N) (g : JointFinder k) :=
  expectation matrices fun C ↦ expectation matrices fun B ↦
    if jointKernel k l C B (g B C) then (1:ℝ) else 0

theorem plain_bound (l : Fin N) (g : JointFinder k) :
    ∃ B, plainJoint k l g ≤ collisionRate k (g B) (fun _ ↦ blank k) := by
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ
    (fun B ↦ collisionRate k (g B) (fun _ ↦ blank k)) Finset.univ_nonempty
  refine ⟨B,?_⟩
  rw [plainJoint,swap matrices matrices]
  conv_rhs => rw [← expectation_const matrices (collisionRate k (g B) (fun _ ↦ blank k))]
  apply Span.mono_E
  intro X
  refine le_trans ?_ (hb X (Finset.mem_univ _))
  rw [collisionRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div]
  apply Span.mono_E
  intro C
  by_cases h : jointKernel k l C X (g X C)
  · have he : collide k (g X) (fun _ ↦ blank k) C := by
      refine ⟨?_,show imageOf k C (g X C) = imageOf k C (blank k) from
        h.2.1.trans (blank_image k C).symm⟩
      intro hx
      have hl := h.1
      rw [hx] at hl
      contradiction
    simp [h,he]
  simp only [ite_eq_right h]
  split <;> norm_num

theorem plain_joint_hard (hl : Hard depth) (P : Polynomial ℕ)
    (l : ∀ j, Fin (dimension j)) (G : ∀ j, JointFinder j)
    (hg : ∀ j B, SmallFinder j (G j B) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plainJoint j (l j) (G j))) := by
  choose B hb using fun j ↦ plain_bound j (l j) (G j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hb j))
    (collision_secure hl P (fun j ↦ G j (B j)) _ (fun j ↦ hg j (B j))
      (fun j ↦ fixed_small j (blank j) _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
