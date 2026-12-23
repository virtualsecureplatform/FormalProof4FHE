import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePackedCluster

/-! # Fresh security from ruling out simultaneous fixed points in small subcubes -/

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

open Correction.Affine.Digits
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Distinct (Seeds)
open Sampler.Gates (Generator)
open Sampler.Counting (refRate)
open Filter
open scoped Topology

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def freeBits := Counts.charge k + k + k
abbrev Seen (j : ℕ) := Fin (dimension j - freeBits j) → Bool

theorem label_budget (hk : 31 ≤ k) :
    2^Counts.charge k * Fintype.card (Seen k) * 2^k * 2^k ≤ Fintype.card (Secret k) := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have h1 : scale k ^ 4 ≤ scale k ^ 5 :=
    Nat.pow_le_pow_right (show 1 ≤ scale k by unfold scale; omega) (by decide)
  have h2 : k ≤ scale k ^ 5 :=
    (Nat.le_succ k).trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  have h3 := Counts.charge_bound k hk
  simp only [Seen,Secret,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold freeBits
  omega

theorem cluster_iff (hl : Hard size) (P T A : Polynomial ℕ)
    (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (hf : ∀ j, Fits j (F j) (P.eval j))
    (ℓ : ∀ j, Labeler j (Seen j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal
      (clusterRate j (plan j) (F j) (T.eval j) (A.eval j) (ℓ j) (2^j))) := by
  have ht := mask_transfer hl P F plan hf
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add ht h)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact (cluster_le j _ _ _ _ _ _).trans ((eligible_lower j _ _ _ _).trans
      (sub_le_iff_le_add.mp (le_abs_self _)))
  intro h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht
    (negligible_ofReal_add (negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible)
      (scaled A (captured_secure hl P T F plan hf))))
  filter_upwards [eventually_ge_atTop 31] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl ?_)
  exact (eligible_upper j _ _ _ _).trans
    (add_le_add (cluster_bound j _ _ _ _ _ _ (label_budget j hj)) le_rfl)

theorem circular_iff_clusters (hl : Hard size) (T A : Polynomial ℕ)
    (plan : ∀ j, Plan j) (ℓ : ∀ j, Labeler j (Seen j)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (clusterRate j (plan j) (F j) (T.eval j) (A.eval j) (ℓ j) (2^j))) := by
  rw [StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
      (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)]
  exact ⟨fun h P F hf ↦ (cluster_iff hl P T A F plan hf ℓ).mp (h P F hf),
    fun h P F hf ↦ (cluster_iff hl P T A F plan hf ℓ).mpr (h P F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
