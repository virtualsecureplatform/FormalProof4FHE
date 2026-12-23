import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenOrdered

/-! # The same set of correct secrets branches after every eligible prefix -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

local notation "halfN" => scale k ^ 5
local notation "Stages" => Fin (scale k ^ 5 - 2*k + 1)

def prefixSet (i : Stages) := initialBits k i.val
def extendedSet (i : Stages) := initialBits k (i.val+2*k)
def nextBits (i : Stages) := extendedSet k i \ prefixSet k i

theorem half_fits : halfN ≤ N := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  omega

theorem stage_le (i : Stages) : i.val + 2*k ≤ halfN := by
  have hk : 2*k ≤ scale k ^ 5 := by unfold scale; ring_nf; omega
  omega

theorem prefix_card (i : Stages) : (prefixSet k i).card = i.val :=
  initial_card k _ ((Nat.le_add_right _ _).trans ((stage_le k i).trans (half_fits k)))

theorem extended_card (i : Stages) : (extendedSet k i).card = i.val + 2*k :=
  initial_card k _ ((stage_le k i).trans (half_fits k))

theorem prefix_extended (i : Stages) : prefixSet k i ⊆ extendedSet k i :=
  initial_mono k _ _ (Nat.le_add_right _ _)

theorem next_card (i : Stages) : (nextBits k i).card = 2*k := by
  rw [nextBits,Finset.card_sdiff_of_subset (prefix_extended k i),prefix_card,extended_card]
  omega

noncomputable def treeAnswers (g : MatrixReader k) (C : CType) (H : HType)
    (E : AType) (e : Body k) :=
  branchCore k (prefixSet k) (nextBits k) k (solvedVectors k (orderedPlan k) j g C H E e)

theorem tree_correct (g : MatrixReader k) (C : CType) (H : HType) (E : AType) (e : Body k)
    (t : Secret k) (ht : t ∈ treeAnswers k j g C H E e) :
    t j = true ∧ imageOf k C t = 0 ∧ g (matrixInput k (orderedPlan k) j C t H E e) = t := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp (core_subset k (prefixSet k) (nextBits k) k _ ht)
  exact ⟨(Finset.mem_filter.mp ha).2,hb⟩

theorem tree_step (g : MatrixReader k) (C : CType) (H : HType) (E : AType) (e : Body k)
    (t : Secret k) (ht : t ∈ treeAnswers k j g C H E e) (i : Stages) :
    ∃ F ⊆ treeAnswers k j g C H E e,
      2^k < (F.image (readOnly k (nextBits k i))).card ∧
      ∀ u ∈ F, readOnly k (prefixSet k i) t = readOnly k (prefixSet k i) u ∧
        ∀ a l, ¬laterEntry k i.val a l →
          matrixInput k (orderedPlan k) j C t H E e a l =
          matrixInput k (orderedPlan k) j C u H E e a l := by
  let F := knownClass k (prefixSet k i) (treeAnswers k j g C H E e)
    (readOnly k (prefixSet k i) t)
  refine ⟨F,Finset.filter_subset _ _,core_branches k (prefixSet k) (nextBits k) k _ t ht i,?_⟩
  intro u hu
  have he := (Finset.mem_filter.mp hu).2.symm
  exact ⟨he,ordered_input k j i.val t u he C H E e⟩

noncomputable def treeLoad (g : MatrixReader k) :=
  coreLoad k T j (prefixSet k) (nextBits k) k (orderedPlan k) g

theorem tree_bound (hj : j ∉ T) (ht : T.card + depth k ≤ halfN) (g : MatrixReader k) :
    hiddenLoad k T j (orderedPlan k) g ≤ treeLoad k T j g + (halfN+1:ℕ) * tagLoss k := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  refine (core_bound k T j (prefixSet k) (nextBits k) k hj ?_ ?_ ?_ (orderedPlan k) g).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  · intro i
    rw [prefix_card]
    have := stage_le k i
    omega
  · intro i
    rw [prefix_card]
    have := stage_le k i
    omega
  · intro i
    have hu : extendedSet k i ⊆ prefixSet k i ∪ nextBits k i := by
      intro a ha
      by_cases h : a ∈ prefixSet k i
      · exact Finset.mem_union_left _ h
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
    refine le_trans ?_ (Finset.card_le_card hu)
    rw [prefix_card,extended_card]
    omega
  · rw [Fintype.card_fin]
    exact Nat.cast_le.mpr (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
