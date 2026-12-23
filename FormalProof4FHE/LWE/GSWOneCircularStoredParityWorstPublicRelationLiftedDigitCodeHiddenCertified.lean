import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenUniformTree

/-! # A uniform bound on successes certified by adaptive column queries -/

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

local notation "ordP" => orderedPlan k
local notation "baseCount" => halfN - k
local notation "treeMass" => coreMass k j (prefixSet k) (nextBits k) k ordP
variable (g : MatrixReader k)

def probeCertificate (C : CType) (H : HType) (E : AType) (e : Body k) (t : Secret k) :=
  ∃ (i : Stages) (m d : ℕ), 2^d * m ≤ 2^k ∧
    ReadsColumns k (fun u ↦ matrixInput k ordP j C u H E e)
      (readOnly k (nextBits k i)) m d
      (knownClass k (prefixSet k i) (solvedVectors k ordP j g C H E e)
        (readOnly k (prefixSet k i) t))

noncomputable def certifiedSet (C : CType) (H : HType) (E : AType) (e : Body k) :=
  (solvedVectors k ordP j g C H E e).filter (probeCertificate k j g C H E e)

noncomputable def certifiedLoad :=
  expectation ($ᵗ HType) fun H ↦ expectation Z fun E ↦ expectation err fun e ↦
    expectation matrices fun C ↦ ((certifiedSet k j g C H E e).card:ℝ)/Q

theorem tree_excludes (C : CType) (H : HType) (E : AType) (e : Body k)
    (t : Secret k) (ht : t ∈ treeAnswers k j g C H E e) :
    ¬probeCertificate k j g C H E e t := by
  rintro ⟨i,m,d,hm,h⟩
  have hl := column_leaves k _ _ _ _ _ (one_bit k ordP j C H E e) h
  have hs := core_subset k (prefixSet k) (nextBits k) k (solvedVectors k ordP j g C H E e)
  have hu := core_branches k (prefixSet k) (nextBits k) k _ t ht i
  apply (not_le_of_gt hu)
  exact (Finset.card_le_card (Finset.image_mono _ (Finset.filter_subset_filter _ hs))).trans
    (hl.trans hm)

theorem certified_joint (C : CType) (H : HType) (E : AType) (e : Body k) :
    ((certifiedSet k j g C H E e).card:ℝ)/Q + ((treeAnswers k j g C H E e).card:ℝ)/Q ≤
      solvedMass k ordP j g C H E e := by
  have hd : Disjoint (certifiedSet k j g C H E e) (treeAnswers k j g C H E e) :=
    Finset.disjoint_left.mpr fun t h ht ↦ tree_excludes k j g C H E e t ht
      (Finset.mem_filter.mp h).2
  have hs : certifiedSet k j g C H E e ∪ treeAnswers k j g C H E e ⊆
      solvedVectors k ordP j g C H E e :=
    Finset.union_subset (Finset.filter_subset _ _) (core_subset k _ _ _ _)
  rw [← add_div,← Nat.cast_add,← Finset.card_union_of_disjoint hd]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) (by positivity)

theorem certified_bound : certifiedLoad k j g ≤ pruningCost k := by
  have he : certifiedLoad k j g + uniformTree k j g ≤ kernelLoad k ordP j g := by
    rw [← load_empty,hidden_noise_first,certifiedLoad,uniformTree]
    simp only [no_disclosure,← expectation_add]
    apply Span.mono_E
    intro H
    apply Span.mono_E
    intro E
    apply Span.mono_E
    intro e
    apply Span.mono_E
    intro C
    exact certified_joint k j g C H E e
  linarith [(uniform_tree_bounds k j g).2]

theorem certified_decay (G : ∀ i, MatrixReader i) (l : ∀ i, Fin (dimension i)) :
    negligible (fun i ↦ ENNReal.ofReal (certifiedLoad i (l i) (G i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (certified_bound i _ _)) pruning_small

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
